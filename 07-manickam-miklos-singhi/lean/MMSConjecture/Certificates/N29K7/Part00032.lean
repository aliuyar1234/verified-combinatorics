import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N29K7.Part00027
import MMSConjecture.Certificates.N29K7.Part00029
import MMSConjecture.Certificates.N29K7.Part00031

namespace MMSConjecture.N29K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def box0 : List (Fin 29) := [1,4,10,12,15,19,22]
private noncomputable def box1 : List (Fin 29) := [3,6,8,10,13,16,22]
private noncomputable def box2 : List (Fin 29) := [2,3,7,9,16,19,24]
private noncomputable def box3 : List (Fin 29) := [0,3,10,14,21,24,27]
private noncomputable def box4 : List (Fin 29) := [0,7,10,16,18,21,25]
private noncomputable def box5 : List (Fin 29) := [0,4,8,17,20,22,26]
private noncomputable def box6 : List (Fin 29) := [0,2,5,10,13,23,27]
private noncomputable def box7 : List (Fin 29) := [1,4,7,10,13,16,19]
private noncomputable def box8 : List (Fin 29) := [0,4,8,13,16,21,25]
private noncomputable def seedPos : List (List (Fin 29)) := [box0,box1,box2,box3,box4,box5,box6,box7,box8]
private noncomputable def box9 : List (Fin 29) := [0,4,12,14,18,20,28]
private noncomputable def box10 : List (Fin 29) := [0,5,13,17,21,23,26]
private noncomputable def seedNeg : List (List (Fin 29)) := [box9,box10]
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 29 1 1 zeroMask [0,4,8,13,16,21,25] [1,4,7,10,13,16,19] [0,2,5,10,13,23,27] [0,4,8,17,20,22,26] [0,7,10,16,18,21,25] [0,3,10,14,21,24,27] [2,3,7,9,16,19,24] [3,6,8,10,13,16,22] [1,4,10,12,15,19,22]
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 28 6 ≤ 376740 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 780390 5
private noncomputable def box11 : List (Fin 29) := [1,4,7,11,14,19,27]
private noncomputable def pos0 := box11 :: seedPos
private noncomputable def neg0 := box11 :: seedNeg
private noncomputable def mask0 := fullMask 1 box11 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box11 ||| a) seedEq
private noncomputable def box12 : List (Fin 29) := [2,10,12,16,18,23,26]
private noncomputable def box13 : List (Fin 29) := [3,9,15,18,21,22,24]
private noncomputable def box14 : List (Fin 29) := [3,9,10,16,21,24,25]
private noncomputable def box15 : List (Fin 29) := [4,9,10,16,18,24,25]
private noncomputable def box16 : List (Fin 29) := [3,8,16,17,18,22,25]
private noncomputable def leaf1 : SignCertificate.Tree 29 := .leaf [(29,box12),(29,box9),(377,box11),(174,box10),(29,box13),(145,box14),(29,box15),(29,box16)] [] 203
private theorem checked1 : leaf1.checkCount tally 6 376740 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 28 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box17 : List (Fin 29) := [0,5,8,13,15,21,28]
private noncomputable def pos2 := box17 :: pos0
private noncomputable def neg2 := box17 :: seedNeg
private noncomputable def mask2 := fullMask 1 box17 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box17 ||| a) eq0
private noncomputable def box18 : List (Fin 29) := [0,8,9,15,17,23,27]
private noncomputable def pos4 := box18 :: pos2
private noncomputable def neg4 := box18 :: seedNeg
private noncomputable def mask4 := fullMask 1 box18 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box18 ||| a) eq2
private noncomputable def box19 : List (Fin 29) := [3,4,6,10,14,21,25]
private noncomputable def pos5 := box19 :: pos2
private noncomputable def neg5 := box19 :: neg4
private noncomputable def mask5 := fullMask 1 box19 ||| mask2
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box19 ||| a) eq2
private noncomputable def box20 : List (Fin 29) := [2,9,11,13,18,24,27]
private noncomputable def box21 : List (Fin 29) := [2,8,12,15,20,22,26]
private noncomputable def box22 : List (Fin 29) := [6,10,12,13,20,22,24]
private noncomputable def box23 : List (Fin 29) := [2,7,11,13,19,22,28]
private noncomputable def box24 : List (Fin 29) := [2,7,11,18,19,23,26]
private noncomputable def box25 : List (Fin 29) := [2,7,11,16,19,24,26]
private noncomputable def leaf6 : SignCertificate.Tree 29 := .leaf [(145,box9),(203,box19),(29,box20),(87,box10),(174,box18),(29,box21),(29,box22),(58,box23),(29,box24),(58,box25)] [] 203
private theorem checked6 : leaf6.checkCount tally 6 376740 mask2 pos2 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 28 6 pos2 neg5 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf6 thresholdOK eq2 checked6
private noncomputable def box26 : List (Fin 29) := [1,5,8,10,16,23,26]
private noncomputable def pos7 := box26 :: pos5
private noncomputable def neg7 := box26 :: neg4
private noncomputable def mask7 := fullMask 1 box26 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box26 ||| a) eq5
private noncomputable def box27 : List (Fin 29) := [3,6,14,17,20,22,25]
private noncomputable def box28 : List (Fin 29) := [3,7,13,15,20,22,25]
private noncomputable def box29 : List (Fin 29) := [3,7,15,17,20,21,25]
private noncomputable def box30 : List (Fin 29) := [7,10,12,17,18,19,25]
private noncomputable def box31 : List (Fin 29) := [3,9,13,17,19,22,24]
private noncomputable def box32 : List (Fin 29) := [2,7,11,15,19,22,27]
private noncomputable def leaf8 : SignCertificate.Tree 29 := .leaf [(203,box9),(377,box26),(29,box27),(116,box28),(29,box29),(29,box30),(29,box31),(29,box32)] [] 203
private theorem checked8 : leaf8.checkCount tally 6 376740 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 28 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box33 : List (Fin 29) := [2,5,7,12,16,21,24]
private noncomputable def pos9 := box33 :: pos7
private noncomputable def neg9 := box33 :: neg4
private noncomputable def mask9 := fullMask 1 box33 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box33 ||| a) eq7
private noncomputable def box34 : List (Fin 29) := [1,9,11,20,22,25,26]
private noncomputable def box35 : List (Fin 29) := [1,4,11,17,23,26,28]
private noncomputable def box36 : List (Fin 29) := [3,6,10,11,18,26,28]
private noncomputable def box37 : List (Fin 29) := [4,6,9,11,19,24,28]
private noncomputable def leaf10 : SignCertificate.Tree 29 := .leaf [(145,box9),(377,box33),(203,box18),(58,box34),(29,box35),(29,box36),(29,box37)] [(29,box17)] 203
private theorem checked10 : leaf10.checkCount tally 6 376740 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 28 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box38 : List (Fin 29) := [2,5,6,11,19,21,25]
private noncomputable def pos11 := box38 :: pos9
private noncomputable def neg11 := box38 :: neg4
private noncomputable def mask11 := fullMask 1 box38 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box38 ||| a) eq9
private noncomputable def box39 : List (Fin 29) := [1,10,12,16,23,24,26]
private noncomputable def box40 : List (Fin 29) := [4,8,9,14,16,24,27]
private noncomputable def box41 : List (Fin 29) := [3,8,12,15,16,24,26]
private noncomputable def box42 : List (Fin 29) := [3,10,13,16,18,23,24]
private noncomputable def leaf12 : SignCertificate.Tree 29 := .leaf [(174,box9),(319,box38),(29,box39),(29,box40),(203,box18),(58,box41),(29,box42)] [] 203
private theorem checked12 : leaf12.checkCount tally 6 376740 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 28 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf12 thresholdOK eq9 checked12
private theorem ok11 : SignCertificate.Excludes 28 6 pos9 neg4 := SignCertificate.splitExcludes box38 (by decide) region29 ok12
private theorem ok9 : SignCertificate.Excludes 28 6 pos7 neg4 := SignCertificate.splitExcludes box33 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 28 6 pos5 neg4 := SignCertificate.splitExcludes box26 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 28 6 pos2 neg4 := SignCertificate.splitExcludes box19 (by decide) ok7 ok6
private noncomputable def box43 : List (Fin 29) := [1,5,8,11,17,22,25]
private noncomputable def pos14 := box43 :: pos4
private noncomputable def neg14 := box43 :: seedNeg
private noncomputable def mask14 := fullMask 1 box43 ||| mask4
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box43 ||| a) eq4
private noncomputable def box44 : List (Fin 29) := [2,9,12,14,20,21,27]
private noncomputable def box45 : List (Fin 29) := [3,7,10,15,16,24,27]
private noncomputable def box46 : List (Fin 29) := [7,9,10,16,18,22,24]
private noncomputable def box47 : List (Fin 29) := [6,7,15,16,18,21,24]
private noncomputable def leaf15 : SignCertificate.Tree 29 := .leaf [(87,box44),(406,box9),(957,box43),(174,box45),(29,box46),(29,box47)] [] 406
private theorem checked15 : leaf15.checkCount tally 6 376740 mask4 pos4 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 28 6 pos4 neg14 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf15 thresholdOK eq4 checked15
private noncomputable def box48 : List (Fin 29) := [2,6,8,11,15,19,24]
private noncomputable def pos16 := box48 :: pos14
private noncomputable def neg16 := box48 :: seedNeg
private noncomputable def mask16 := fullMask 1 box48 ||| mask14
private theorem eq16 : fullUnion 1 pos16 = mask16 := congrArg (fun a => fullMask 1 box48 ||| a) eq14
private noncomputable def box49 : List (Fin 29) := [3,4,11,19,21,23,27]
private noncomputable def box50 : List (Fin 29) := [2,5,12,13,22,26,27]
private noncomputable def box51 : List (Fin 29) := [4,5,9,14,19,24,27]
private noncomputable def box52 : List (Fin 29) := [4,5,10,15,18,23,27]
private noncomputable def box53 : List (Fin 29) := [1,4,10,17,25,27,28]
private noncomputable def box54 : List (Fin 29) := [1,5,10,16,22,26,28]
private noncomputable def box55 : List (Fin 29) := [1,7,10,18,22,26,27]
private noncomputable def box56 : List (Fin 29) := [1,8,10,17,22,26,27]
private noncomputable def leaf17 : SignCertificate.Tree 29 := .leaf [(1653,box9),(5046,box48),(406,box49),(58,box50),(29,box51),(116,box52),(203,box53),(783,box54),(232,box55),(754,box56),(1653,box10)] [] 2639
private theorem checked17 : leaf17.checkCount tally 6 376740 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 28 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box57 : List (Fin 29) := [1,3,6,9,19,22,27]
private noncomputable def pos18 := box57 :: pos16
private noncomputable def neg18 := box57 :: seedNeg
private noncomputable def mask18 := fullMask 1 box57 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box57 ||| a) eq16
private noncomputable def box58 : List (Fin 29) := [2,8,12,16,21,23,25]
private noncomputable def box59 : List (Fin 29) := [5,7,10,13,17,23,26]
private noncomputable def box60 : List (Fin 29) := [7,8,11,15,18,21,24]
private noncomputable def box61 : List (Fin 29) := [4,9,11,15,16,24,25]
private noncomputable def box62 : List (Fin 29) := [9,10,11,13,16,22,25]
private noncomputable def box63 : List (Fin 29) := [2,9,13,15,17,24,26]
private noncomputable def box64 : List (Fin 29) := [2,7,11,14,21,24,26]
private noncomputable def box65 : List (Fin 29) := [5,8,10,14,17,23,25]
private noncomputable def box66 : List (Fin 29) := [7,10,12,14,16,23,24]
private noncomputable def box67 : List (Fin 29) := [8,9,11,14,16,21,25]
private noncomputable def box68 : List (Fin 29) := [5,7,13,15,16,23,25]
private noncomputable def box69 : List (Fin 29) := [6,8,11,15,16,22,25]
private noncomputable def box70 : List (Fin 29) := [5,8,11,15,16,23,25]
private noncomputable def leaf19 : SignCertificate.Tree 29 := .leaf [(116,box58),(2581,box9),(4263,box57),(116,box59),(261,box60),(29,box61),(87,box62),(1073,box63),(232,box64),(232,box65),(1421,box10),(145,box66),(812,box67),(145,box68),(522,box69),(899,box70)] [(1160,box3)] 2842
private theorem checked19 : leaf19.checkCount tally 6 376740 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 28 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box71 : List (Fin 29) := [1,5,8,15,16,19,23]
private noncomputable def pos20 := box71 :: pos18
private noncomputable def neg20 := box71 :: seedNeg
private noncomputable def mask20 := fullMask 1 box71 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box71 ||| a) eq18
private noncomputable def box72 : List (Fin 29) := [3,8,9,11,22,26,27]
private noncomputable def box73 : List (Fin 29) := [3,6,11,13,19,25,26]
private noncomputable def box74 : List (Fin 29) := [3,7,9,12,19,25,27]
private noncomputable def box75 : List (Fin 29) := [3,7,9,13,18,24,27]
private noncomputable def box76 : List (Fin 29) := [2,7,10,14,22,25,26]
private noncomputable def box77 : List (Fin 29) := [2,7,9,13,22,25,27]
private noncomputable def box78 : List (Fin 29) := [3,7,9,13,22,24,26]
private noncomputable def box79 : List (Fin 29) := [2,7,10,11,22,25,28]
private noncomputable def box80 : List (Fin 29) := [4,7,9,11,20,25,27]
private noncomputable def box81 : List (Fin 29) := [2,6,11,13,22,24,27]
private noncomputable def leaf21 : SignCertificate.Tree 29 := .leaf [(174,box9),(290,box71),(58,box72),(58,box73),(29,box74),(29,box75),(29,box10),(29,box76),(29,box77),(29,box78),(29,box79),(29,box80),(29,box81)] [] 203
private theorem checked21 : leaf21.checkCount tally 6 376740 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 28 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box82 : List (Fin 29) := [2,5,6,9,13,21,26]
private noncomputable def pos22 := box82 :: pos20
private noncomputable def neg22 := box82 :: seedNeg
private noncomputable def mask22 : Nat := unionDigits% 29 1 1 seedMask [1,4,7,11,14,19,27] [0,5,8,13,15,21,28] [0,8,9,15,17,23,27] [1,5,8,11,17,22,25] [2,6,8,11,15,19,24] [1,3,6,9,19,22,27] [1,5,8,15,16,19,23] [2,5,6,9,13,21,26]
private theorem cached22 : fullMask 1 box82 ||| mask20 = mask22 := by decide +kernel
private theorem eq22 : fullUnion 1 pos22 = mask22 := (congrArg (fun a => fullMask 1 box82 ||| a) eq20).trans cached22
private noncomputable def box83 : List (Fin 29) := [3,9,11,15,17,24,25]
private noncomputable def box84 : List (Fin 29) := [1,11,16,19,21,24,25]
private noncomputable def box85 : List (Fin 29) := [3,8,13,16,17,22,25]
private noncomputable def box86 : List (Fin 29) := [1,10,14,16,19,23,27]
private noncomputable def box87 : List (Fin 29) := [1,8,16,17,19,23,27]
private noncomputable def box88 : List (Fin 29) := [6,8,11,16,17,22,24]
private noncomputable def leaf23 : SignCertificate.Tree 29 := .leaf [(203,box9),(348,box82),(29,box83),(145,box84),(29,box85),(29,box86),(29,box87),(29,box88)] [] 203
private theorem checked23 : leaf23.checkCount tally 6 376740 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 28 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box89 : List (Fin 29) := [0,3,7,11,19,26,28]
private noncomputable def pos24 := box89 :: pos22
private noncomputable def neg24 := box89 :: seedNeg
private noncomputable def mask24 := fullMask 1 box89 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box89 ||| a) eq22
private noncomputable def box90 : List (Fin 29) := [0,6,11,15,22,23,25]
private noncomputable def pos25 := box90 :: pos22
private noncomputable def neg25 := box90 :: neg24
private noncomputable def mask25 := fullMask 1 box90 ||| mask22
private theorem eq25 : fullUnion 1 pos25 = mask25 := congrArg (fun a => fullMask 1 box90 ||| a) eq22
private noncomputable def box91 : List (Fin 29) := [2,5,10,14,17,20,21]
private noncomputable def pos26 := box91 :: pos22
private noncomputable def neg26 := box91 :: neg25
private noncomputable def mask26 := fullMask 1 box91 ||| mask22
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box91 ||| a) eq22
private noncomputable def box92 : List (Fin 29) := [2,8,12,13,17,25,27]
private noncomputable def box93 : List (Fin 29) := [1,9,14,17,18,24,27]
private noncomputable def box94 : List (Fin 29) := [1,7,13,17,21,23,27]
private noncomputable def box95 : List (Fin 29) := [4,8,9,16,18,24,25]
private noncomputable def box96 : List (Fin 29) := [4,8,9,13,16,24,27]
private noncomputable def box97 : List (Fin 29) := [7,11,12,16,17,18,26]
private noncomputable def box98 : List (Fin 29) := [5,8,12,13,18,19,27]
private noncomputable def leaf27 : SignCertificate.Tree 29 := .leaf [(29,box92),(551,box89),(667,box91),(87,box93),(29,box94),(116,box95),(406,box96),(58,box9),(493,box90),(29,box97),(58,box98)] [] 609
private theorem checked27 : leaf27.checkCount tally 6 376740 mask22 pos22 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 28 6 pos22 neg26 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf27 thresholdOK eq22 checked27
private noncomputable def box99 : List (Fin 29) := [4,8,9,13,14,17,21]
private noncomputable def pos28 := box99 :: pos26
private noncomputable def neg28 := box99 :: neg25
private noncomputable def mask28 := fullMask 1 box99 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box99 ||| a) eq26
private noncomputable def box100 : List (Fin 29) := [2,5,10,17,20,24,27]
private noncomputable def box101 : List (Fin 29) := [2,10,13,16,18,23,25]
private noncomputable def box102 : List (Fin 29) := [2,5,12,16,20,23,27]
private noncomputable def box103 : List (Fin 29) := [2,5,15,16,20,24,26]
private noncomputable def box104 : List (Fin 29) := [1,6,13,17,20,24,27]
private noncomputable def leaf29 : SignCertificate.Tree 29 := .leaf [(203,box89),(232,box99),(174,box90),(116,box100),(29,box101),(29,box102),(29,box103),(29,box104)] [] 203
private theorem checked29 : leaf29.checkCount tally 6 376740 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 28 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box105 : List (Fin 29) := [1,5,10,13,18,21,24]
private noncomputable def pos30 := box105 :: pos28
private noncomputable def neg30 := box105 :: neg25
private noncomputable def mask30 := fullMask 1 box105 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box105 ||| a) eq28
private noncomputable def box106 : List (Fin 29) := [3,7,9,15,17,23,27]
private noncomputable def box107 : List (Fin 29) := [4,6,9,14,16,25,27]
private noncomputable def box108 : List (Fin 29) := [4,9,13,14,16,20,26]
private noncomputable def box109 : List (Fin 29) := [2,8,12,15,17,22,27]
private noncomputable def box110 : List (Fin 29) := [4,8,12,14,16,23,25]
private noncomputable def leaf31 : SignCertificate.Tree 29 := .leaf [(174,box89),(348,box105),(145,box106),(29,box107),(29,box108),(58,box109),(29,box110),(29,box90),(29,box9)] [(29,box3)] 203
private theorem checked31 : leaf31.checkCount tally 6 376740 mask28 pos28 neg30 := by decide +kernel
private theorem ok31 : SignCertificate.Excludes 28 6 pos28 neg30 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf31 thresholdOK eq28 checked31
private noncomputable def box111 : List (Fin 29) := [2,4,9,13,16,17,26]
private noncomputable def pos32 := box111 :: pos30
private noncomputable def neg32 := box111 :: neg25
private noncomputable def mask32 := fullMask 1 box111 ||| mask30
private theorem eq32 : fullUnion 1 pos32 = mask32 := congrArg (fun a => fullMask 1 box111 ||| a) eq30
private noncomputable def box112 : List (Fin 29) := [1,8,10,14,20,24,28]
private noncomputable def box113 : List (Fin 29) := [5,8,10,17,20,21,24]
private noncomputable def box114 : List (Fin 29) := [5,8,12,14,19,21,24]
private noncomputable def leaf33 : SignCertificate.Tree 29 := .leaf [(145,box89),(261,box111),(29,box9),(203,box90),(29,box112),(116,box113),(58,box114)] [] 203
private theorem checked33 : leaf33.checkCount tally 6 376740 mask30 pos30 neg32 := by decide +kernel
private theorem ok33 : SignCertificate.Excludes 28 6 pos30 neg32 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf33 thresholdOK eq30 checked33
private noncomputable def box115 : List (Fin 29) := [4,5,9,14,16,18,21]
private noncomputable def pos34 := box115 :: pos32
private noncomputable def neg34 := box115 :: neg25
private noncomputable def mask34 := fullMask 1 box115 ||| mask32
private theorem eq34 : fullUnion 1 pos34 = mask34 := congrArg (fun a => fullMask 1 box115 ||| a) eq32
private noncomputable def box116 : List (Fin 29) := [2,7,10,17,20,23,26]
private noncomputable def box117 : List (Fin 29) := [2,8,13,15,19,23,25]
private noncomputable def box118 : List (Fin 29) := [2,9,10,12,20,24,27]
private noncomputable def box119 : List (Fin 29) := [2,8,12,13,17,24,27]
private noncomputable def box120 : List (Fin 29) := [1,8,11,15,20,24,27]
private noncomputable def leaf35 : SignCertificate.Tree 29 := .leaf [(58,box116),(203,box89),(232,box115),(29,box117),(174,box90),(58,box118),(58,box119),(29,box120)] [] 203
private theorem checked35 : leaf35.checkCount tally 6 376740 mask32 pos32 neg34 := by decide +kernel
private theorem ok35 : SignCertificate.Excludes 28 6 pos32 neg34 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf35 thresholdOK eq32 checked35
private noncomputable def box121 : List (Fin 29) := [1,3,5,11,17,24,27]
private noncomputable def pos36 := box121 :: pos34
private noncomputable def neg36 := box121 :: neg25
private noncomputable def mask36 := fullMask 1 box121 ||| mask34
private theorem eq36 : fullUnion 1 pos36 = mask36 := congrArg (fun a => fullMask 1 box121 ||| a) eq34
private noncomputable def box122 : List (Fin 29) := [2,8,12,16,19,21,26]
private noncomputable def box123 : List (Fin 29) := [4,9,10,14,16,22,26]
private noncomputable def box124 : List (Fin 29) := [2,7,10,15,21,23,26]
private noncomputable def box125 : List (Fin 29) := [5,8,14,15,19,21,23]
private noncomputable def box126 : List (Fin 29) := [2,8,10,14,20,22,27]
private noncomputable def box127 : List (Fin 29) := [2,8,10,14,17,22,28]
private noncomputable def box128 : List (Fin 29) := [5,8,9,13,18,22,26]
private noncomputable def box129 : List (Fin 29) := [6,9,10,13,16,21,26]
private noncomputable def box130 : List (Fin 29) := [6,8,9,16,19,21,25]
private noncomputable def box131 : List (Fin 29) := [7,9,10,14,18,22,24]
private noncomputable def box132 : List (Fin 29) := [3,8,10,16,19,22,25]
private noncomputable def leaf37 : SignCertificate.Tree 29 := .leaf [(1276,box121),(29,box122),(87,box123),(522,box124),(29,box125),(464,box90),(116,box126),(87,box127),(928,box9),(29,box128),(348,box129),(435,box130),(116,box131),(116,box132)] [(377,box3)] 1015
private theorem checked37 : leaf37.checkCount tally 6 376740 mask34 pos34 neg36 := by decide +kernel
private theorem ok37 : SignCertificate.Excludes 28 6 pos34 neg36 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf37 thresholdOK eq34 checked37
private noncomputable def box133 : List (Fin 29) := [1,8,10,13,16,21,23]
private noncomputable def pos38 := box133 :: pos36
private noncomputable def neg38 := box133 :: neg25
private noncomputable def mask38 := fullMask 1 box133 ||| mask36
private theorem eq38 : fullUnion 1 pos38 = mask38 := congrArg (fun a => fullMask 1 box133 ||| a) eq36
private noncomputable def box134 : List (Fin 29) := [5,6,7,15,18,25,27]
private noncomputable def box135 : List (Fin 29) := [4,6,15,17,19,20,25]
private noncomputable def box136 : List (Fin 29) := [3,5,9,17,20,22,27]
private noncomputable def box137 : List (Fin 29) := [3,5,9,14,18,25,27]
private noncomputable def box138 : List (Fin 29) := [3,6,9,17,18,24,26]
private noncomputable def box139 : List (Fin 29) := [4,6,12,15,17,20,27]
private noncomputable def box140 : List (Fin 29) := [2,5,9,15,20,25,27]
private noncomputable def box141 : List (Fin 29) := [3,6,9,15,17,24,27]
private noncomputable def box142 : List (Fin 29) := [4,7,12,15,18,22,24]
private noncomputable def box143 : List (Fin 29) := [2,5,12,17,19,24,26]
private noncomputable def box144 : List (Fin 29) := [4,6,8,17,18,22,27]
private noncomputable def box145 : List (Fin 29) := [4,6,9,14,18,22,27]
private noncomputable def box146 : List (Fin 29) := [4,7,9,17,19,22,25]
private noncomputable def box147 : List (Fin 29) := [4,5,7,15,20,25,27]
private noncomputable def leaf39 : SignCertificate.Tree 29 := .leaf [(493,box89),(1131,box133),(116,box134),(29,box135),(174,box90),(319,box9),(29,box136),(58,box137),(87,box138),(58,box139),(261,box140),(145,box141),(29,box142),(232,box143),(29,box144),(174,box145),(58,box146),(116,box147)] [(174,box18)] 812
private theorem checked39 : leaf39.checkCount tally 6 376740 mask36 pos36 neg38 := by decide +kernel
private theorem ok39 : SignCertificate.Excludes 28 6 pos36 neg38 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf39 thresholdOK eq36 checked39
private noncomputable def box148 : List (Fin 29) := [2,5,8,10,14,21,27]
private noncomputable def pos40 := box148 :: pos38
private noncomputable def neg40 := box148 :: neg25
private noncomputable def mask40 : Nat := unionDigits% 29 1 1 mask22 [2,5,10,14,17,20,21] [4,8,9,13,14,17,21] [1,5,10,13,18,21,24] [2,4,9,13,16,17,26] [4,5,9,14,16,18,21] [1,3,5,11,17,24,27] [1,8,10,13,16,21,23] [2,5,8,10,14,21,27]
private theorem cached40 : fullMask 1 box148 ||| mask38 = mask40 := by decide +kernel
private theorem eq40 : fullUnion 1 pos40 = mask40 := (congrArg (fun a => fullMask 1 box148 ||| a) eq38).trans cached40
private noncomputable def box149 : List (Fin 29) := [3,8,13,15,17,20,26]
private noncomputable def box150 : List (Fin 29) := [4,8,12,17,19,20,24]
private noncomputable def box151 : List (Fin 29) := [3,7,13,15,19,23,24]
private noncomputable def box152 : List (Fin 29) := [3,6,9,16,18,24,26]
private noncomputable def box153 : List (Fin 29) := [3,9,13,16,17,23,24]
private noncomputable def box154 : List (Fin 29) := [4,7,13,16,18,21,24]
private noncomputable def box155 : List (Fin 29) := [1,9,13,17,19,23,26]
private noncomputable def leaf41 : SignCertificate.Tree 29 := .leaf [(87,box89),(261,box148),(203,box90),(145,box9),(29,box149),(29,box150),(29,box151),(29,box152),(29,box153),(29,box154),(58,box155)] [(58,box3),(29,box17)] 203
private theorem checked41 : leaf41.checkCount tally 6 376740 mask38 pos38 neg40 := by decide +kernel
private theorem ok41 : SignCertificate.Excludes 28 6 pos38 neg40 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf41 thresholdOK eq38 checked41
private noncomputable def box156 : List (Fin 29) := [1,9,12,13,16,18,21]
private noncomputable def pos42 := box156 :: pos40
private noncomputable def neg42 := box156 :: neg25
private noncomputable def mask42 := fullMask 1 box156 ||| mask40
private theorem eq42 : fullUnion 1 pos42 = mask42 := congrArg (fun a => fullMask 1 box156 ||| a) eq40
private noncomputable def box157 : List (Fin 29) := [3,5,8,15,20,24,27]
private noncomputable def box158 : List (Fin 29) := [4,5,7,17,21,23,27]
private noncomputable def box159 : List (Fin 29) := [4,6,9,15,19,24,25]
private noncomputable def box160 : List (Fin 29) := [5,6,10,14,20,22,25]
private noncomputable def box161 : List (Fin 29) := [2,6,8,15,21,22,28]
private noncomputable def box162 : List (Fin 29) := [2,5,8,17,19,23,28]
private noncomputable def box163 : List (Fin 29) := [2,6,7,14,21,24,28]
private noncomputable def box164 : List (Fin 29) := [2,5,10,15,20,24,27]
private noncomputable def box165 : List (Fin 29) := [4,6,8,14,17,24,27]
private noncomputable def box166 : List (Fin 29) := [4,7,10,15,17,23,25]
private noncomputable def box167 : List (Fin 29) := [4,6,8,14,20,23,26]
private noncomputable def box168 : List (Fin 29) := [2,6,9,17,19,23,27]
private noncomputable def box169 : List (Fin 29) := [2,5,10,16,20,23,27]
private noncomputable def box170 : List (Fin 29) := [2,5,10,14,22,24,27]
private noncomputable def box171 : List (Fin 29) := [2,5,10,17,21,24,26]
private noncomputable def box172 : List (Fin 29) := [2,4,8,14,20,25,28]
private noncomputable def box173 : List (Fin 29) := [5,6,8,16,22,23,25]
private noncomputable def box174 : List (Fin 29) := [2,7,10,17,21,24,25]
private noncomputable def leaf43 : SignCertificate.Tree 29 := .leaf [(1624,box89),(2668,box156),(812,box157),(319,box158),(232,box159),(203,box160),(812,box90),(29,box161),(58,box162),(29,box163),(174,box164),(435,box165),(377,box166),(377,box167),(290,box168),(174,box169),(232,box170),(435,box171),(696,box172),(29,box173),(87,box174)] [] 2436
private theorem checked43 : leaf43.checkCount tally 6 376740 mask40 pos40 neg42 := by decide +kernel
private theorem ok43 : SignCertificate.Excludes 28 6 pos40 neg42 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf43 thresholdOK eq40 checked43
private noncomputable def box175 : List (Fin 29) := [1,2,6,8,19,26,27]
private noncomputable def pos44 := box175 :: pos42
private noncomputable def neg44 := box175 :: neg25
private noncomputable def mask44 := fullMask 1 box175 ||| mask42
private theorem eq44 : fullUnion 1 pos44 = mask44 := congrArg (fun a => fullMask 1 box175 ||| a) eq42
private noncomputable def box176 : List (Fin 29) := [4,5,14,18,19,23,24]
private noncomputable def box177 : List (Fin 29) := [3,5,13,16,18,24,25]
private noncomputable def box178 : List (Fin 29) := [5,10,13,14,17,22,23]
private noncomputable def box179 : List (Fin 29) := [5,9,12,15,17,22,23]
private noncomputable def box180 : List (Fin 29) := [5,9,12,13,17,22,24]
private noncomputable def box181 : List (Fin 29) := [5,7,11,15,17,22,24]
private noncomputable def box182 : List (Fin 29) := [2,10,11,14,19,24,25]
private noncomputable def box183 : List (Fin 29) := [2,9,11,14,21,23,25]
private noncomputable def box184 : List (Fin 29) := [3,10,13,14,18,20,25]
private noncomputable def box185 : List (Fin 29) := [3,7,10,13,16,21,28]
private noncomputable def box186 : List (Fin 29) := [5,10,11,13,16,21,25]
private noncomputable def box187 : List (Fin 29) := [3,9,11,16,17,21,25]
private noncomputable def box188 : List (Fin 29) := [5,9,10,13,20,22,24]
private noncomputable def box189 : List (Fin 29) := [5,7,10,14,20,22,24]
private noncomputable def box190 : List (Fin 29) := [4,7,10,15,21,22,24]
private noncomputable def box191 : List (Fin 29) := [4,9,10,14,20,22,24]
private noncomputable def box192 : List (Fin 29) := [3,9,13,15,17,23,24]
private noncomputable def box193 : List (Fin 29) := [5,8,10,15,18,22,24]
private noncomputable def box194 : List (Fin 29) := [3,7,10,13,18,23,26]
private noncomputable def leaf45 : SignCertificate.Tree 29 := .leaf [(87,box176),(725,box177),(5713,box175),(58,box178),(1421,box179),(348,box180),(783,box181),(87,box182),(87,box183),(1653,box90),(58,box184),(1479,box185),(1131,box186),(2146,box187),(4408,box9),(319,box188),(754,box189),(1044,box190),(348,box191),(1131,box192),(261,box193),(348,box194)] [] 5887
private theorem checked45 : leaf45.checkCount tally 6 376740 mask42 pos42 neg44 := by decide +kernel
private theorem ok45 : SignCertificate.Excludes 28 6 pos42 neg44 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf45 thresholdOK eq42 checked45
private noncomputable def box195 : List (Fin 29) := [4,5,9,10,13,17,25]
private noncomputable def pos46 := box195 :: pos44
private noncomputable def neg46 := box195 :: neg25
private noncomputable def mask46 := fullMask 1 box195 ||| mask44
private theorem eq46 : fullUnion 1 pos46 = mask46 := congrArg (fun a => fullMask 1 box195 ||| a) eq44
private noncomputable def box196 : List (Fin 29) := [2,8,14,15,21,23,24]
private noncomputable def box197 : List (Fin 29) := [1,8,15,17,18,22,27]
private noncomputable def box198 : List (Fin 29) := [3,10,13,16,18,20,24]
private noncomputable def box199 : List (Fin 29) := [3,6,14,18,20,21,24]
private noncomputable def box200 : List (Fin 29) := [1,11,14,15,20,21,27]
private noncomputable def box201 : List (Fin 29) := [1,6,12,18,21,22,27]
private noncomputable def box202 : List (Fin 29) := [2,9,14,18,20,21,24]
private noncomputable def box203 : List (Fin 29) := [3,7,14,15,20,21,24]
private noncomputable def box204 : List (Fin 29) := [3,7,11,16,20,22,24]
private noncomputable def box205 : List (Fin 29) := [1,8,12,16,20,22,27]
private noncomputable def box206 : List (Fin 29) := [2,7,15,18,20,22,24]
private noncomputable def box207 : List (Fin 29) := [2,8,14,16,19,23,24]
private noncomputable def box208 : List (Fin 29) := [2,6,10,15,20,22,27]
private noncomputable def box209 : List (Fin 29) := [1,6,12,16,20,23,27]
private noncomputable def box210 : List (Fin 29) := [1,6,12,15,20,24,27]
private noncomputable def box211 : List (Fin 29) := [2,6,13,16,18,22,26]
private noncomputable def leaf47 : SignCertificate.Tree 29 := .leaf [(1334,box89),(783,box196),(174,box197),(58,box90),(1566,box195),(58,box198),(87,box199),(58,box200),(406,box201),(58,box202),(290,box9),(29,box203),(116,box204),(377,box205),(145,box206),(290,box207),(58,box208),(493,box209),(58,box210),(290,box211)] [] 1624
private theorem checked47 : leaf47.checkCount tally 6 376740 mask44 pos44 neg46 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 28 6 pos44 neg46 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf47 thresholdOK eq44 checked47
private noncomputable def box212 : List (Fin 29) := [1,5,12,14,17,21,24]
private noncomputable def pos48 := box212 :: pos46
private noncomputable def neg48 := box212 :: neg25
private noncomputable def mask48 := fullMask 1 box212 ||| mask46
private theorem eq48 : fullUnion 1 pos48 = mask48 := congrArg (fun a => fullMask 1 box212 ||| a) eq46
private noncomputable def box213 : List (Fin 29) := [6,9,13,15,19,21,22]
private noncomputable def box214 : List (Fin 29) := [6,9,10,13,16,22,25]
private noncomputable def box215 : List (Fin 29) := [2,4,10,16,18,23,28]
private noncomputable def box216 : List (Fin 29) := [2,9,10,15,18,23,26]
private noncomputable def box217 : List (Fin 29) := [2,9,10,13,18,23,27]
private noncomputable def box218 : List (Fin 29) := [2,8,10,16,20,23,25]
private noncomputable def box219 : List (Fin 29) := [4,8,9,13,19,23,25]
private noncomputable def box220 : List (Fin 29) := [3,7,8,13,17,22,28]
private noncomputable def box221 : List (Fin 29) := [4,8,11,13,16,20,27]
private noncomputable def box222 : List (Fin 29) := [4,6,10,13,16,23,27]
private noncomputable def box223 : List (Fin 29) := [4,8,9,15,16,23,26]
private noncomputable def box224 : List (Fin 29) := [3,8,9,14,16,23,27]
private noncomputable def box225 : List (Fin 29) := [4,6,9,13,18,22,27]
private noncomputable def box226 : List (Fin 29) := [4,7,9,15,18,20,27]
private noncomputable def box227 : List (Fin 29) := [4,8,10,14,16,20,27]
private noncomputable def box228 : List (Fin 29) := [6,8,9,14,16,20,27]
private noncomputable def leaf49 : SignCertificate.Tree 29 := .leaf [(377,box213),(7337,box89),(783,box90),(10208,box212),(319,box214),(725,box215),(754,box216),(145,box217),(3915,box218),(1015,box219),(58,box220),(232,box221),(29,box222),(29,box223),(725,box224),(3625,box225),(725,box226),(493,box208),(1740,box227),(406,box228)] [] 8120
private theorem checked49 : leaf49.checkCount tally 6 376740 mask46 pos46 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 28 6 pos46 neg48 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf49 thresholdOK eq46 checked49
private noncomputable def box229 : List (Fin 29) := [1,2,5,9,19,24,28]
private noncomputable def pos50 := box229 :: pos48
private noncomputable def neg50 := box229 :: neg25
private noncomputable def mask50 := fullMask 1 box229 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box229 ||| a) eq48
private noncomputable def box230 : List (Fin 29) := [4,6,10,13,16,22,27]
private noncomputable def box231 : List (Fin 29) := [4,10,12,14,18,20,24]
private noncomputable def box232 : List (Fin 29) := [3,7,10,14,17,21,27]
private noncomputable def box233 : List (Fin 29) := [2,8,12,15,18,21,26]
private noncomputable def box234 : List (Fin 29) := [4,8,11,12,17,21,26]
private noncomputable def box235 : List (Fin 29) := [4,8,10,13,17,21,26]
private noncomputable def box236 : List (Fin 29) := [1,8,12,16,18,23,27]
private noncomputable def box237 : List (Fin 29) := [3,8,9,13,17,24,26]
private noncomputable def box238 : List (Fin 29) := [4,8,12,15,18,20,24]
private noncomputable def box239 : List (Fin 29) := [3,7,11,15,18,20,26]
private noncomputable def box240 : List (Fin 29) := [4,7,13,14,18,19,26]
private noncomputable def box241 : List (Fin 29) := [5,7,12,13,16,20,26]
private noncomputable def box242 : List (Fin 29) := [7,9,13,16,18,20,22]
private noncomputable def box243 : List (Fin 29) := [3,6,10,13,18,22,27]
private noncomputable def box244 : List (Fin 29) := [3,8,12,14,16,20,27]
private noncomputable def box245 : List (Fin 29) := [4,9,11,16,17,18,27]
private noncomputable def box246 : List (Fin 29) := [3,7,10,16,17,20,27]
private noncomputable def box247 : List (Fin 29) := [3,7,13,16,17,21,25]
private noncomputable def box248 : List (Fin 29) := [4,7,9,14,18,20,27]
private noncomputable def box249 : List (Fin 29) := [3,6,9,16,18,21,27]
private noncomputable def leaf51 : SignCertificate.Tree 29 := .leaf [(1044,box230),(17893,box90),(18473,box229),(2581,box231),(5249,box232),(2842,box233),(812,box234),(8671,box235),(2842,box236),(2842,box9),(58,box237),(203,box238),(2726,box239),(580,box10),(2842,box240),(2784,box241),(261,box242),(1653,box243),(5887,box244),(406,box245),(2117,box246),(3422,box247),(1914,box248),(203,box249)] [] 21315
private theorem checked51 : leaf51.checkCount tally 6 376740 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 28 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box250 : List (Fin 29) := [5,8,10,13,14,18,20]
private noncomputable def pos52 := box250 :: pos50
private noncomputable def neg52 := box250 :: neg25
private noncomputable def mask52 := fullMask 1 box250 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box250 ||| a) eq50
private noncomputable def box251 : List (Fin 29) := [1,6,9,17,21,24,27]
private noncomputable def box252 : List (Fin 29) := [1,4,14,17,22,23,27]
private noncomputable def box253 : List (Fin 29) := [2,4,9,16,21,24,27]
private noncomputable def box254 : List (Fin 29) := [2,7,14,16,17,24,25]
private noncomputable def box255 : List (Fin 29) := [3,6,12,15,17,21,26]
private noncomputable def box256 : List (Fin 29) := [2,9,12,16,17,23,25]
private noncomputable def leaf53 : SignCertificate.Tree 29 := .leaf [(174,box89),(203,box250),(29,box251),(29,box252),(145,box253),(145,box90),(29,box254),(29,box255),(29,box9),(29,box256)] [] 203
private theorem checked53 : leaf53.checkCount tally 6 376740 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 28 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box257 : List (Fin 29) := [3,5,9,13,16,21,24]
private noncomputable def pos54 := box257 :: pos52
private noncomputable def neg54 := box257 :: neg25
private noncomputable def mask54 := fullMask 1 box257 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box257 ||| a) eq52
private noncomputable def box258 : List (Fin 29) := [2,7,8,17,18,23,27]
private noncomputable def box259 : List (Fin 29) := [6,8,10,12,15,20,27]
private noncomputable def box260 : List (Fin 29) := [1,8,10,15,18,25,27]
private noncomputable def box261 : List (Fin 29) := [2,7,10,14,19,23,26]
private noncomputable def box262 : List (Fin 29) := [2,8,11,14,19,23,25]
private noncomputable def box263 : List (Fin 29) := [2,8,10,14,19,22,26]
private noncomputable def box264 : List (Fin 29) := [2,7,10,15,17,22,27]
private noncomputable def box265 : List (Fin 29) := [2,8,12,15,17,20,27]
private noncomputable def box266 : List (Fin 29) := [2,6,11,12,17,26,27]
private noncomputable def box267 : List (Fin 29) := [1,6,12,16,20,22,27]
private noncomputable def box268 : List (Fin 29) := [2,6,8,17,20,22,27]
private noncomputable def leaf55 : SignCertificate.Tree 29 := .leaf [(406,box89),(899,box257),(435,box90),(58,box258),(406,box9),(29,box259),(348,box260),(290,box261),(29,box262),(87,box263),(58,box264),(145,box265),(29,box266),(116,box267),(116,box268)] [(87,box3)] 812
private theorem checked55 : leaf55.checkCount tally 6 376740 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 28 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box269 : List (Fin 29) := [1,5,7,10,19,24,27]
private noncomputable def pos56 := box269 :: pos54
private noncomputable def neg56 := box269 :: neg25
private noncomputable def mask56 : Nat := unionDigits% 29 1 1 mask40 [1,9,12,13,16,18,21] [1,2,6,8,19,26,27] [4,5,9,10,13,17,25] [1,5,12,14,17,21,24] [1,2,5,9,19,24,28] [5,8,10,13,14,18,20] [3,5,9,13,16,21,24] [1,5,7,10,19,24,27]
private theorem cached56 : fullMask 1 box269 ||| mask54 = mask56 := by decide +kernel
private theorem eq56 : fullUnion 1 pos56 = mask56 := (congrArg (fun a => fullMask 1 box269 ||| a) eq54).trans cached56
private noncomputable def box270 : List (Fin 29) := [3,8,13,14,17,23,24]
private noncomputable def box271 : List (Fin 29) := [3,8,11,13,19,21,25]
private noncomputable def box272 : List (Fin 29) := [3,6,13,14,17,21,26]
private noncomputable def box273 : List (Fin 29) := [2,4,9,16,17,23,28]
private noncomputable def box274 : List (Fin 29) := [2,6,9,13,17,22,28]
private noncomputable def box275 : List (Fin 29) := [2,8,9,17,18,22,26]
private noncomputable def box276 : List (Fin 29) := [2,7,9,13,20,23,26]
private noncomputable def box277 : List (Fin 29) := [2,7,9,14,17,23,27]
private noncomputable def box278 : List (Fin 29) := [4,8,10,13,15,22,26]
private noncomputable def box279 : List (Fin 29) := [3,8,11,14,16,23,25]
private noncomputable def box280 : List (Fin 29) := [2,6,11,15,18,22,26]
private noncomputable def box281 : List (Fin 29) := [4,8,11,16,18,21,23]
private noncomputable def box282 : List (Fin 29) := [3,6,9,15,21,22,25]
private noncomputable def box283 : List (Fin 29) := [2,8,12,16,17,22,25]
private noncomputable def box284 : List (Fin 29) := [2,9,11,15,17,21,26]
private noncomputable def box285 : List (Fin 29) := [3,9,11,15,17,20,25]
private noncomputable def box286 : List (Fin 29) := [3,8,11,13,16,22,26]
private noncomputable def box287 : List (Fin 29) := [2,5,9,16,20,23,26]
private noncomputable def box288 : List (Fin 29) := [3,9,12,13,16,21,26]
private noncomputable def box289 : List (Fin 29) := [2,6,8,16,20,23,26]
private noncomputable def leaf57 : SignCertificate.Tree 29 := .leaf [(3103,box90),(9628,box9),(145,box270),(145,box271),(3248,box272),(12441,box269),(1160,box273),(1798,box274),(145,box275),(2465,box276),(145,box277),(145,box278),(2610,box279),(1160,box280),(1653,box281),(2117,box282),(3074,box283),(1334,box284),(1537,box285),(1044,box286),(145,box287),(1740,box288),(1160,box289)] [] 12586
private theorem checked57 : leaf57.checkCount tally 6 376740 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 28 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box290 : List (Fin 29) := [3,7,9,10,13,21,26]
private noncomputable def pos58 := box290 :: pos56
private noncomputable def neg58 := box290 :: neg25
private noncomputable def mask58 := fullMask 1 box290 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box290 ||| a) eq56
private noncomputable def box291 : List (Fin 29) := [1,5,8,16,20,23,28]
private noncomputable def box292 : List (Fin 29) := [3,6,8,13,17,23,27]
private noncomputable def box293 : List (Fin 29) := [2,5,9,14,18,24,27]
private noncomputable def box294 : List (Fin 29) := [2,5,12,17,19,22,25]
private noncomputable def box295 : List (Fin 29) := [2,6,8,14,17,25,27]
private noncomputable def box296 : List (Fin 29) := [1,6,10,15,18,25,27]
private noncomputable def box297 : List (Fin 29) := [1,6,13,15,17,24,27]
private noncomputable def box298 : List (Fin 29) := [1,6,15,16,19,24,25]
private noncomputable def box299 : List (Fin 29) := [2,8,11,16,19,22,24]
private noncomputable def box300 : List (Fin 29) := [2,5,11,15,19,21,27]
private noncomputable def box301 : List (Fin 29) := [2,5,11,16,18,21,27]
private noncomputable def box302 : List (Fin 29) := [1,4,15,16,19,23,27]
private noncomputable def box303 : List (Fin 29) := [2,4,11,15,18,23,27]
private noncomputable def box304 : List (Fin 29) := [1,5,10,17,20,23,27]
private noncomputable def box305 : List (Fin 29) := [5,7,8,15,17,22,25]
private noncomputable def box306 : List (Fin 29) := [1,4,8,17,22,25,27]
private noncomputable def box307 : List (Fin 29) := [1,6,8,16,22,24,27]
private noncomputable def box308 : List (Fin 29) := [1,5,12,17,19,24,26]
private noncomputable def box309 : List (Fin 29) := [4,5,8,12,18,24,27]
private noncomputable def box310 : List (Fin 29) := [4,7,11,15,17,19,25]
private noncomputable def box311 : List (Fin 29) := [2,5,12,15,16,24,27]
private noncomputable def box312 : List (Fin 29) := [2,6,11,16,17,22,26]
private noncomputable def box313 : List (Fin 29) := [2,5,8,14,17,23,28]
private noncomputable def leaf59 : SignCertificate.Tree 29 := .leaf [(348,box291),(7395,box90),(232,box89),(19372,box9),(1769,box292),(24998,box290),(2001,box293),(4524,box294),(1537,box295),(1247,box296),(232,box297),(9454,box298),(7946,box299),(667,box300),(1334,box301),(2436,box302),(725,box303),(7279,box304),(696,box305),(1073,box306),(4263,box307),(667,box308),(2320,box309),(1073,box310),(116,box311),(1102,box312),(7047,box313)] [] 26999
private theorem checked59 : leaf59.checkCount tally 6 376740 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 28 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box314 : List (Fin 29) := [2,5,9,15,20,22,24]
private noncomputable def pos60 := box314 :: pos58
private noncomputable def neg60 := box314 :: neg25
private noncomputable def mask60 := fullMask 1 box314 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box314 ||| a) eq58
private noncomputable def box315 : List (Fin 29) := [1,7,11,14,17,24,27]
private noncomputable def box316 : List (Fin 29) := [1,6,10,14,18,25,27]
private noncomputable def box317 : List (Fin 29) := [4,8,12,13,17,19,25]
private noncomputable def box318 : List (Fin 29) := [4,7,10,13,17,21,25]
private noncomputable def box319 : List (Fin 29) := [3,8,10,12,16,21,27]
private noncomputable def box320 : List (Fin 29) := [3,6,10,14,16,21,27]
private noncomputable def box321 : List (Fin 29) := [1,8,10,15,19,23,26]
private noncomputable def box322 : List (Fin 29) := [4,6,9,13,16,23,26]
private noncomputable def box323 : List (Fin 29) := [3,8,10,13,17,22,25]
private noncomputable def box324 : List (Fin 29) := [2,6,8,13,17,25,27]
private noncomputable def box325 : List (Fin 29) := [1,7,11,15,17,23,27]
private noncomputable def box326 : List (Fin 29) := [1,6,11,16,19,23,26]
private noncomputable def box327 : List (Fin 29) := [1,7,13,17,18,23,25]
private noncomputable def box328 : List (Fin 29) := [5,6,8,13,18,23,25]
private noncomputable def leaf61 : SignCertificate.Tree 29 := .leaf [(116,box9),(87,box89),(174,box314),(29,box315),(29,box316),(29,box317),(29,box318),(58,box319),(29,box320),(29,box321),(29,box322),(29,box323),(29,box324),(29,box325),(58,box326),(29,box327),(29,box328)] [] 203
private theorem checked61 : leaf61.checkCount tally 6 376740 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 28 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box329 : List (Fin 29) := [1,7,11,13,18,24,26]
private noncomputable def box330 : List (Fin 29) := [1,7,11,13,15,25,27]
private noncomputable def box331 : List (Fin 29) := [1,7,10,16,19,20,27]
private noncomputable def box332 : List (Fin 29) := [2,7,10,13,19,22,25]
private noncomputable def box333 : List (Fin 29) := [7,8,13,15,16,17,23]
private noncomputable def box334 : List (Fin 29) := [4,6,11,16,17,19,24]
private noncomputable def box335 : List (Fin 29) := [6,9,12,14,16,17,23]
private noncomputable def box336 : List (Fin 29) := [4,5,8,9,21,24,27]
private noncomputable def box337 : List (Fin 29) := [3,6,8,9,15,24,28]
private noncomputable def box338 : List (Fin 29) := [3,5,12,15,19,20,25]
private noncomputable def box339 : List (Fin 29) := [2,4,9,16,17,23,27]
private noncomputable def box340 : List (Fin 29) := [2,6,9,15,20,21,26]
private noncomputable def box341 : List (Fin 29) := [3,5,10,12,17,23,26]
private noncomputable def box342 : List (Fin 29) := [1,8,10,14,16,23,27]
private noncomputable def box343 : List (Fin 29) := [3,5,6,13,20,23,27]
private noncomputable def box344 : List (Fin 29) := [3,5,6,14,21,24,26]
private noncomputable def box345 : List (Fin 29) := [1,5,10,16,18,23,27]
private noncomputable def box346 : List (Fin 29) := [5,7,10,14,16,21,23]
private noncomputable def box347 : List (Fin 29) := [3,6,10,14,17,21,25]
private noncomputable def box348 : List (Fin 29) := [1,7,8,16,20,22,27]
private noncomputable def box349 : List (Fin 29) := [1,8,13,16,19,21,24]
private noncomputable def box350 : List (Fin 29) := [1,5,8,14,18,22,28]
private noncomputable def box351 : List (Fin 29) := [1,8,9,15,18,22,27]
private noncomputable def leaf62 : SignCertificate.Tree 29 := .leaf [(9976,box329),(20068,box330),(3625,box331),(69774,box332),(8584,box333),(9425,box334),(2349,box335),(41180,box90),(26187,box336),(20184,box337),(1595,box338),(32132,box89),(89494,box9),(42891,box339),(50141,box340),(69368,box341),(9744,box342),(8149,box343),(1189,box344),(21286,box345),(8845,box346),(30189,box347),(9802,box348),(46255,box349),(20996,box350),(21054,box351)] [] 162806
private theorem checked62 : leaf62.checkCount tally 6 376740 mask60 pos60 neg25 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 28 6 pos60 neg25 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf62 thresholdOK eq60 checked62
private theorem ok60 : SignCertificate.Excludes 28 6 pos58 neg25 := SignCertificate.splitExcludes box314 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 28 6 pos56 neg25 := SignCertificate.splitExcludes box290 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 28 6 pos54 neg25 := SignCertificate.splitExcludes box269 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 28 6 pos52 neg25 := SignCertificate.splitExcludes box257 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 28 6 pos50 neg25 := SignCertificate.splitExcludes box250 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 28 6 pos48 neg25 := SignCertificate.splitExcludes box229 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 28 6 pos46 neg25 := SignCertificate.splitExcludes box212 (by decide) ok50 ok49
private theorem ok46 : SignCertificate.Excludes 28 6 pos44 neg25 := SignCertificate.splitExcludes box195 (by decide) ok48 ok47
private theorem ok44 : SignCertificate.Excludes 28 6 pos42 neg25 := SignCertificate.splitExcludes box175 (by decide) ok46 ok45
private theorem ok42 : SignCertificate.Excludes 28 6 pos40 neg25 := SignCertificate.splitExcludes box156 (by decide) ok44 ok43
private theorem ok40 : SignCertificate.Excludes 28 6 pos38 neg25 := SignCertificate.splitExcludes box148 (by decide) ok42 ok41
private theorem ok38 : SignCertificate.Excludes 28 6 pos36 neg25 := SignCertificate.splitExcludes box133 (by decide) ok40 ok39
private theorem ok36 : SignCertificate.Excludes 28 6 pos34 neg25 := SignCertificate.splitExcludes box121 (by decide) ok38 ok37
private theorem ok34 : SignCertificate.Excludes 28 6 pos32 neg25 := SignCertificate.splitExcludes box115 (by decide) ok36 ok35
private theorem ok32 : SignCertificate.Excludes 28 6 pos30 neg25 := SignCertificate.splitExcludes box111 (by decide) ok34 ok33
private theorem ok30 : SignCertificate.Excludes 28 6 pos28 neg25 := SignCertificate.splitExcludes box105 (by decide) ok32 ok31
private theorem ok28 : SignCertificate.Excludes 28 6 pos26 neg25 := SignCertificate.splitExcludes box99 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 28 6 pos22 neg25 := SignCertificate.splitExcludes box91 (by decide) ok28 ok27
private noncomputable def box352 : List (Fin 29) := [2,6,10,12,15,18,24]
private noncomputable def pos63 := box352 :: pos25
private noncomputable def neg63 := box352 :: neg24
private noncomputable def mask63 := fullMask 1 box352 ||| mask25
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box352 ||| a) eq25
private noncomputable def box353 : List (Fin 29) := [5,7,9,14,16,22,27]
private noncomputable def box354 : List (Fin 29) := [4,7,9,16,20,22,25]
private noncomputable def box355 : List (Fin 29) := [4,7,9,14,21,23,25]
private noncomputable def box356 : List (Fin 29) := [1,9,13,17,21,22,27]
private noncomputable def leaf64 : SignCertificate.Tree 29 := .leaf [(174,box89),(29,box9),(261,box352),(29,box353),(174,box10),(116,box354),(29,box355),(29,box356)] [] 203
private theorem checked64 : leaf64.checkCount tally 6 376740 mask25 pos25 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 28 6 pos25 neg63 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf64 thresholdOK eq25 checked64
private noncomputable def box357 : List (Fin 29) := [1,2,12,15,18,22,24]
private noncomputable def pos65 := box357 :: pos63
private noncomputable def neg65 := box357 :: neg24
private noncomputable def mask65 := fullMask 1 box357 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box357 ||| a) eq63
private noncomputable def box358 : List (Fin 29) := [4,6,10,13,17,22,27]
private noncomputable def box359 : List (Fin 29) := [4,6,10,14,16,23,27]
private noncomputable def box360 : List (Fin 29) := [5,7,10,14,17,23,25]
private noncomputable def box361 : List (Fin 29) := [6,8,9,13,16,21,27]
private noncomputable def box362 : List (Fin 29) := [5,8,9,13,19,23,25]
private noncomputable def box363 : List (Fin 29) := [4,8,9,14,19,20,27]
private noncomputable def box364 : List (Fin 29) := [4,6,9,16,21,23,25]
private noncomputable def box365 : List (Fin 29) := [5,6,9,16,20,21,26]
private noncomputable def box366 : List (Fin 29) := [4,8,11,15,17,21,25]
private noncomputable def box367 : List (Fin 29) := [3,6,9,13,20,23,27]
private noncomputable def box368 : List (Fin 29) := [3,6,9,14,17,25,27]
private noncomputable def box369 : List (Fin 29) := [5,8,9,14,16,21,27]
private noncomputable def box370 : List (Fin 29) := [5,6,9,13,20,21,27]
private noncomputable def box371 : List (Fin 29) := [4,8,10,13,16,21,27]
private noncomputable def box372 : List (Fin 29) := [6,9,10,15,17,20,25]
private noncomputable def leaf66 : SignCertificate.Tree 29 := .leaf [(319,box89),(406,box357),(58,box358),(29,box359),(203,box360),(29,box361),(29,box362),(29,box363),(29,box364),(87,box365),(87,box9),(87,box366),(58,box367),(29,box368),(29,box369),(58,box370),(87,box371),(29,box372)] [] 406
private theorem checked66 : leaf66.checkCount tally 6 376740 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 28 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box373 : List (Fin 29) := [0,2,10,15,19,24,28]
private noncomputable def pos67 := box373 :: pos65
private noncomputable def neg67 := box373 :: neg24
private noncomputable def mask67 := fullMask 1 box373 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box373 ||| a) eq65
private noncomputable def box374 : List (Fin 29) := [4,6,8,9,12,19,25]
private noncomputable def pos68 := box374 :: pos65
private noncomputable def neg68 := box374 :: neg67
private noncomputable def mask68 := fullMask 1 box374 ||| mask65
private theorem eq68 : fullUnion 1 pos68 = mask68 := congrArg (fun a => fullMask 1 box374 ||| a) eq65
private noncomputable def box375 : List (Fin 29) := [2,7,13,16,18,21,27]
private noncomputable def box376 : List (Fin 29) := [3,7,10,15,17,21,27]
private noncomputable def box377 : List (Fin 29) := [3,7,11,14,16,22,27]
private noncomputable def box378 : List (Fin 29) := [3,11,14,16,17,22,24]
private noncomputable def box379 : List (Fin 29) := [3,7,11,15,18,21,26]
private noncomputable def box380 : List (Fin 29) := [1,11,14,16,18,23,27]
private noncomputable def leaf69 : SignCertificate.Tree 29 := .leaf [(29,box375),(174,box373),(203,box374),(174,box10),(58,box376),(87,box377),(29,box9),(29,box378),(29,box379),(29,box380)] [] 203
private theorem checked69 : leaf69.checkCount tally 6 376740 mask65 pos65 neg68 := by decide +kernel
private theorem ok69 : SignCertificate.Excludes 28 6 pos65 neg68 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf69 thresholdOK eq65 checked69
private noncomputable def box381 : List (Fin 29) := [1,4,6,9,18,23,27]
private noncomputable def pos70 := box381 :: pos68
private noncomputable def neg70 := box381 :: neg67
private noncomputable def mask70 := fullMask 1 box381 ||| mask68
private theorem eq70 : fullUnion 1 pos70 = mask70 := congrArg (fun a => fullMask 1 box381 ||| a) eq68
private noncomputable def box382 : List (Fin 29) := [4,8,12,14,16,22,25]
private noncomputable def box383 : List (Fin 29) := [3,9,10,14,17,22,26]
private noncomputable def box384 : List (Fin 29) := [3,7,11,13,19,22,26]
private noncomputable def box385 : List (Fin 29) := [3,7,13,15,17,23,25]
private noncomputable def box386 : List (Fin 29) := [3,8,14,15,19,20,25]
private noncomputable def box387 : List (Fin 29) := [5,8,11,15,16,21,25]
private noncomputable def box388 : List (Fin 29) := [5,8,11,14,17,20,25]
private noncomputable def box389 : List (Fin 29) := [5,9,12,13,17,20,25]
private noncomputable def box390 : List (Fin 29) := [7,8,12,13,16,21,25]
private noncomputable def box391 : List (Fin 29) := [3,11,13,14,17,21,25]
private noncomputable def box392 : List (Fin 29) := [2,8,13,15,19,21,26]
private noncomputable def box393 : List (Fin 29) := [2,8,14,15,21,22,25]
private noncomputable def box394 : List (Fin 29) := [2,9,13,16,17,22,26]
private noncomputable def box395 : List (Fin 29) := [5,7,12,15,17,22,24]
private noncomputable def leaf71 : SignCertificate.Tree 29 := .leaf [(551,box382),(2088,box373),(3451,box381),(203,box185),(493,box383),(696,box122),(203,box10),(551,box89),(1044,box384),(609,box9),(116,box385),(174,box386),(435,box387),(551,box388),(58,box389),(493,box390),(870,box391),(348,box392),(203,box393),(116,box394),(1044,box395)] [] 3451
private theorem checked71 : leaf71.checkCount tally 6 376740 mask68 pos68 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 28 6 pos68 neg70 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf71 thresholdOK eq68 checked71
private noncomputable def box396 : List (Fin 29) := [0,2,5,11,23,25,28]
private noncomputable def pos72 := box396 :: pos70
private noncomputable def neg72 := box396 :: neg67
private noncomputable def mask72 := fullMask 1 box396 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box396 ||| a) eq70
private noncomputable def box397 : List (Fin 29) := [4,8,9,12,15,18,22]
private noncomputable def pos73 := box397 :: pos70
private noncomputable def neg73 := box397 :: neg72
private noncomputable def mask73 := fullMask 1 box397 ||| mask70
private theorem eq73 : fullUnion 1 pos73 = mask73 := congrArg (fun a => fullMask 1 box397 ||| a) eq70
private noncomputable def box398 : List (Fin 29) := [2,7,10,14,20,25,26]
private noncomputable def box399 : List (Fin 29) := [1,6,14,16,20,24,27]
private noncomputable def box400 : List (Fin 29) := [3,7,12,16,18,21,25]
private noncomputable def box401 : List (Fin 29) := [3,7,11,16,20,21,25]
private noncomputable def box402 : List (Fin 29) := [3,7,10,14,19,24,25]
private noncomputable def box403 : List (Fin 29) := [3,7,12,14,17,20,27]
private noncomputable def box404 : List (Fin 29) := [3,6,12,14,17,21,27]
private noncomputable def box405 : List (Fin 29) := [3,7,10,15,18,20,27]
private noncomputable def box406 : List (Fin 29) := [1,7,10,16,21,25,27]
private noncomputable def leaf74 : SignCertificate.Tree 29 := .leaf [(29,box398),(493,box396),(812,box397),(261,box399),(145,box89),(87,box373),(29,box400),(116,box401),(29,box402),(435,box10),(87,box403),(87,box404),(116,box405),(58,box406)] [(145,box90),(116,box17)] 609
private theorem checked74 : leaf74.checkCount tally 6 376740 mask70 pos70 neg73 := by decide +kernel
private theorem ok74 : SignCertificate.Excludes 28 6 pos70 neg73 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf74 thresholdOK eq70 checked74
private noncomputable def box407 : List (Fin 29) := [1,3,9,15,17,22,27]
private noncomputable def pos75 := box407 :: pos73
private noncomputable def neg75 := box407 :: neg72
private noncomputable def mask75 := fullMask 1 box407 ||| mask73
private theorem eq75 : fullUnion 1 pos75 = mask75 := congrArg (fun a => fullMask 1 box407 ||| a) eq73
private noncomputable def box408 : List (Fin 29) := [2,8,13,16,19,21,25]
private noncomputable def box409 : List (Fin 29) := [2,7,13,15,19,21,26]
private noncomputable def box410 : List (Fin 29) := [5,8,10,13,16,21,26]
private noncomputable def box411 : List (Fin 29) := [5,7,11,13,16,21,26]
private noncomputable def box412 : List (Fin 29) := [6,8,12,14,18,20,24]
private noncomputable def box413 : List (Fin 29) := [6,7,10,16,19,21,24]
private noncomputable def box414 : List (Fin 29) := [2,7,10,14,19,24,26]
private noncomputable def box415 : List (Fin 29) := [5,7,13,16,18,20,24]
private noncomputable def box416 : List (Fin 29) := [4,7,10,13,18,21,26]
private noncomputable def box417 : List (Fin 29) := [4,8,11,15,18,19,26]
private noncomputable def box418 : List (Fin 29) := [4,7,10,14,19,20,26]
private noncomputable def box419 : List (Fin 29) := [4,6,11,14,16,23,26]
private noncomputable def box420 : List (Fin 29) := [5,10,12,16,18,19,24]
private noncomputable def box421 : List (Fin 29) := [4,7,12,15,16,23,25]
private noncomputable def box422 : List (Fin 29) := [6,9,12,13,16,23,24]
private noncomputable def box423 : List (Fin 29) := [4,10,12,15,16,23,24]
private noncomputable def leaf76 : SignCertificate.Tree 29 := .leaf [(986,box396),(232,box9),(1218,box407),(145,box408),(29,box409),(203,box410),(87,box411),(783,box412),(145,box413),(58,box414),(116,box415),(609,box416),(87,box417),(87,box418),(58,box419),(29,box420),(87,box421),(29,box422),(58,box423)] [] 1218
private theorem checked76 : leaf76.checkCount tally 6 376740 mask73 pos73 neg75 := by decide +kernel
private theorem ok76 : SignCertificate.Excludes 28 6 pos73 neg75 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf76 thresholdOK eq73 checked76
private noncomputable def box424 : List (Fin 29) := [1,8,12,14,17,21,24]
private noncomputable def pos77 := box424 :: pos75
private noncomputable def neg77 := box424 :: neg72
private noncomputable def mask77 : Nat := unionDigits% 29 1 1 mask22 [0,6,11,15,22,23,25] [2,6,10,12,15,18,24] [1,2,12,15,18,22,24] [4,6,8,9,12,19,25] [1,4,6,9,18,23,27] [4,8,9,12,15,18,22] [1,3,9,15,17,22,27] [1,8,12,14,17,21,24]
private theorem cached77 : fullMask 1 box424 ||| mask75 = mask77 := by decide +kernel
private theorem eq77 : fullUnion 1 pos77 = mask77 := (congrArg (fun a => fullMask 1 box424 ||| a) eq75).trans cached77
private noncomputable def box425 : List (Fin 29) := [4,7,9,13,16,22,27]
private noncomputable def box426 : List (Fin 29) := [3,7,10,16,19,20,26]
private noncomputable def box427 : List (Fin 29) := [6,7,10,13,18,19,27]
private noncomputable def box428 : List (Fin 29) := [3,6,10,14,18,22,26]
private noncomputable def box429 : List (Fin 29) := [3,6,9,15,18,23,26]
private noncomputable def box430 : List (Fin 29) := [4,6,9,15,19,20,27]
private noncomputable def box431 : List (Fin 29) := [3,9,11,15,18,20,25]
private noncomputable def box432 : List (Fin 29) := [2,5,13,18,19,22,26]
private noncomputable def leaf78 : SignCertificate.Tree 29 := .leaf [(174,box396),(29,box230),(87,box425),(203,box424),(29,box9),(87,box426),(29,box427),(58,box428),(29,box429),(58,box430),(29,box431),(29,box432)] [] 203
private theorem checked78 : leaf78.checkCount tally 6 376740 mask75 pos75 neg77 := by decide +kernel
private theorem ok78 : SignCertificate.Excludes 28 6 pos75 neg77 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf78 thresholdOK eq75 checked78
private noncomputable def box433 : List (Fin 29) := [1,6,12,13,17,20,27]
private noncomputable def pos79 := box433 :: pos77
private noncomputable def neg79 := box433 :: neg72
private noncomputable def mask79 := fullMask 1 box433 ||| mask77
private theorem eq79 : fullUnion 1 pos79 = mask79 := congrArg (fun a => fullMask 1 box433 ||| a) eq77
private noncomputable def box434 : List (Fin 29) := [3,6,8,15,19,22,26]
private noncomputable def box435 : List (Fin 29) := [3,9,10,15,19,22,24]
private noncomputable def box436 : List (Fin 29) := [4,8,11,16,17,21,24]
private noncomputable def box437 : List (Fin 29) := [3,8,9,14,18,21,26]
private noncomputable def box438 : List (Fin 29) := [4,7,9,14,16,22,26]
private noncomputable def box439 : List (Fin 29) := [3,7,13,16,18,21,24]
private noncomputable def box440 : List (Fin 29) := [4,7,10,14,18,21,25]
private noncomputable def box441 : List (Fin 29) := [4,5,9,16,19,21,26]
private noncomputable def box442 : List (Fin 29) := [5,8,10,15,18,22,23]
private noncomputable def box443 : List (Fin 29) := [4,7,10,14,16,23,25]
private noncomputable def leaf80 : SignCertificate.Tree 29 := .leaf [(145,box396),(203,box433),(58,box434),(58,box435),(58,box436),(58,box437),(58,box438),(29,box439),(29,box440),(58,box373),(29,box441),(29,box442),(29,box443)] [] 203
private theorem checked80 : leaf80.checkCount tally 6 376740 mask77 pos77 neg79 := by decide +kernel
private theorem ok80 : SignCertificate.Excludes 28 6 pos77 neg79 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf80 thresholdOK eq77 checked80
private noncomputable def box444 : List (Fin 29) := [3,8,10,14,16,20,22]
private noncomputable def pos81 := box444 :: pos79
private noncomputable def neg81 := box444 :: neg72
private noncomputable def mask81 := fullMask 1 box444 ||| mask79
private theorem eq81 : fullUnion 1 pos81 = mask81 := congrArg (fun a => fullMask 1 box444 ||| a) eq79
private noncomputable def box445 : List (Fin 29) := [1,5,12,15,19,26,27]
private noncomputable def box446 : List (Fin 29) := [4,7,12,13,18,19,26]
private noncomputable def box447 : List (Fin 29) := [4,7,12,14,17,18,27]
private noncomputable def box448 : List (Fin 29) := [1,6,13,18,19,24,26]
private noncomputable def box449 : List (Fin 29) := [1,6,12,16,19,24,27]
private noncomputable def box450 : List (Fin 29) := [1,7,9,17,19,25,27]
private noncomputable def box451 : List (Fin 29) := [1,6,11,15,21,24,27]
private noncomputable def box452 : List (Fin 29) := [6,7,9,12,15,21,27]
private noncomputable def box453 : List (Fin 29) := [4,7,9,13,17,21,26]
private noncomputable def box454 : List (Fin 29) := [1,4,13,15,21,25,27]
private noncomputable def box455 : List (Fin 29) := [5,7,12,15,18,19,24]
private noncomputable def box456 : List (Fin 29) := [4,6,9,13,18,21,26]
private noncomputable def box457 : List (Fin 29) := [2,6,9,14,18,23,27]
private noncomputable def box458 : List (Fin 29) := [1,9,12,15,18,24,27]
private noncomputable def box459 : List (Fin 29) := [4,9,13,15,17,19,24]
private noncomputable def leaf82 : SignCertificate.Tree 29 := .leaf [(29,box445),(696,box396),(812,box444),(116,box446),(29,box447),(116,box9),(203,box448),(261,box449),(58,box450),(116,box451),(58,box452),(435,box453),(58,box454),(116,box455),(29,box456),(116,box457),(87,box458),(29,box459)] [] 812
private theorem checked82 : leaf82.checkCount tally 6 376740 mask79 pos79 neg81 := by decide +kernel
private theorem ok82 : SignCertificate.Excludes 28 6 pos79 neg81 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf82 thresholdOK eq79 checked82
private noncomputable def box460 : List (Fin 29) := [1,9,10,13,19,22,26]
private noncomputable def pos83 := box460 :: pos81
private noncomputable def neg83 := box460 :: neg72
private noncomputable def mask83 := fullMask 1 box460 ||| mask81
private theorem eq83 : fullUnion 1 pos83 = mask83 := congrArg (fun a => fullMask 1 box460 ||| a) eq81
private noncomputable def box461 : List (Fin 29) := [3,6,8,14,17,21,27]
private noncomputable def box462 : List (Fin 29) := [3,6,8,12,17,24,26]
private noncomputable def box463 : List (Fin 29) := [3,7,8,15,17,24,25]
private noncomputable def box464 : List (Fin 29) := [4,6,12,15,16,21,25]
private noncomputable def box465 : List (Fin 29) := [4,7,9,16,18,21,24]
private noncomputable def box466 : List (Fin 29) := [2,7,11,16,19,21,25]
private noncomputable def box467 : List (Fin 29) := [2,5,7,14,20,23,27]
private noncomputable def box468 : List (Fin 29) := [2,5,8,15,18,23,27]
private noncomputable def box469 : List (Fin 29) := [5,7,13,15,16,20,24]
private noncomputable def box470 : List (Fin 29) := [5,7,12,16,17,20,23]
private noncomputable def box471 : List (Fin 29) := [2,7,8,15,17,23,27]
private noncomputable def box472 : List (Fin 29) := [2,7,12,15,17,20,27]
private noncomputable def box473 : List (Fin 29) := [3,7,11,16,18,21,24]
private noncomputable def box474 : List (Fin 29) := [3,7,11,15,16,22,25]
private noncomputable def box475 : List (Fin 29) := [3,7,10,15,19,20,25]
private noncomputable def box476 : List (Fin 29) := [3,6,8,11,16,24,27]
private noncomputable def box477 : List (Fin 29) := [4,7,10,15,17,22,24]
private noncomputable def box478 : List (Fin 29) := [1,4,12,16,20,24,27]
private noncomputable def box479 : List (Fin 29) := [2,8,11,15,19,23,24]
private noncomputable def box480 : List (Fin 29) := [4,6,8,15,17,23,25]
private noncomputable def box481 : List (Fin 29) := [6,7,11,15,17,19,24]
private noncomputable def box482 : List (Fin 29) := [2,6,11,15,18,23,25]
private noncomputable def leaf84 : SignCertificate.Tree 29 := .leaf [(1073,box396),(1769,box460),(957,box9),(1015,box461),(261,box462),(145,box463),(290,box464),(261,box465),(145,box466),(145,box467),(290,box468),(348,box469),(174,box470),(58,box471),(87,box472),(319,box473),(58,box474),(58,box475),(174,box476),(203,box477),(261,box478),(29,box479),(58,box480),(29,box481),(203,box482)] [] 2030
private theorem checked84 : leaf84.checkCount tally 6 376740 mask81 pos81 neg83 := by decide +kernel
private theorem ok84 : SignCertificate.Excludes 28 6 pos81 neg83 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf84 thresholdOK eq81 checked84
private noncomputable def box483 : List (Fin 29) := [1,8,11,19,22,23,24]
private noncomputable def box484 : List (Fin 29) := [1,8,11,16,19,23,26]
private noncomputable def box485 : List (Fin 29) := [1,8,11,15,18,23,27]
private noncomputable def box486 : List (Fin 29) := [1,8,13,15,20,23,25]
private noncomputable def box487 : List (Fin 29) := [2,7,10,14,17,23,25]
private noncomputable def box488 : List (Fin 29) := [4,6,7,9,15,25,27]
private noncomputable def box489 : List (Fin 29) := [6,7,8,11,13,21,27]
private noncomputable def box490 : List (Fin 29) := [4,5,6,9,21,24,27]
private noncomputable def box491 : List (Fin 29) := [3,6,8,12,13,24,27]
private noncomputable def box492 : List (Fin 29) := [4,6,9,12,13,22,27]
private noncomputable def box493 : List (Fin 29) := [1,3,11,18,22,24,26]
private noncomputable def box494 : List (Fin 29) := [3,5,9,16,17,21,25]
private noncomputable def box495 : List (Fin 29) := [3,5,10,11,17,22,26]
private noncomputable def box496 : List (Fin 29) := [3,5,7,17,20,21,25]
private noncomputable def box497 : List (Fin 29) := [3,5,7,15,17,22,26]
private noncomputable def box498 : List (Fin 29) := [2,5,8,12,19,22,27]
private noncomputable def box499 : List (Fin 29) := [1,2,9,19,21,26,27]
private noncomputable def box500 : List (Fin 29) := [2,5,13,15,19,22,24]
private noncomputable def box501 : List (Fin 29) := [2,6,9,13,16,22,27]
private noncomputable def box502 : List (Fin 29) := [6,7,9,12,16,21,24]
private noncomputable def box503 : List (Fin 29) := [5,6,9,12,14,21,26]
private noncomputable def leaf85 : SignCertificate.Tree 29 := .leaf [(174,box483),(957,box484),(493,box485),(609,box486),(812,box487),(2059,box9),(377,box488),(261,box489),(203,box490),(232,box491),(406,box492),(464,box493),(870,box494),(696,box495),(377,box496),(406,box497),(319,box498),(348,box499),(174,box500),(986,box373),(406,box501),(812,box502),(174,box503)] [] 3045
private theorem checked85 : leaf85.checkCount tally 6 376740 mask83 pos83 neg72 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 28 6 pos83 neg72 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf85 thresholdOK eq83 checked85
private theorem ok83 : SignCertificate.Excludes 28 6 pos81 neg72 := SignCertificate.splitExcludes box460 (by decide) ok85 ok84
private theorem ok81 : SignCertificate.Excludes 28 6 pos79 neg72 := SignCertificate.splitExcludes box444 (by decide) ok83 ok82
private theorem ok79 : SignCertificate.Excludes 28 6 pos77 neg72 := SignCertificate.splitExcludes box433 (by decide) ok81 ok80
private theorem ok77 : SignCertificate.Excludes 28 6 pos75 neg72 := SignCertificate.splitExcludes box424 (by decide) ok79 ok78
private theorem ok75 : SignCertificate.Excludes 28 6 pos73 neg72 := SignCertificate.splitExcludes box407 (by decide) ok77 ok76
private theorem ok73 : SignCertificate.Excludes 28 6 pos70 neg72 := SignCertificate.splitExcludes box397 (by decide) ok75 ok74
private noncomputable def box504 : List (Fin 29) := [1,5,8,12,13,23,27]
private noncomputable def pos86 := box504 :: pos72
private noncomputable def neg86 := box504 :: neg67
private noncomputable def mask86 := fullMask 1 box504 ||| mask72
private theorem eq86 : fullUnion 1 pos86 = mask86 := congrArg (fun a => fullMask 1 box504 ||| a) eq72
private noncomputable def box505 : List (Fin 29) := [4,7,9,14,18,21,26]
private noncomputable def box506 : List (Fin 29) := [3,6,11,16,19,22,25]
private noncomputable def box507 : List (Fin 29) := [3,7,13,17,18,22,24]
private noncomputable def box508 : List (Fin 29) := [3,8,11,15,17,20,26]
private noncomputable def box509 : List (Fin 29) := [6,7,10,14,17,21,25]
private noncomputable def box510 : List (Fin 29) := [4,9,10,14,17,21,25]
private noncomputable def box511 : List (Fin 29) := [2,6,13,16,19,22,26]
private noncomputable def leaf87 : SignCertificate.Tree 29 := .leaf [(174,box373),(145,box505),(203,box504),(145,box506),(29,box507),(29,box508),(29,box9),(29,box509),(29,box510),(29,box511)] [] 203
private theorem checked87 : leaf87.checkCount tally 6 376740 mask72 pos72 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 28 6 pos72 neg86 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf87 thresholdOK eq72 checked87
private noncomputable def box512 : List (Fin 29) := [1,5,9,13,16,20,27]
private noncomputable def pos88 := box512 :: pos86
private noncomputable def neg88 := box512 :: neg67
private noncomputable def mask88 : Nat := unionDigits% 29 1 1 mask22 [0,6,11,15,22,23,25] [2,6,10,12,15,18,24] [1,2,12,15,18,22,24] [4,6,8,9,12,19,25] [1,4,6,9,18,23,27] [0,2,5,11,23,25,28] [1,5,8,12,13,23,27] [1,5,9,13,16,20,27]
private theorem cached88 : fullMask 1 box512 ||| mask86 = mask88 := by decide +kernel
private theorem eq88 : fullUnion 1 pos88 = mask88 := (congrArg (fun a => fullMask 1 box512 ||| a) eq86).trans cached88
private noncomputable def box513 : List (Fin 29) := [4,6,8,17,18,23,26]
private noncomputable def box514 : List (Fin 29) := [5,7,11,14,18,21,24]
private noncomputable def box515 : List (Fin 29) := [2,6,10,17,20,23,26]
private noncomputable def box516 : List (Fin 29) := [4,8,12,15,18,22,23]
private noncomputable def box517 : List (Fin 29) := [4,8,11,14,17,22,24]
private noncomputable def box518 : List (Fin 29) := [4,6,12,15,18,21,25]
private noncomputable def box519 : List (Fin 29) := [3,6,12,14,20,22,25]
private noncomputable def box520 : List (Fin 29) := [3,7,11,15,17,23,25]
private noncomputable def box521 : List (Fin 29) := [3,7,10,14,18,24,25]
private noncomputable def box522 : List (Fin 29) := [5,8,10,12,17,23,25]
private noncomputable def box523 : List (Fin 29) := [2,8,10,16,21,23,25]
private noncomputable def box524 : List (Fin 29) := [4,7,9,15,18,22,25]
private noncomputable def box525 : List (Fin 29) := [2,8,12,15,18,24,25]
private noncomputable def box526 : List (Fin 29) := [4,6,10,15,18,23,25]
private noncomputable def box527 : List (Fin 29) := [4,7,10,12,17,23,26]
private noncomputable def box528 : List (Fin 29) := [2,8,12,17,21,23,24]
private noncomputable def leaf89 : SignCertificate.Tree 29 := .leaf [(435,box373),(87,box513),(58,box514),(1450,box512),(87,box515),(783,box89),(464,box516),(319,box517),(58,box518),(261,box519),(58,box520),(116,box521),(116,box522),(174,box523),(174,box524),(174,box525),(87,box526),(29,box527),(116,box528),(232,box10)] [(232,box18)] 1218
private theorem checked89 : leaf89.checkCount tally 6 376740 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 28 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box529 : List (Fin 29) := [1,6,13,14,17,20,23]
private noncomputable def pos90 := box529 :: pos88
private noncomputable def neg90 := box529 :: neg67
private noncomputable def mask90 := fullMask 1 box529 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box529 ||| a) eq88
private noncomputable def box530 : List (Fin 29) := [4,8,10,12,16,21,27]
private noncomputable def box531 : List (Fin 29) := [2,5,9,15,21,24,27]
private noncomputable def box532 : List (Fin 29) := [2,4,9,16,21,25,27]
private noncomputable def box533 : List (Fin 29) := [5,9,11,12,16,22,25]
private noncomputable def box534 : List (Fin 29) := [5,8,9,12,16,24,26]
private noncomputable def box535 : List (Fin 29) := [3,8,10,16,18,21,25]
private noncomputable def box536 : List (Fin 29) := [4,5,9,15,18,22,27]
private noncomputable def box537 : List (Fin 29) := [4,7,10,16,18,22,24]
private noncomputable def box538 : List (Fin 29) := [4,8,11,12,18,22,25]
private noncomputable def box539 : List (Fin 29) := [5,8,10,12,17,22,25]
private noncomputable def box540 : List (Fin 29) := [4,5,10,12,22,24,26]
private noncomputable def leaf91 : SignCertificate.Tree 29 := .leaf [(87,box373),(464,box529),(87,box530),(319,box89),(145,box531),(116,box532),(29,box533),(58,box534),(87,box535),(58,box536),(29,box537),(87,box538),(87,box539),(29,box540)] [] 406
private theorem checked91 : leaf91.checkCount tally 6 376740 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 28 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box541 : List (Fin 29) := [2,4,6,10,16,20,27]
private noncomputable def pos92 := box541 :: pos90
private noncomputable def neg92 := box541 :: neg67
private noncomputable def mask92 := fullMask 1 box541 ||| mask90
private theorem eq92 : fullUnion 1 pos92 = mask92 := congrArg (fun a => fullMask 1 box541 ||| a) eq90
private noncomputable def box542 : List (Fin 29) := [1,8,13,18,22,24,25]
private noncomputable def box543 : List (Fin 29) := [5,8,11,12,17,21,25]
private noncomputable def box544 : List (Fin 29) := [6,8,9,15,17,22,24]
private noncomputable def box545 : List (Fin 29) := [1,9,12,15,19,23,27]
private noncomputable def box546 : List (Fin 29) := [3,8,9,15,18,23,25]
private noncomputable def box547 : List (Fin 29) := [7,9,12,13,15,22,24]
private noncomputable def box548 : List (Fin 29) := [6,9,11,14,15,22,24]
private noncomputable def box549 : List (Fin 29) := [3,9,12,14,16,22,25]
private noncomputable def box550 : List (Fin 29) := [6,8,12,15,17,19,24]
private noncomputable def box551 : List (Fin 29) := [7,9,12,14,18,19,23]
private noncomputable def box552 : List (Fin 29) := [1,11,14,17,19,24,25]
private noncomputable def box553 : List (Fin 29) := [3,7,12,14,17,22,25]
private noncomputable def box554 : List (Fin 29) := [7,9,12,15,17,19,23]
private noncomputable def leaf93 : SignCertificate.Tree 29 := .leaf [(145,box373),(609,box9),(754,box10),(667,box89),(1334,box541),(58,box271),(464,box542),(145,box543),(145,box544),(87,box545),(406,box546),(145,box547),(377,box548),(87,box549),(29,box550),(87,box551),(116,box552),(145,box553),(87,box554)] [] 1421
private theorem checked93 : leaf93.checkCount tally 6 376740 mask90 pos90 neg92 := by decide +kernel
private theorem ok93 : SignCertificate.Excludes 28 6 pos90 neg92 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf93 thresholdOK eq90 checked93
private noncomputable def box555 : List (Fin 29) := [2,8,10,13,15,17,23]
private noncomputable def pos94 := box555 :: pos92
private noncomputable def neg94 := box555 :: neg67
private noncomputable def mask94 := fullMask 1 box555 ||| mask92
private theorem eq94 : fullUnion 1 pos94 = mask94 := congrArg (fun a => fullMask 1 box555 ||| a) eq92
private noncomputable def box556 : List (Fin 29) := [1,6,10,16,21,25,27]
private noncomputable def box557 : List (Fin 29) := [1,6,10,17,22,24,27]
private noncomputable def box558 : List (Fin 29) := [4,5,12,14,17,21,27]
private noncomputable def box559 : List (Fin 29) := [4,5,7,19,21,22,27]
private noncomputable def box560 : List (Fin 29) := [3,8,9,12,21,22,26]
private noncomputable def box561 : List (Fin 29) := [3,5,12,15,21,22,25]
private noncomputable def box562 : List (Fin 29) := [5,6,9,14,19,22,25]
private noncomputable def box563 : List (Fin 29) := [4,6,9,14,20,22,25]
private noncomputable def box564 : List (Fin 29) := [4,6,13,15,19,21,24]
private noncomputable def box565 : List (Fin 29) := [1,5,12,16,23,24,27]
private noncomputable def box566 : List (Fin 29) := [4,5,9,14,21,22,26]
private noncomputable def box567 : List (Fin 29) := [3,5,9,16,18,22,27]
private noncomputable def box568 : List (Fin 29) := [1,5,12,19,20,24,27]
private noncomputable def box569 : List (Fin 29) := [5,6,9,16,21,22,24]
private noncomputable def box570 : List (Fin 29) := [1,7,12,18,21,23,26]
private noncomputable def box571 : List (Fin 29) := [4,7,11,14,18,21,24]
private noncomputable def box572 : List (Fin 29) := [4,7,9,15,18,21,25]
private noncomputable def leaf95 : SignCertificate.Tree 29 := .leaf [(4901,box556),(986,box557),(16443,box555),(667,box558),(261,box559),(203,box560),(11687,box89),(1160,box561),(319,box562),(7859,box563),(2146,box10),(348,box564),(2407,box565),(232,box566),(3393,box567),(3828,box568),(2030,box569),(4756,box9),(2175,box570),(116,box571),(2204,box572)] [] 16443
private theorem checked95 : leaf95.checkCount tally 6 376740 mask92 pos92 neg94 := by decide +kernel
private theorem ok95 : SignCertificate.Excludes 28 6 pos92 neg94 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf95 thresholdOK eq92 checked95
private noncomputable def box573 : List (Fin 29) := [3,6,8,11,14,22,25]
private noncomputable def pos96 := box573 :: pos94
private noncomputable def neg96 := box573 :: neg67
private noncomputable def mask96 := fullMask 1 box573 ||| mask94
private theorem eq96 : fullUnion 1 pos96 = mask96 := congrArg (fun a => fullMask 1 box573 ||| a) eq94
private noncomputable def box574 : List (Fin 29) := [1,9,14,16,19,21,27]
private noncomputable def box575 : List (Fin 29) := [5,7,9,12,18,20,27]
private noncomputable def box576 : List (Fin 29) := [1,7,11,15,20,24,27]
private noncomputable def box577 : List (Fin 29) := [1,7,11,17,20,23,27]
private noncomputable def box578 : List (Fin 29) := [2,7,12,17,18,20,27]
private noncomputable def box579 : List (Fin 29) := [1,10,13,16,18,22,27]
private noncomputable def box580 : List (Fin 29) := [2,5,11,16,18,23,27]
private noncomputable def box581 : List (Fin 29) := [1,7,13,15,20,23,27]
private noncomputable def leaf97 : SignCertificate.Tree 29 := .leaf [(377,box373),(87,box9),(725,box573),(29,box574),(377,box10),(58,box575),(29,box576),(116,box577),(58,box578),(29,box579),(29,box580),(58,box581)] [(58,box396),(232,box90)] 406
private theorem checked97 : leaf97.checkCount tally 6 376740 mask94 pos94 neg96 := by decide +kernel
private theorem ok97 : SignCertificate.Excludes 28 6 pos94 neg96 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf97 thresholdOK eq94 checked97
private noncomputable def box582 : List (Fin 29) := [1,5,7,13,19,22,27]
private noncomputable def pos98 := box582 :: pos96
private noncomputable def neg98 := box582 :: neg67
private noncomputable def mask98 := fullMask 1 box582 ||| mask96
private theorem eq98 : fullUnion 1 pos98 = mask98 := congrArg (fun a => fullMask 1 box582 ||| a) eq96
private noncomputable def box583 : List (Fin 29) := [4,8,11,16,17,21,23]
private noncomputable def box584 : List (Fin 29) := [4,6,11,13,17,23,25]
private noncomputable def box585 : List (Fin 29) := [4,8,9,15,17,21,25]
private noncomputable def box586 : List (Fin 29) := [3,6,10,15,18,21,26]
private noncomputable def box587 : List (Fin 29) := [2,8,11,15,18,23,25]
private noncomputable def box588 : List (Fin 29) := [3,6,9,15,17,23,26]
private noncomputable def box589 : List (Fin 29) := [3,9,11,12,16,23,26]
private noncomputable def box590 : List (Fin 29) := [3,8,10,14,17,23,25]
private noncomputable def box591 : List (Fin 29) := [3,9,12,14,16,21,25]
private noncomputable def box592 : List (Fin 29) := [4,8,9,12,18,23,25]
private noncomputable def box593 : List (Fin 29) := [2,6,10,16,21,23,25]
private noncomputable def box594 : List (Fin 29) := [4,6,10,14,17,21,26]
private noncomputable def box595 : List (Fin 29) := [5,8,11,12,16,21,25]
private noncomputable def box596 : List (Fin 29) := [2,6,9,17,18,24,26]
private noncomputable def box597 : List (Fin 29) := [3,6,9,16,18,24,25]
private noncomputable def box598 : List (Fin 29) := [4,8,11,15,16,21,24]
private noncomputable def leaf99 : SignCertificate.Tree 29 := .leaf [(406,box373),(290,box9),(116,box89),(812,box582),(116,box583),(58,box584),(29,box585),(58,box586),(116,box587),(87,box588),(174,box589),(145,box590),(174,box591),(58,box592),(58,box593),(145,box594),(116,box595),(232,box596),(58,box597),(116,box598)] [] 812
private theorem checked99 : leaf99.checkCount tally 6 376740 mask96 pos96 neg98 := by decide +kernel
private theorem ok99 : SignCertificate.Excludes 28 6 pos96 neg98 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf99 thresholdOK eq96 checked99
private noncomputable def box599 : List (Fin 29) := [2,5,9,14,18,22,23]
private noncomputable def pos100 := box599 :: pos98
private noncomputable def neg100 := box599 :: neg67
private noncomputable def mask100 := fullMask 1 box599 ||| mask98
private theorem eq100 : fullUnion 1 pos100 = mask100 := congrArg (fun a => fullMask 1 box599 ||| a) eq98
private noncomputable def box600 : List (Fin 29) := [1,5,13,16,19,24,27]
private noncomputable def box601 : List (Fin 29) := [4,7,11,13,16,21,25]
private noncomputable def box602 : List (Fin 29) := [1,8,10,15,20,25,26]
private noncomputable def box603 : List (Fin 29) := [1,9,11,16,17,24,27]
private noncomputable def box604 : List (Fin 29) := [4,8,12,13,16,21,24]
private noncomputable def box605 : List (Fin 29) := [4,8,10,15,17,20,24]
private noncomputable def box606 : List (Fin 29) := [3,6,10,13,16,23,27]
private noncomputable def box607 : List (Fin 29) := [5,6,10,15,17,20,25]
private noncomputable def box608 : List (Fin 29) := [6,8,10,13,15,21,25]
private noncomputable def box609 : List (Fin 29) := [1,6,12,13,21,25,27]
private noncomputable def box610 : List (Fin 29) := [2,8,12,14,16,21,27]
private noncomputable def box611 : List (Fin 29) := [1,11,15,16,17,21,27]
private noncomputable def box612 : List (Fin 29) := [1,4,13,16,21,24,27]
private noncomputable def box613 : List (Fin 29) := [1,8,14,17,20,22,25]
private noncomputable def box614 : List (Fin 29) := [1,4,11,16,21,25,27]
private noncomputable def leaf101 : SignCertificate.Tree 29 := .leaf [(58,box600),(551,box599),(58,box601),(551,box89),(58,box9),(58,box602),(87,box603),(116,box604),(290,box605),(58,box606),(145,box607),(29,box608),(232,box609),(58,box610),(29,box611),(58,box612),(58,box613),(29,box614)] [] 609
private theorem checked101 : leaf101.checkCount tally 6 376740 mask98 pos98 neg100 := by decide +kernel
private theorem ok101 : SignCertificate.Excludes 28 6 pos98 neg100 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf101 thresholdOK eq98 checked101
private noncomputable def box615 : List (Fin 29) := [1,8,12,13,16,22,25]
private noncomputable def pos102 := box615 :: pos100
private noncomputable def neg102 := box615 :: neg67
private noncomputable def mask102 := fullMask 1 box615 ||| mask100
private theorem eq102 : fullUnion 1 pos102 = mask102 := congrArg (fun a => fullMask 1 box615 ||| a) eq100
private noncomputable def box616 : List (Fin 29) := [1,5,9,18,21,24,27]
private noncomputable def box617 : List (Fin 29) := [5,7,11,13,18,21,23]
private noncomputable def box618 : List (Fin 29) := [5,7,10,14,18,21,23]
private noncomputable def box619 : List (Fin 29) := [4,6,11,15,16,21,25]
private noncomputable def box620 : List (Fin 29) := [4,6,11,16,17,21,24]
private noncomputable def box621 : List (Fin 29) := [2,6,10,15,19,21,27]
private noncomputable def box622 : List (Fin 29) := [2,6,9,15,20,23,26]
private noncomputable def box623 : List (Fin 29) := [2,5,9,15,20,24,26]
private noncomputable def box624 : List (Fin 29) := [2,5,9,17,20,23,26]
private noncomputable def box625 : List (Fin 29) := [4,6,9,15,20,22,24]
private noncomputable def box626 : List (Fin 29) := [3,6,9,18,20,21,25]
private noncomputable def box627 : List (Fin 29) := [4,6,9,13,17,20,27]
private noncomputable def box628 : List (Fin 29) := [3,5,11,15,18,20,27]
private noncomputable def box629 : List (Fin 29) := [5,6,11,13,18,20,25]
private noncomputable def box630 : List (Fin 29) := [2,4,11,15,18,24,27]
private noncomputable def box631 : List (Fin 29) := [4,6,8,13,18,21,27]
private noncomputable def box632 : List (Fin 29) := [2,4,10,15,20,23,27]
private noncomputable def box633 : List (Fin 29) := [3,5,9,13,18,23,27]
private noncomputable def box634 : List (Fin 29) := [3,6,10,11,18,23,27]
private noncomputable def box635 : List (Fin 29) := [3,5,7,15,20,23,27]
private noncomputable def box636 : List (Fin 29) := [3,6,10,14,18,21,26]
private noncomputable def leaf103 : SignCertificate.Tree 29 := .leaf [(551,box616),(3161,box373),(7975,box615),(29,box617),(2958,box618),(4814,box89),(551,box9),(203,box619),(2494,box620),(638,box621),(522,box622),(899,box623),(1508,box624),(551,box625),(319,box626),(2378,box627),(29,box628),(29,box629),(870,box630),(551,box631),(928,box632),(1798,box633),(58,box634),(725,box635),(783,box636)] [] 8526
private theorem checked103 : leaf103.checkCount tally 6 376740 mask100 pos100 neg102 := by decide +kernel
private theorem ok103 : SignCertificate.Excludes 28 6 pos100 neg102 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf103 thresholdOK eq100 checked103
private noncomputable def box637 : List (Fin 29) := [2,8,12,15,18,20,23]
private noncomputable def pos104 := box637 :: pos102
private noncomputable def neg104 := box637 :: neg67
private noncomputable def mask104 : Nat := unionDigits% 29 1 1 mask88 [1,6,13,14,17,20,23] [2,4,6,10,16,20,27] [2,8,10,13,15,17,23] [3,6,8,11,14,22,25] [1,5,7,13,19,22,27] [2,5,9,14,18,22,23] [1,8,12,13,16,22,25] [2,8,12,15,18,20,23]
private theorem cached104 : fullMask 1 box637 ||| mask102 = mask104 := by decide +kernel
private theorem eq104 : fullUnion 1 pos104 = mask104 := (congrArg (fun a => fullMask 1 box637 ||| a) eq102).trans cached104
private noncomputable def box638 : List (Fin 29) := [1,4,14,17,20,22,27]
private noncomputable def box639 : List (Fin 29) := [5,6,9,14,16,18,27]
private noncomputable def box640 : List (Fin 29) := [4,8,10,14,17,18,25]
private noncomputable def box641 : List (Fin 29) := [1,5,9,14,21,25,27]
private noncomputable def box642 : List (Fin 29) := [2,6,12,14,16,22,27]
private noncomputable def box643 : List (Fin 29) := [4,6,9,12,17,21,26]
private noncomputable def box644 : List (Fin 29) := [4,6,12,13,17,21,24]
private noncomputable def box645 : List (Fin 29) := [5,6,11,14,16,20,24]
private noncomputable def box646 : List (Fin 29) := [5,6,10,14,16,22,24]
private noncomputable def box647 : List (Fin 29) := [5,8,11,13,16,21,22]
private noncomputable def box648 : List (Fin 29) := [3,7,9,16,17,21,25]
private noncomputable def box649 : List (Fin 29) := [1,4,9,16,22,24,27]
private noncomputable def box650 : List (Fin 29) := [4,7,10,13,16,22,24]
private noncomputable def box651 : List (Fin 29) := [1,5,10,16,18,25,27]
private noncomputable def box652 : List (Fin 29) := [3,6,10,13,18,23,25]
private noncomputable def box653 : List (Fin 29) := [3,6,9,13,17,23,26]
private noncomputable def box654 : List (Fin 29) := [5,8,10,13,16,20,23]
private noncomputable def box655 : List (Fin 29) := [1,5,14,17,22,23,25]
private noncomputable def box656 : List (Fin 29) := [1,8,13,16,20,22,25]
private noncomputable def box657 : List (Fin 29) := [6,8,10,13,17,20,22]
private noncomputable def box658 : List (Fin 29) := [4,6,11,14,17,19,25]
private noncomputable def leaf105 : SignCertificate.Tree 29 := .leaf [(464,box638),(1218,box373),(203,box639),(232,box640),(1856,box641),(232,box642),(725,box643),(3045,box89),(696,box644),(29,box645),(406,box646),(725,box647),(261,box648),(2813,box637),(725,box649),(957,box650),(551,box651),(464,box652),(493,box653),(116,box654),(377,box655),(58,box656),(319,box657),(232,box297),(464,box658)] [] 4263
private theorem checked105 : leaf105.checkCount tally 6 376740 mask102 pos102 neg104 := by decide +kernel
private theorem ok105 : SignCertificate.Excludes 28 6 pos102 neg104 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf105 thresholdOK eq102 checked105
private noncomputable def box659 : List (Fin 29) := [1,7,9,14,19,24,26]
private noncomputable def box660 : List (Fin 29) := [1,7,9,12,20,25,26]
private noncomputable def box661 : List (Fin 29) := [1,7,8,16,21,22,27]
private noncomputable def box662 : List (Fin 29) := [2,6,9,17,20,21,25]
private noncomputable def box663 : List (Fin 29) := [2,6,10,11,15,20,28]
private noncomputable def box664 : List (Fin 29) := [0,11,13,16,17,23,27]
private noncomputable def box665 : List (Fin 29) := [0,6,11,17,18,26,27]
private noncomputable def box666 : List (Fin 29) := [6,7,8,13,14,22,25]
private noncomputable def box667 : List (Fin 29) := [3,5,8,13,19,23,25]
private noncomputable def box668 : List (Fin 29) := [5,8,10,12,14,20,23]
private noncomputable def box669 : List (Fin 29) := [5,7,8,13,16,22,23]
private noncomputable def box670 : List (Fin 29) := [3,7,8,12,21,23,24]
private noncomputable def box671 : List (Fin 29) := [2,3,13,17,21,22,25]
private noncomputable def box672 : List (Fin 29) := [3,4,10,14,17,22,26]
private noncomputable def box673 : List (Fin 29) := [2,3,11,15,18,23,27]
private noncomputable def box674 : List (Fin 29) := [2,3,6,16,19,25,27]
private noncomputable def box675 : List (Fin 29) := [2,3,9,16,19,24,26]
private noncomputable def box676 : List (Fin 29) := [2,5,10,11,16,24,27]
private noncomputable def box677 : List (Fin 29) := [6,9,10,11,15,20,22]
private noncomputable def box678 : List (Fin 29) := [1,6,11,16,20,23,25]
private noncomputable def box679 : List (Fin 29) := [1,6,10,17,18,22,27]
private noncomputable def box680 : List (Fin 29) := [6,9,11,12,15,17,22]
private noncomputable def box681 : List (Fin 29) := [6,9,11,13,15,17,21]
private noncomputable def box682 : List (Fin 29) := [1,6,9,11,17,23,28]
private noncomputable def leaf106 : SignCertificate.Tree 29 := .leaf [(108779,box659),(12934,box660),(42862,box661),(56405,box662),(17342,box663),(42949,box664),(290,box665),(56956,box666),(106836,box667),(14877,box668),(6583,box669),(14877,box670),(28217,box671),(54984,box672),(199752,box9),(10701,box673),(10991,box674),(16385,box675),(102950,box676),(20590,box677),(20271,box678),(32248,box679),(551,box680),(1450,box681),(25897,box682)] [] 242991
private theorem checked106 : leaf106.checkCount tally 6 376740 mask104 pos104 neg67 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 28 6 pos104 neg67 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf106 thresholdOK eq104 checked106
private theorem ok104 : SignCertificate.Excludes 28 6 pos102 neg67 := SignCertificate.splitExcludes box637 (by decide) ok106 ok105
private theorem ok102 : SignCertificate.Excludes 28 6 pos100 neg67 := SignCertificate.splitExcludes box615 (by decide) ok104 ok103
private theorem ok100 : SignCertificate.Excludes 28 6 pos98 neg67 := SignCertificate.splitExcludes box599 (by decide) ok102 ok101
private theorem ok98 : SignCertificate.Excludes 28 6 pos96 neg67 := SignCertificate.splitExcludes box582 (by decide) ok100 ok99
private theorem ok96 : SignCertificate.Excludes 28 6 pos94 neg67 := SignCertificate.splitExcludes box573 (by decide) ok98 ok97
private theorem ok94 : SignCertificate.Excludes 28 6 pos92 neg67 := SignCertificate.splitExcludes box555 (by decide) ok96 ok95
private theorem ok92 : SignCertificate.Excludes 28 6 pos90 neg67 := SignCertificate.splitExcludes box541 (by decide) ok94 ok93
private theorem ok90 : SignCertificate.Excludes 28 6 pos88 neg67 := SignCertificate.splitExcludes box529 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 28 6 pos86 neg67 := SignCertificate.splitExcludes box512 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 28 6 pos72 neg67 := SignCertificate.splitExcludes box504 (by decide) ok88 ok87
private theorem ok72 : SignCertificate.Excludes 28 6 pos70 neg67 := SignCertificate.splitExcludes box396 (by decide) ok86 ok73
private theorem ok70 : SignCertificate.Excludes 28 6 pos68 neg67 := SignCertificate.splitExcludes box381 (by decide) ok72 ok71
private theorem ok68 : SignCertificate.Excludes 28 6 pos65 neg67 := SignCertificate.splitExcludes box374 (by decide) ok70 ok69
private noncomputable def box683 : List (Fin 29) := [2,8,10,13,15,17,21]
private noncomputable def pos107 := box683 :: pos67
private noncomputable def neg107 := box683 :: neg24
private noncomputable def mask107 := fullMask 1 box683 ||| mask67
private theorem eq107 : fullUnion 1 pos107 = mask107 := congrArg (fun a => fullMask 1 box683 ||| a) eq67
private noncomputable def box684 : List (Fin 29) := [1,6,14,18,19,24,27]
private noncomputable def box685 : List (Fin 29) := [3,5,13,16,20,23,25]
private noncomputable def box686 : List (Fin 29) := [1,5,12,18,22,24,27]
private noncomputable def box687 : List (Fin 29) := [3,6,9,16,22,24,25]
private noncomputable def box688 : List (Fin 29) := [1,6,13,16,21,24,27]
private noncomputable def box689 : List (Fin 29) := [5,6,9,15,19,23,25]
private noncomputable def box690 : List (Fin 29) := [1,4,12,20,23,25,27]
private noncomputable def leaf108 : SignCertificate.Tree 29 := .leaf [(29,box684),(203,box89),(29,box685),(261,box683),(116,box686),(87,box687),(29,box688),(58,box9),(58,box689),(29,box690)] [(58,box373)] 203
private theorem checked108 : leaf108.checkCount tally 6 376740 mask67 pos67 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 28 6 pos67 neg107 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf108 thresholdOK eq67 checked108
private noncomputable def box691 : List (Fin 29) := [1,2,10,13,17,23,27]
private noncomputable def pos109 := box691 :: pos107
private noncomputable def neg109 := box691 :: neg24
private noncomputable def mask109 := fullMask 1 box691 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box691 ||| a) eq107
private noncomputable def box692 : List (Fin 29) := [5,9,10,12,20,21,25]
private noncomputable def box693 : List (Fin 29) := [5,7,9,16,18,21,25]
private noncomputable def box694 : List (Fin 29) := [5,7,9,15,19,21,25]
private noncomputable def box695 : List (Fin 29) := [5,8,9,15,18,21,25]
private noncomputable def box696 : List (Fin 29) := [5,6,11,16,19,22,24]
private noncomputable def box697 : List (Fin 29) := [4,6,12,15,20,22,24]
private noncomputable def box698 : List (Fin 29) := [5,6,12,14,21,22,24]
private noncomputable def box699 : List (Fin 29) := [5,6,13,15,20,21,24]
private noncomputable def box700 : List (Fin 29) := [5,7,9,14,16,22,26]
private noncomputable def box701 : List (Fin 29) := [3,8,12,14,16,22,26]
private noncomputable def box702 : List (Fin 29) := [5,8,10,14,16,22,25]
private noncomputable def box703 : List (Fin 29) := [6,8,11,13,16,21,25]
private noncomputable def box704 : List (Fin 29) := [3,8,9,16,21,22,25]
private noncomputable def box705 : List (Fin 29) := [3,6,8,16,19,24,26]
private noncomputable def box706 : List (Fin 29) := [3,6,9,13,20,24,26]
private noncomputable def box707 : List (Fin 29) := [4,8,11,14,18,22,24]
private noncomputable def box708 : List (Fin 29) := [6,9,12,15,16,20,24]
private noncomputable def box709 : List (Fin 29) := [3,5,9,16,19,24,26]
private noncomputable def leaf110 : SignCertificate.Tree 29 := .leaf [(957,box89),(1624,box691),(29,box692),(261,box693),(203,box694),(522,box695),(58,box696),(783,box697),(58,box698),(58,box699),(667,box9),(203,box700),(29,box701),(116,box702),(290,box703),(203,box704),(290,box705),(29,box706),(174,box707),(58,box708),(116,box709)] [] 1624
private theorem checked110 : leaf110.checkCount tally 6 376740 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 28 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box710 : List (Fin 29) := [2,6,8,9,12,19,27]
private noncomputable def pos111 := box710 :: pos109
private noncomputable def neg111 := box710 :: neg24
private noncomputable def mask111 := fullMask 1 box710 ||| mask109
private theorem eq111 : fullUnion 1 pos111 = mask111 := congrArg (fun a => fullMask 1 box710 ||| a) eq109
private noncomputable def box711 : List (Fin 29) := [1,10,15,16,22,24,25]
private noncomputable def box712 : List (Fin 29) := [4,8,11,15,17,22,24]
private noncomputable def box713 : List (Fin 29) := [4,7,13,14,17,23,24]
private noncomputable def box714 : List (Fin 29) := [4,7,11,16,17,23,24]
private noncomputable def box715 : List (Fin 29) := [3,7,11,15,18,22,25]
private noncomputable def box716 : List (Fin 29) := [3,9,11,16,18,22,24]
private noncomputable def box717 : List (Fin 29) := [3,9,11,15,17,21,25]
private noncomputable def box718 : List (Fin 29) := [5,7,11,15,16,21,25]
private noncomputable def box719 : List (Fin 29) := [4,5,14,16,20,21,25]
private noncomputable def box720 : List (Fin 29) := [4,5,10,16,20,23,25]
private noncomputable def box721 : List (Fin 29) := [3,5,10,16,22,24,25]
private noncomputable def leaf112 : SignCertificate.Tree 29 := .leaf [(4060,box710),(1015,box89),(2262,box9),(1421,box711),(58,box712),(261,box713),(667,box714),(2639,box10),(1160,box715),(551,box716),(58,box717),(145,box718),(58,box719),(348,box720),(464,box721)] [(29,box18)] 3654
private theorem checked112 : leaf112.checkCount tally 6 376740 mask109 pos109 neg111 := by decide +kernel
private theorem ok112 : SignCertificate.Excludes 28 6 pos109 neg111 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf112 thresholdOK eq109 checked112
private noncomputable def box722 : List (Fin 29) := [3,6,8,10,16,18,24]
private noncomputable def pos113 := box722 :: pos111
private noncomputable def neg113 := box722 :: neg24
private noncomputable def mask113 : Nat := unionDigits% 29 1 1 mask22 [0,6,11,15,22,23,25] [2,6,10,12,15,18,24] [1,2,12,15,18,22,24] [0,2,10,15,19,24,28] [2,8,10,13,15,17,21] [1,2,10,13,17,23,27] [2,6,8,9,12,19,27] [3,6,8,10,16,18,24]
private theorem cached113 : fullMask 1 box722 ||| mask111 = mask113 := by decide +kernel
private theorem eq113 : fullUnion 1 pos113 = mask113 := (congrArg (fun a => fullMask 1 box722 ||| a) eq111).trans cached113
private noncomputable def box723 : List (Fin 29) := [1,5,13,15,22,25,27]
private noncomputable def box724 : List (Fin 29) := [2,8,11,14,19,21,27]
private noncomputable def box725 : List (Fin 29) := [2,7,12,14,17,23,27]
private noncomputable def box726 : List (Fin 29) := [2,9,12,15,19,22,25]
private noncomputable def box727 : List (Fin 29) := [1,9,11,15,22,23,27]
private noncomputable def leaf114 : SignCertificate.Tree 29 := .leaf [(116,box89),(232,box722),(58,box723),(29,box724),(58,box725),(116,box10),(87,box9),(116,box726),(29,box727)] [] 203
private theorem checked114 : leaf114.checkCount tally 6 376740 mask111 pos111 neg113 := by decide +kernel
private theorem ok114 : SignCertificate.Excludes 28 6 pos111 neg113 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf114 thresholdOK eq111 checked114
private noncomputable def box728 : List (Fin 29) := [2,5,7,10,16,24,25]
private noncomputable def pos115 := box728 :: pos113
private noncomputable def neg115 := box728 :: neg24
private noncomputable def mask115 := fullMask 1 box728 ||| mask113
private theorem eq115 : fullUnion 1 pos115 = mask115 := congrArg (fun a => fullMask 1 box728 ||| a) eq113
private noncomputable def box729 : List (Fin 29) := [1,9,13,17,18,22,27]
private noncomputable def box730 : List (Fin 29) := [3,9,14,15,19,22,23]
private noncomputable def box731 : List (Fin 29) := [1,9,12,15,21,22,27]
private noncomputable def box732 : List (Fin 29) := [1,8,10,18,21,23,27]
private noncomputable def box733 : List (Fin 29) := [6,9,11,13,19,21,23]
private noncomputable def box734 : List (Fin 29) := [1,10,13,15,19,22,27]
private noncomputable def box735 : List (Fin 29) := [3,6,11,14,17,21,27]
private noncomputable def leaf116 : SignCertificate.Tree 29 := .leaf [(87,box89),(290,box728),(29,box729),(203,box9),(87,box730),(58,box731),(29,box732),(58,box10),(29,box733),(29,box734),(29,box735)] [(87,box373)] 203
private theorem checked116 : leaf116.checkCount tally 6 376740 mask113 pos113 neg115 := by decide +kernel
private theorem ok116 : SignCertificate.Excludes 28 6 pos113 neg115 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf116 thresholdOK eq113 checked116
private noncomputable def box736 : List (Fin 29) := [1,8,11,13,16,21,24]
private noncomputable def pos117 := box736 :: pos115
private noncomputable def neg117 := box736 :: neg24
private noncomputable def mask117 := fullMask 1 box736 ||| mask115
private theorem eq117 : fullUnion 1 pos117 = mask117 := congrArg (fun a => fullMask 1 box736 ||| a) eq115
private noncomputable def box737 : List (Fin 29) := [3,5,9,15,18,23,27]
private noncomputable def box738 : List (Fin 29) := [4,7,10,15,18,20,25]
private noncomputable def box739 : List (Fin 29) := [4,5,10,16,19,23,25]
private noncomputable def box740 : List (Fin 29) := [4,6,9,15,19,22,25]
private noncomputable def box741 : List (Fin 29) := [4,6,10,14,18,22,25]
private noncomputable def box742 : List (Fin 29) := [2,5,10,15,20,23,27]
private noncomputable def box743 : List (Fin 29) := [2,6,14,15,17,22,27]
private noncomputable def box744 : List (Fin 29) := [2,5,9,17,20,23,27]
private noncomputable def box745 : List (Fin 29) := [3,9,10,15,17,22,25]
private noncomputable def box746 : List (Fin 29) := [5,6,9,14,18,23,25]
private noncomputable def box747 : List (Fin 29) := [4,6,9,13,18,23,26]
private noncomputable def box748 : List (Fin 29) := [5,6,9,15,17,21,26]
private noncomputable def leaf118 : SignCertificate.Tree 29 := .leaf [(348,box89),(58,box9),(435,box736),(29,box737),(58,box738),(29,box739),(29,box740),(203,box741),(87,box742),(87,box743),(203,box744),(29,box745),(29,box746),(29,box747),(29,box748)] [] 406
private theorem checked118 : leaf118.checkCount tally 6 376740 mask115 pos115 neg117 := by decide +kernel
private theorem ok118 : SignCertificate.Excludes 28 6 pos115 neg117 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf118 thresholdOK eq115 checked118
private noncomputable def box749 : List (Fin 29) := [1,2,8,15,20,24,27]
private noncomputable def pos119 := box749 :: pos117
private noncomputable def neg119 := box749 :: neg24
private noncomputable def mask119 := fullMask 1 box749 ||| mask117
private theorem eq119 : fullUnion 1 pos119 = mask119 := congrArg (fun a => fullMask 1 box749 ||| a) eq117
private noncomputable def box750 : List (Fin 29) := [4,9,12,14,17,22,23]
private noncomputable def box751 : List (Fin 29) := [5,6,11,13,18,21,25]
private noncomputable def box752 : List (Fin 29) := [5,6,10,13,16,22,26]
private noncomputable def box753 : List (Fin 29) := [5,10,12,13,16,19,25]
private noncomputable def box754 : List (Fin 29) := [3,9,12,16,19,21,23]
private noncomputable def box755 : List (Fin 29) := [5,7,9,13,17,22,25]
private noncomputable def box756 : List (Fin 29) := [3,6,10,16,18,23,25]
private noncomputable def box757 : List (Fin 29) := [4,9,11,16,18,20,23]
private noncomputable def box758 : List (Fin 29) := [6,9,12,14,18,19,23]
private noncomputable def box759 : List (Fin 29) := [6,10,12,14,17,19,23]
private noncomputable def box760 : List (Fin 29) := [4,7,10,12,19,22,25]
private noncomputable def box761 : List (Fin 29) := [4,6,10,13,17,22,26]
private noncomputable def box762 : List (Fin 29) := [5,9,11,14,17,21,23]
private noncomputable def box763 : List (Fin 29) := [5,9,11,13,17,19,25]
private noncomputable def box764 : List (Fin 29) := [4,7,11,14,16,22,25]
private noncomputable def box765 : List (Fin 29) := [4,7,12,14,16,21,25]
private noncomputable def leaf120 : SignCertificate.Tree 29 := .leaf [(319,box89),(58,box750),(609,box749),(29,box751),(174,box752),(290,box9),(29,box753),(87,box754),(203,box755),(203,box756),(58,box757),(29,box758),(58,box759),(29,box760),(116,box761),(116,box762),(58,box763),(29,box764),(29,box765)] [] 609
private theorem checked120 : leaf120.checkCount tally 6 376740 mask117 pos117 neg119 := by decide +kernel
private theorem ok120 : SignCertificate.Excludes 28 6 pos117 neg119 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf120 thresholdOK eq117 checked120
private noncomputable def box766 : List (Fin 29) := [4,6,9,12,16,17,22]
private noncomputable def pos121 := box766 :: pos119
private noncomputable def neg121 := box766 :: neg24
private noncomputable def mask121 := fullMask 1 box766 ||| mask119
private theorem eq121 : fullUnion 1 pos121 = mask121 := congrArg (fun a => fullMask 1 box766 ||| a) eq119
private noncomputable def box767 : List (Fin 29) := [2,5,10,17,20,23,26]
private noncomputable def box768 : List (Fin 29) := [2,5,10,15,20,24,26]
private noncomputable def box769 : List (Fin 29) := [2,5,10,14,20,23,27]
private noncomputable def box770 : List (Fin 29) := [1,9,12,14,18,24,27]
private noncomputable def box771 : List (Fin 29) := [1,5,11,18,20,24,27]
private noncomputable def box772 : List (Fin 29) := [1,8,14,16,21,24,25]
private noncomputable def box773 : List (Fin 29) := [1,8,14,18,20,23,25]
private noncomputable def box774 : List (Fin 29) := [1,3,13,19,23,25,27]
private noncomputable def box775 : List (Fin 29) := [2,9,13,15,18,21,25]
private noncomputable def box776 : List (Fin 29) := [2,8,13,15,20,23,24]
private noncomputable def box777 : List (Fin 29) := [5,8,10,13,15,22,25]
private noncomputable def box778 : List (Fin 29) := [3,8,12,13,15,21,27]
private noncomputable def box779 : List (Fin 29) := [1,5,13,14,21,25,27]
private noncomputable def box780 : List (Fin 29) := [1,7,10,15,21,24,27]
private noncomputable def box781 : List (Fin 29) := [1,10,13,15,19,21,27]
private noncomputable def leaf122 : SignCertificate.Tree 29 := .leaf [(290,box767),(203,box768),(2175,box769),(4611,box89),(232,box770),(261,box9),(5133,box766),(261,box771),(2262,box772),(261,box773),(145,box774),(783,box775),(1421,box776),(319,box777),(116,box778),(1102,box779),(493,box780),(116,box781)] [] 4872
private theorem checked122 : leaf122.checkCount tally 6 376740 mask119 pos119 neg121 := by decide +kernel
private theorem ok122 : SignCertificate.Excludes 28 6 pos119 neg121 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf122 thresholdOK eq119 checked122
private noncomputable def box782 : List (Fin 29) := [2,4,9,14,17,22,25]
private noncomputable def pos123 := box782 :: pos121
private noncomputable def neg123 := box782 :: neg24
private noncomputable def mask123 := fullMask 1 box782 ||| mask121
private theorem eq123 : fullUnion 1 pos123 = mask123 := congrArg (fun a => fullMask 1 box782 ||| a) eq121
private noncomputable def box783 : List (Fin 29) := [1,6,12,15,19,24,27]
private noncomputable def box784 : List (Fin 29) := [4,8,11,13,18,21,24]
private noncomputable def box785 : List (Fin 29) := [5,7,10,13,18,21,24]
private noncomputable def box786 : List (Fin 29) := [5,8,10,15,16,21,24]
private noncomputable def box787 : List (Fin 29) := [5,6,10,13,16,20,27]
private noncomputable def box788 : List (Fin 29) := [6,8,10,12,13,23,27]
private noncomputable def box789 : List (Fin 29) := [1,8,12,15,18,23,27]
private noncomputable def box790 : List (Fin 29) := [1,8,10,15,21,23,27]
private noncomputable def box791 : List (Fin 29) := [1,10,13,15,18,21,27]
private noncomputable def box792 : List (Fin 29) := [3,6,11,15,20,22,24]
private noncomputable def box793 : List (Fin 29) := [3,6,13,16,18,21,24]
private noncomputable def box794 : List (Fin 29) := [5,6,8,13,19,21,26]
private noncomputable def box795 : List (Fin 29) := [1,6,13,16,21,23,26]
private noncomputable def box796 : List (Fin 29) := [3,6,12,15,18,23,24]
private noncomputable def box797 : List (Fin 29) := [5,8,10,12,18,22,24]
private noncomputable def box798 : List (Fin 29) := [5,8,10,13,19,20,24]
private noncomputable def box799 : List (Fin 29) := [1,6,12,16,19,23,27]
private noncomputable def leaf124 : SignCertificate.Tree 29 := .leaf [(1537,box89),(1827,box782),(29,box783),(290,box9),(261,box784),(290,box785),(551,box786),(145,box787),(87,box788),(406,box789),(58,box790),(290,box791),(29,box792),(87,box793),(58,box794),(232,box795),(174,box796),(29,box797),(377,box798),(812,box799)] [] 1827
private theorem checked124 : leaf124.checkCount tally 6 376740 mask121 pos121 neg123 := by decide +kernel
private theorem ok124 : SignCertificate.Excludes 28 6 pos121 neg123 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf124 thresholdOK eq121 checked124
private noncomputable def box800 : List (Fin 29) := [1,5,8,12,16,25,27]
private noncomputable def pos125 := box800 :: pos123
private noncomputable def neg125 := box800 :: neg24
private noncomputable def mask125 := fullMask 1 box800 ||| mask123
private theorem eq125 : fullUnion 1 pos125 = mask125 := congrArg (fun a => fullMask 1 box800 ||| a) eq123
private noncomputable def box801 : List (Fin 29) := [2,6,10,15,18,23,26]
private noncomputable def box802 : List (Fin 29) := [5,7,9,14,17,22,24]
private noncomputable def box803 : List (Fin 29) := [2,6,13,16,21,22,24]
private noncomputable def box804 : List (Fin 29) := [2,6,14,17,19,22,24]
private noncomputable def box805 : List (Fin 29) := [4,7,10,15,18,22,23]
private noncomputable def box806 : List (Fin 29) := [3,9,11,15,18,21,23]
private noncomputable def box807 : List (Fin 29) := [4,9,10,15,16,21,24]
private noncomputable def box808 : List (Fin 29) := [3,7,10,15,20,21,24]
private noncomputable def box809 : List (Fin 29) := [2,7,9,15,20,22,26]
private noncomputable def box810 : List (Fin 29) := [2,6,10,13,21,23,26]
private noncomputable def box811 : List (Fin 29) := [4,8,10,13,17,22,24]
private noncomputable def box812 : List (Fin 29) := [2,6,11,15,19,21,26]
private noncomputable def box813 : List (Fin 29) := [6,7,11,14,17,20,23]
private noncomputable def box814 : List (Fin 29) := [3,9,10,16,20,21,23]
private noncomputable def box815 : List (Fin 29) := [4,8,9,15,20,22,23]
private noncomputable def box816 : List (Fin 29) := [2,9,10,16,20,23,24]
private noncomputable def leaf126 : SignCertificate.Tree 29 := .leaf [(203,box89),(203,box9),(29,box801),(406,box800),(29,box802),(29,box803),(145,box804),(58,box805),(116,box806),(29,box807),(58,box808),(29,box809),(87,box810),(87,box811),(58,box812),(29,box813),(29,box814),(29,box815),(29,box816)] [] 406
private theorem checked126 : leaf126.checkCount tally 6 376740 mask123 pos123 neg125 := by decide +kernel
private theorem ok126 : SignCertificate.Excludes 28 6 pos123 neg125 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf126 thresholdOK eq123 checked126
private noncomputable def box817 : List (Fin 29) := [2,8,10,14,17,22,25]
private noncomputable def pos127 := box817 :: pos125
private noncomputable def neg127 := box817 :: neg24
private noncomputable def mask127 := fullMask 1 box817 ||| mask125
private theorem eq127 : fullUnion 1 pos127 = mask127 := congrArg (fun a => fullMask 1 box817 ||| a) eq125
private noncomputable def box818 : List (Fin 29) := [2,5,11,14,18,21,27]
private noncomputable def box819 : List (Fin 29) := [4,7,9,13,16,21,25]
private noncomputable def box820 : List (Fin 29) := [4,7,10,13,15,21,25]
private noncomputable def box821 : List (Fin 29) := [1,6,9,16,19,24,27]
private noncomputable def box822 : List (Fin 29) := [4,7,10,12,17,22,24]
private noncomputable def box823 : List (Fin 29) := [1,5,12,17,19,23,26]
private noncomputable def box824 : List (Fin 29) := [2,4,9,15,20,23,27]
private noncomputable def box825 : List (Fin 29) := [1,6,11,15,20,22,27]
private noncomputable def box826 : List (Fin 29) := [5,7,9,13,17,20,24]
private noncomputable def box827 : List (Fin 29) := [3,6,9,12,15,23,27]
private noncomputable def box828 : List (Fin 29) := [1,6,12,16,20,24,25]
private noncomputable def box829 : List (Fin 29) := [1,5,13,15,21,23,26]
private noncomputable def box830 : List (Fin 29) := [4,6,10,15,18,21,23]
private noncomputable def box831 : List (Fin 29) := [2,6,11,16,20,22,24]
private noncomputable def box832 : List (Fin 29) := [1,9,13,16,18,21,25]
private noncomputable def box833 : List (Fin 29) := [4,8,11,13,15,21,24]
private noncomputable def box834 : List (Fin 29) := [1,6,11,16,18,23,27]
private noncomputable def box835 : List (Fin 29) := [2,5,8,13,20,24,27]
private noncomputable def box836 : List (Fin 29) := [2,5,8,16,19,22,27]
private noncomputable def box837 : List (Fin 29) := [5,8,10,12,15,22,24]
private noncomputable def box838 : List (Fin 29) := [1,5,8,17,22,24,27]
private noncomputable def box839 : List (Fin 29) := [3,5,8,12,18,23,27]
private noncomputable def box840 : List (Fin 29) := [1,5,13,16,20,21,27]
private noncomputable def box841 : List (Fin 29) := [1,4,12,17,20,24,26]
private noncomputable def box842 : List (Fin 29) := [3,5,9,12,16,24,27]
private noncomputable def leaf128 : SignCertificate.Tree 29 := .leaf [(9541,box89),(232,box818),(1044,box819),(1682,box820),(9309,box817),(6090,box9),(2900,box821),(290,box822),(1363,box823),(406,box824),(319,box825),(3074,box826),(3625,box827),(609,box828),(3915,box829),(3973,box830),(2726,box831),(2987,box832),(1334,box833),(1479,box834),(1131,box835),(1827,box836),(377,box837),(783,box838),(870,box839),(464,box840),(812,box841),(1595,box842)] [] 15631
private theorem checked128 : leaf128.checkCount tally 6 376740 mask125 pos125 neg127 := by decide +kernel
private theorem ok128 : SignCertificate.Excludes 28 6 pos125 neg127 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf128 thresholdOK eq125 checked128
private noncomputable def box843 : List (Fin 29) := [1,5,9,17,18,23,26]
private noncomputable def box844 : List (Fin 29) := [1,5,9,15,21,24,25]
private noncomputable def box845 : List (Fin 29) := [1,5,9,14,16,20,28]
private noncomputable def box846 : List (Fin 29) := [1,2,14,20,22,23,25]
private noncomputable def box847 : List (Fin 29) := [2,4,13,16,19,20,24]
private noncomputable def box848 : List (Fin 29) := [0,6,9,11,17,27,28]
private noncomputable def box849 : List (Fin 29) := [0,6,9,12,22,26,27]
private noncomputable def box850 : List (Fin 29) := [0,6,9,14,21,23,28]
private noncomputable def box851 : List (Fin 29) := [0,6,9,17,22,25,26]
private noncomputable def box852 : List (Fin 29) := [0,6,10,11,19,25,28]
private noncomputable def box853 : List (Fin 29) := [4,6,7,8,18,21,27]
private noncomputable def box854 : List (Fin 29) := [3,6,7,8,19,22,27]
private noncomputable def box855 : List (Fin 29) := [4,6,7,8,12,22,28]
private noncomputable def box856 : List (Fin 29) := [5,7,8,12,14,22,23]
private noncomputable def box857 : List (Fin 29) := [3,9,11,14,15,18,23]
private noncomputable def box858 : List (Fin 29) := [3,8,13,14,15,18,23]
private noncomputable def box859 : List (Fin 29) := [3,8,12,13,15,18,24]
private noncomputable def leaf129 : SignCertificate.Tree 29 := .leaf [(580,box843),(145,box844),(261,box845),(145,box846),(754,box847),(348,box848),(348,box849),(116,box850),(87,box851),(116,box852),(87,box853),(232,box854),(174,box855),(29,box856),(290,box857),(29,box858),(464,box859)] [] 1015
private theorem checked129 : leaf129.checkCount tally 6 376740 mask127 pos127 neg24 := by decide +kernel
private theorem ok129 : SignCertificate.Excludes 28 6 pos127 neg24 := SignCertificate.excludesBlocks (pairs:=780390) (steps:=5) leaf129 thresholdOK eq127 checked129
private theorem ok127 : SignCertificate.Excludes 28 6 pos125 neg24 := SignCertificate.splitExcludes box817 (by decide) ok129 ok128
private theorem ok125 : SignCertificate.Excludes 28 6 pos123 neg24 := SignCertificate.splitExcludes box800 (by decide) ok127 ok126
private theorem ok123 : SignCertificate.Excludes 28 6 pos121 neg24 := SignCertificate.splitExcludes box782 (by decide) ok125 ok124
private theorem ok121 : SignCertificate.Excludes 28 6 pos119 neg24 := SignCertificate.splitExcludes box766 (by decide) ok123 ok122
private theorem ok119 : SignCertificate.Excludes 28 6 pos117 neg24 := SignCertificate.splitExcludes box749 (by decide) ok121 ok120
private theorem ok117 : SignCertificate.Excludes 28 6 pos115 neg24 := SignCertificate.splitExcludes box736 (by decide) ok119 ok118
private theorem ok115 : SignCertificate.Excludes 28 6 pos113 neg24 := SignCertificate.splitExcludes box728 (by decide) ok117 ok116
private theorem ok113 : SignCertificate.Excludes 28 6 pos111 neg24 := SignCertificate.splitExcludes box722 (by decide) ok115 ok114
private theorem ok111 : SignCertificate.Excludes 28 6 pos109 neg24 := SignCertificate.splitExcludes box710 (by decide) ok113 ok112
private theorem ok109 : SignCertificate.Excludes 28 6 pos107 neg24 := SignCertificate.splitExcludes box691 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 28 6 pos67 neg24 := SignCertificate.splitExcludes box683 (by decide) ok109 ok108
private theorem ok67 : SignCertificate.Excludes 28 6 pos65 neg24 := SignCertificate.splitExcludes box373 (by decide) ok107 ok68
private theorem ok65 : SignCertificate.Excludes 28 6 pos63 neg24 := SignCertificate.splitExcludes box357 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 28 6 pos25 neg24 := SignCertificate.splitExcludes box352 (by decide) ok65 ok64
private theorem ok25 : SignCertificate.Excludes 28 6 pos22 neg24 := SignCertificate.splitExcludes box90 (by decide) ok63 ok26
private theorem ok24 : SignCertificate.Excludes 28 6 pos22 seedNeg := SignCertificate.splitExcludes box89 (by decide) region31 ok25
private theorem ok22 : SignCertificate.Excludes 28 6 pos20 seedNeg := SignCertificate.splitExcludes box82 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 28 6 pos18 seedNeg := SignCertificate.splitExcludes box71 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 28 6 pos16 seedNeg := SignCertificate.splitExcludes box57 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 28 6 pos14 seedNeg := SignCertificate.splitExcludes box48 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 28 6 pos4 seedNeg := SignCertificate.splitExcludes box43 (by decide) ok16 ok15
private theorem ok4 : SignCertificate.Excludes 28 6 pos2 seedNeg := SignCertificate.splitExcludes box18 (by decide) ok14 ok5
private theorem ok2 : SignCertificate.Excludes 28 6 pos0 seedNeg := SignCertificate.splitExcludes box17 (by decide) ok4 region27
private theorem ok0 : SignCertificate.Excludes 28 6 seedPos seedNeg := SignCertificate.splitExcludes box11 (by decide) ok2 ok1

theorem region32 : SignCertificate.Excludes 28 6 [[1,4,10,12,15,19,22],[3,6,8,10,13,16,22],[2,3,7,9,16,19,24],[0,3,10,14,21,24,27],[0,7,10,16,18,21,25],[0,4,8,17,20,22,26],[0,2,5,10,13,23,27],[1,4,7,10,13,16,19],[0,4,8,13,16,21,25]] [[0,4,12,14,18,20,28],[0,5,13,17,21,23,26]] := ok0

end MMSConjecture.N29K7
