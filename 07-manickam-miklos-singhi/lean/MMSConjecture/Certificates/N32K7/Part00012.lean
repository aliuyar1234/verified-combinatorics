import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N32K7.Part00001
import MMSConjecture.Certificates.N32K7.Part00011

namespace MMSConjecture.N32K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def seedPos : List (List (Fin 32)) := []
private noncomputable def seedNeg : List (List (Fin 32)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 32 1 1 zeroMask
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 31 6 ≤ 736281 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1682928 5
private noncomputable def box0 : List (Fin 32) := [0,4,8,13,17,22,29]
private noncomputable def pos0 := box0 :: seedPos
private noncomputable def neg0 := box0 :: seedNeg
private noncomputable def mask0 := fullMask 1 box0 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box0 ||| a) seedEq
private noncomputable def box1 : List (Fin 32) := [6,9,11,16,20,26,28]
private noncomputable def box2 : List (Fin 32) := [3,12,14,19,24,26,27]
private noncomputable def box3 : List (Fin 32) := [3,13,15,16,21,25,28]
private noncomputable def box4 : List (Fin 32) := [3,7,12,20,23,27,28]
private noncomputable def box5 : List (Fin 32) := [7,11,12,19,21,24,27]
private noncomputable def leaf1 : SignCertificate.Tree 32 := .leaf [(672,box0),(96,box1),(96,box2),(32,box3),(96,box4),(32,box5)] [] 224
private theorem checked1 : leaf1.checkCount tally 6 736281 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 31 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box6 : List (Fin 32) := [0,4,9,12,20,24,27]
private noncomputable def pos2 := box6 :: pos0
private noncomputable def neg2 := box6 :: seedNeg
private noncomputable def mask2 := fullMask 1 box6 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box6 ||| a) eq0
private noncomputable def box7 : List (Fin 32) := [3,6,13,16,18,27,31]
private noncomputable def box8 : List (Fin 32) := [5,9,15,17,19,21,31]
private noncomputable def box9 : List (Fin 32) := [3,7,14,16,20,23,31]
private noncomputable def box10 : List (Fin 32) := [5,8,14,15,19,23,30]
private noncomputable def box11 : List (Fin 32) := [5,8,12,15,18,23,31]
private noncomputable def box12 : List (Fin 32) := [3,8,14,16,19,23,31]
private noncomputable def box13 : List (Fin 32) := [3,7,15,18,19,23,31]
private noncomputable def box14 : List (Fin 32) := [2,7,14,16,18,30,31]
private noncomputable def box15 : List (Fin 32) := [5,12,15,17,18,22,30]
private noncomputable def box16 : List (Fin 32) := [4,7,15,16,18,25,30]
private noncomputable def box17 : List (Fin 32) := [3,8,14,15,19,25,30]
private noncomputable def box18 : List (Fin 32) := [3,8,11,17,18,29,30]
private noncomputable def leaf3 : SignCertificate.Tree 32 := .leaf [(32,box7),(3744,box6),(32,box8),(96,box9),(352,box10),(160,box11),(352,box12),(384,box13),(288,box14),(160,box15),(64,box16),(224,box17),(256,box18)] [] 1344
private theorem checked3 : leaf3.checkCount tally 6 736281 mask0 pos0 neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 31 6 pos0 neg2 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf3 thresholdOK eq0 checked3
private noncomputable def box19 : List (Fin 32) := [1,4,8,11,15,18,22]
private noncomputable def pos4 := box19 :: pos2
private noncomputable def neg4 := box19 :: seedNeg
private noncomputable def mask4 := fullMask 1 box19 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box19 ||| a) eq2
private noncomputable def box20 : List (Fin 32) := [0,26,27,28,29,30,31]
private noncomputable def leaf5 : SignCertificate.Tree 32 := .leaf [(224,box20),(800,box19)] [] 224
private theorem checked5 : leaf5.checkCount tally 6 736281 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 31 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box21 : List (Fin 32) := [0,6,10,14,18,21,25]
private noncomputable def pos6 := box21 :: pos4
private noncomputable def neg6 := box21 :: seedNeg
private noncomputable def mask6 := fullMask 1 box21 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box21 ||| a) eq4
private noncomputable def box22 : List (Fin 32) := [3,5,9,15,26,29,31]
private noncomputable def box23 : List (Fin 32) := [3,4,13,17,22,30,31]
private noncomputable def box24 : List (Fin 32) := [3,8,9,13,23,29,31]
private noncomputable def box25 : List (Fin 32) := [3,4,13,22,25,29,30]
private noncomputable def box26 : List (Fin 32) := [4,5,9,19,26,28,30]
private noncomputable def box27 : List (Fin 32) := [2,5,13,17,25,28,30]
private noncomputable def box28 : List (Fin 32) := [4,5,11,16,23,27,30]
private noncomputable def box29 : List (Fin 32) := [4,5,9,16,22,28,31]
private noncomputable def leaf7 : SignCertificate.Tree 32 := .leaf [(640,box21),(64,box22),(64,box23),(64,box24),(32,box25),(32,box26),(32,box27),(64,box28),(32,box29)] [] 224
private theorem checked7 : leaf7.checkCount tally 6 736281 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 31 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box30 : List (Fin 32) := [0,6,12,17,21,23,28]
private noncomputable def pos8 := box30 :: pos6
private noncomputable def neg8 := box30 :: seedNeg
private noncomputable def mask8 := fullMask 1 box30 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box30 ||| a) eq6
private noncomputable def box31 : List (Fin 32) := [1,4,10,14,19,24,27]
private noncomputable def pos9 := box31 :: pos6
private noncomputable def neg9 := box31 :: neg8
private noncomputable def mask9 := fullMask 1 box31 ||| mask6
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box31 ||| a) eq6
private noncomputable def box32 : List (Fin 32) := [6,8,9,13,21,26,31]
private noncomputable def box33 : List (Fin 32) := [5,8,9,17,18,26,31]
private noncomputable def box34 : List (Fin 32) := [6,8,12,17,18,22,31]
private noncomputable def box35 : List (Fin 32) := [3,7,9,17,22,27,30]
private noncomputable def box36 : List (Fin 32) := [3,8,9,18,20,29,30]
private noncomputable def box37 : List (Fin 32) := [7,8,12,13,18,28,30]
private noncomputable def box38 : List (Fin 32) := [5,9,12,13,18,28,30]
private noncomputable def box39 : List (Fin 32) := [3,7,13,16,18,25,31]
private noncomputable def box40 : List (Fin 32) := [3,8,11,15,18,26,31]
private noncomputable def box41 : List (Fin 32) := [7,9,14,16,18,22,30]
private noncomputable def box42 : List (Fin 32) := [3,8,9,15,21,26,31]
private noncomputable def leaf10 : SignCertificate.Tree 32 := .leaf [(1664,box30),(3072,box31),(256,box32),(32,box33),(32,box34),(224,box35),(64,box36),(352,box37),(32,box38),(416,box39),(64,box40),(192,box41),(768,box42)] [] 1568
private theorem checked10 : leaf10.checkCount tally 6 736281 mask6 pos6 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 31 6 pos6 neg9 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf10 thresholdOK eq6 checked10
private noncomputable def box43 : List (Fin 32) := [3,5,9,11,16,20,26]
private noncomputable def pos11 := box43 :: pos9
private noncomputable def neg11 := box43 :: neg8
private noncomputable def mask11 := fullMask 1 box43 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box43 ||| a) eq9
private noncomputable def box44 : List (Fin 32) := [2,7,13,15,21,29,30]
private noncomputable def box45 : List (Fin 32) := [2,8,13,15,18,29,31]
private noncomputable def box46 : List (Fin 32) := [2,4,13,19,24,28,31]
private noncomputable def box47 : List (Fin 32) := [1,10,12,15,23,30,31]
private noncomputable def box48 : List (Fin 32) := [2,7,10,15,22,27,31]
private noncomputable def leaf12 : SignCertificate.Tree 32 := .leaf [(416,box30),(352,box43),(32,box44),(32,box45),(96,box46),(32,box47),(64,box48)] [] 224
private theorem checked12 : leaf12.checkCount tally 6 736281 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 31 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box49 : List (Fin 32) := [0,2,9,15,21,26,30]
private noncomputable def pos13 := box49 :: pos11
private noncomputable def neg13 := box49 :: neg8
private noncomputable def mask13 := fullMask 1 box49 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box49 ||| a) eq11
private noncomputable def box50 : List (Fin 32) := [4,7,11,14,16,19,29]
private noncomputable def pos14 := box50 :: pos11
private noncomputable def neg14 := box50 :: neg13
private noncomputable def mask14 := fullMask 1 box50 ||| mask11
private theorem eq14 : fullUnion 1 pos14 = mask14 := congrArg (fun a => fullMask 1 box50 ||| a) eq11
private noncomputable def box51 : List (Fin 32) := [5,8,13,19,22,25,27]
private noncomputable def box52 : List (Fin 32) := [3,8,10,15,20,25,31]
private noncomputable def box53 : List (Fin 32) := [5,8,10,13,20,25,31]
private noncomputable def box54 : List (Fin 32) := [5,9,13,18,21,25,27]
private noncomputable def leaf15 : SignCertificate.Tree 32 := .leaf [(320,box49),(256,box50),(96,box51),(224,box30),(32,box52),(64,box53),(32,box54)] [] 224
private theorem checked15 : leaf15.checkCount tally 6 736281 mask11 pos11 neg14 := by decide +kernel
private theorem ok15 : SignCertificate.Excludes 31 6 pos11 neg14 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf15 thresholdOK eq11 checked15
private noncomputable def box55 : List (Fin 32) := [3,7,11,13,18,24,27]
private noncomputable def pos16 := box55 :: pos14
private noncomputable def neg16 := box55 :: neg13
private noncomputable def mask16 : Nat := unionDigits% 32 1 1 seedMask [0,4,8,13,17,22,29] [0,4,9,12,20,24,27] [1,4,8,11,15,18,22] [0,6,10,14,18,21,25] [1,4,10,14,19,24,27] [3,5,9,11,16,20,26] [4,7,11,14,16,19,29] [3,7,11,13,18,24,27]
private theorem cached16 : fullMask 1 box55 ||| mask14 = mask16 := by decide +kernel
private theorem eq16 : fullUnion 1 pos16 = mask16 := (congrArg (fun a => fullMask 1 box55 ||| a) eq14).trans cached16
private noncomputable def box56 : List (Fin 32) := [5,8,10,18,20,22,31]
private noncomputable def box57 : List (Fin 32) := [4,5,10,15,19,29,31]
private noncomputable def box58 : List (Fin 32) := [1,8,14,18,20,25,31]
private noncomputable def box59 : List (Fin 32) := [5,10,14,16,20,22,29]
private noncomputable def box60 : List (Fin 32) := [5,6,10,17,20,25,30]
private noncomputable def box61 : List (Fin 32) := [5,8,10,16,18,24,31]
private noncomputable def leaf17 : SignCertificate.Tree 32 := .leaf [(32,box56),(224,box49),(192,box30),(352,box55),(96,box57),(32,box58),(32,box59),(32,box60),(32,box61)] [] 224
private theorem checked17 : leaf17.checkCount tally 6 736281 mask14 pos14 neg16 := by decide +kernel
private theorem ok17 : SignCertificate.Excludes 31 6 pos14 neg16 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf17 thresholdOK eq14 checked17
private noncomputable def box62 : List (Fin 32) := [1,5,7,10,18,24,31]
private noncomputable def pos18 := box62 :: pos16
private noncomputable def neg18 := box62 :: neg13
private noncomputable def mask18 := fullMask 1 box62 ||| mask16
private theorem eq18 : fullUnion 1 pos18 = mask18 := congrArg (fun a => fullMask 1 box62 ||| a) eq16
private noncomputable def box63 : List (Fin 32) := [5,6,8,16,21,27,30]
private noncomputable def box64 : List (Fin 32) := [8,9,12,18,19,22,29]
private noncomputable def box65 : List (Fin 32) := [6,10,12,14,19,25,29]
private noncomputable def box66 : List (Fin 32) := [8,10,14,16,20,23,27]
private noncomputable def box67 : List (Fin 32) := [4,11,14,17,20,25,27]
private noncomputable def box68 : List (Fin 32) := [6,10,14,15,20,22,29]
private noncomputable def box69 : List (Fin 32) := [4,8,13,15,19,26,29]
private noncomputable def box70 : List (Fin 32) := [3,8,11,16,20,27,29]
private noncomputable def box71 : List (Fin 32) := [3,8,14,16,21,24,29]
private noncomputable def box72 : List (Fin 32) := [4,10,12,15,19,25,29]
private noncomputable def box73 : List (Fin 32) := [4,7,13,16,20,23,30]
private noncomputable def box74 : List (Fin 32) := [4,9,13,16,20,25,28]
private noncomputable def box75 : List (Fin 32) := [8,10,14,18,20,22,27]
private noncomputable def box76 : List (Fin 32) := [3,8,12,14,19,27,30]
private noncomputable def box77 : List (Fin 32) := [4,8,11,14,22,27,29]
private noncomputable def leaf19 : SignCertificate.Tree 32 := .leaf [(96,box63),(5600,box49),(64,box64),(736,box65),(6720,box62),(5664,box30),(928,box66),(2144,box67),(128,box68),(1152,box69),(1568,box70),(832,box71),(1952,box72),(128,box73),(1056,box74),(768,box75),(896,box76),(288,box77)] [] 6720
private theorem checked19 : leaf19.checkCount tally 6 736281 mask16 pos16 neg18 := by decide +kernel
private theorem ok19 : SignCertificate.Excludes 31 6 pos16 neg18 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf19 thresholdOK eq16 checked19
private noncomputable def box78 : List (Fin 32) := [7,10,11,13,14,19,25]
private noncomputable def pos20 := box78 :: pos18
private noncomputable def neg20 := box78 :: neg13
private noncomputable def mask20 := fullMask 1 box78 ||| mask18
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box78 ||| a) eq18
private noncomputable def box79 : List (Fin 32) := [1,5,15,18,25,27,29]
private noncomputable def box80 : List (Fin 32) := [1,5,16,20,22,28,29]
private noncomputable def box81 : List (Fin 32) := [4,5,8,14,23,27,31]
private noncomputable def box82 : List (Fin 32) := [4,6,13,16,19,27,29]
private noncomputable def box83 : List (Fin 32) := [4,8,11,17,18,27,29]
private noncomputable def box84 : List (Fin 32) := [4,6,8,18,23,28,29]
private noncomputable def box85 : List (Fin 32) := [2,5,10,16,20,27,31]
private noncomputable def box86 : List (Fin 32) := [3,5,10,17,20,25,31]
private noncomputable def box87 : List (Fin 32) := [4,8,13,16,19,24,29]
private noncomputable def box88 : List (Fin 32) := [2,5,8,17,22,27,31]
private noncomputable def box89 : List (Fin 32) := [2,4,8,19,24,27,31]
private noncomputable def box90 : List (Fin 32) := [3,7,15,17,20,24,29]
private noncomputable def box91 : List (Fin 32) := [3,7,12,17,20,25,29]
private noncomputable def leaf21 : SignCertificate.Tree 32 := .leaf [(32,box79),(32,box80),(896,box49),(576,box78),(832,box30),(320,box81),(32,box82),(160,box83),(32,box84),(256,box85),(224,box86),(288,box87),(32,box88),(64,box89),(256,box90),(64,box91)] [] 896
private theorem checked21 : leaf21.checkCount tally 6 736281 mask18 pos18 neg20 := by decide +kernel
private theorem ok21 : SignCertificate.Excludes 31 6 pos18 neg20 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf21 thresholdOK eq18 checked21
private noncomputable def box92 : List (Fin 32) := [3,4,7,13,18,25,31]
private noncomputable def pos22 := box92 :: pos20
private noncomputable def neg22 := box92 :: neg13
private noncomputable def mask22 := fullMask 1 box92 ||| mask20
private theorem eq22 : fullUnion 1 pos22 = mask22 := congrArg (fun a => fullMask 1 box92 ||| a) eq20
private noncomputable def box93 : List (Fin 32) := [9,11,15,18,19,20,29]
private noncomputable def box94 : List (Fin 32) := [6,10,11,16,20,23,28]
private noncomputable def box95 : List (Fin 32) := [8,9,11,18,20,24,27]
private noncomputable def box96 : List (Fin 32) := [5,9,13,16,20,24,27]
private noncomputable def box97 : List (Fin 32) := [5,7,13,16,19,24,29]
private noncomputable def box98 : List (Fin 32) := [5,8,11,14,19,27,29]
private noncomputable def leaf23 : SignCertificate.Tree 32 := .leaf [(224,box49),(224,box92),(32,box93),(224,box30),(64,box94),(32,box95),(96,box96),(32,box97),(96,box98)] [] 224
private theorem checked23 : leaf23.checkCount tally 6 736281 mask20 pos20 neg22 := by decide +kernel
private theorem ok23 : SignCertificate.Excludes 31 6 pos20 neg22 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf23 thresholdOK eq20 checked23
private noncomputable def box99 : List (Fin 32) := [5,8,10,11,16,20,31]
private noncomputable def pos24 := box99 :: pos22
private noncomputable def neg24 := box99 :: neg13
private noncomputable def mask24 := fullMask 1 box99 ||| mask22
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box99 ||| a) eq22
private noncomputable def box100 : List (Fin 32) := [4,7,10,17,24,26,27]
private noncomputable def box101 : List (Fin 32) := [4,9,12,14,19,25,29]
private noncomputable def box102 : List (Fin 32) := [1,7,14,18,22,24,29]
private noncomputable def box103 : List (Fin 32) := [3,7,14,16,19,24,29]
private noncomputable def box104 : List (Fin 32) := [3,5,13,18,20,27,28]
private noncomputable def box105 : List (Fin 32) := [3,6,11,14,24,26,29]
private noncomputable def box106 : List (Fin 32) := [3,6,10,14,19,27,31]
private noncomputable def box107 : List (Fin 32) := [4,6,11,14,19,25,31]
private noncomputable def box108 : List (Fin 32) := [3,4,12,18,24,25,29]
private noncomputable def box109 : List (Fin 32) := [3,7,13,18,22,24,27]
private noncomputable def box110 : List (Fin 32) := [4,8,13,18,20,25,26]
private noncomputable def box111 : List (Fin 32) := [4,8,12,14,19,26,29]
private noncomputable def box112 : List (Fin 32) := [3,9,14,17,19,25,27]
private noncomputable def box113 : List (Fin 32) := [1,5,11,18,24,27,29]
private noncomputable def box114 : List (Fin 32) := [3,5,14,18,24,26,27]
private noncomputable def box115 : List (Fin 32) := [5,7,13,18,19,25,27]
private noncomputable def leaf25 : SignCertificate.Tree 32 := .leaf [(2240,box49),(1600,box99),(160,box100),(288,box101),(192,box102),(704,box103),(2016,box30),(224,box104),(128,box105),(160,box106),(480,box107),(672,box108),(288,box109),(416,box110),(224,box111),(32,box112),(32,box113),(32,box114),(352,box115)] [] 2240
private theorem checked25 : leaf25.checkCount tally 6 736281 mask22 pos22 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 31 6 pos22 neg24 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf25 thresholdOK eq22 checked25
private noncomputable def box116 : List (Fin 32) := [5,7,10,13,18,23,31]
private noncomputable def pos26 := box116 :: pos24
private noncomputable def neg26 := box116 :: neg13
private noncomputable def mask26 := fullMask 1 box116 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box116 ||| a) eq24
private noncomputable def box117 : List (Fin 32) := [1,5,10,16,20,27,31]
private noncomputable def box118 : List (Fin 32) := [1,5,11,14,22,27,31]
private noncomputable def box119 : List (Fin 32) := [5,6,11,14,19,27,29]
private noncomputable def box120 : List (Fin 32) := [3,7,13,17,20,25,27]
private noncomputable def box121 : List (Fin 32) := [4,8,11,17,20,24,27]
private noncomputable def box122 : List (Fin 32) := [3,5,11,16,19,25,31]
private noncomputable def box123 : List (Fin 32) := [3,5,12,14,20,25,31]
private noncomputable def box124 : List (Fin 32) := [3,5,11,14,19,27,31]
private noncomputable def box125 : List (Fin 32) := [3,5,13,18,20,25,28]
private noncomputable def box126 : List (Fin 32) := [3,7,11,14,20,27,29]
private noncomputable def box127 : List (Fin 32) := [4,9,11,14,19,25,29]
private noncomputable def box128 : List (Fin 32) := [4,8,13,14,19,24,29]
private noncomputable def box129 : List (Fin 32) := [1,6,11,16,20,25,31]
private noncomputable def box130 : List (Fin 32) := [3,8,10,16,19,25,29]
private noncomputable def box131 : List (Fin 32) := [4,10,12,16,19,23,27]
private noncomputable def box132 : List (Fin 32) := [3,10,14,16,20,22,27]
private noncomputable def box133 : List (Fin 32) := [4,7,14,16,18,25,28]
private noncomputable def box134 : List (Fin 32) := [4,5,11,14,21,27,29]
private noncomputable def box135 : List (Fin 32) := [4,7,13,16,18,24,29]
private noncomputable def box136 : List (Fin 32) := [3,5,11,15,20,27,29]
private noncomputable def box137 : List (Fin 32) := [4,8,12,16,19,22,29]
private noncomputable def leaf27 : SignCertificate.Tree 32 := .leaf [(64,box117),(64,box118),(2464,box49),(1280,box116),(128,box119),(320,box120),(800,box121),(1952,box30),(224,box122),(192,box123),(256,box124),(96,box125),(384,box126),(64,box127),(704,box128),(384,box129),(768,box130),(128,box131),(160,box132),(416,box133),(96,box134),(64,box135),(64,box136),(192,box137)] [] 2464
private theorem checked27 : leaf27.checkCount tally 6 736281 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 31 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box138 : List (Fin 32) := [1,9,14,17,19,20,31]
private noncomputable def box139 : List (Fin 32) := [1,9,13,15,19,23,29]
private noncomputable def box140 : List (Fin 32) := [1,10,12,17,20,22,27]
private noncomputable def box141 : List (Fin 32) := [3,4,6,14,22,28,30]
private noncomputable def box142 : List (Fin 32) := [0,6,9,16,22,28,29]
private noncomputable def box143 : List (Fin 32) := [0,6,9,18,21,25,31]
private noncomputable def box144 : List (Fin 32) := [0,6,10,12,24,28,31]
private noncomputable def box145 : List (Fin 32) := [0,6,10,15,20,27,31]
private noncomputable def box146 : List (Fin 32) := [4,7,12,17,19,22,26]
private noncomputable def box147 : List (Fin 32) := [4,8,12,16,18,23,26]
private noncomputable def box148 : List (Fin 32) := [7,8,13,16,17,24,25]
private noncomputable def box149 : List (Fin 32) := [7,10,12,14,17,25,26]
private noncomputable def box150 : List (Fin 32) := [1,5,7,11,24,28,31]
private noncomputable def box151 : List (Fin 32) := [2,5,10,19,23,25,26]
private noncomputable def box152 : List (Fin 32) := [2,4,9,16,20,26,29]
private noncomputable def box153 : List (Fin 32) := [1,5,10,18,19,26,29]
private noncomputable def box154 : List (Fin 32) := [2,5,8,18,20,25,29]
private noncomputable def box155 : List (Fin 32) := [0,3,10,14,23,30,31]
private noncomputable def box156 : List (Fin 32) := [3,11,13,17,20,21,24]
private noncomputable def box157 : List (Fin 32) := [2,3,11,17,21,24,30]
private noncomputable def leaf28 : SignCertificate.Tree 32 := .leaf [(192,box138),(10496,box139),(1952,box140),(10272,box141),(1152,box142),(3648,box143),(2208,box144),(2240,box145),(9472,box146),(7168,box147),(6656,box148),(4192,box149),(9216,box150),(1696,box151),(7872,box152),(992,box153),(2336,box154),(3488,box155),(8256,box156),(832,box157),(10112,box49)] [] 22848
private theorem checked28 : leaf28.checkCount tally 6 736281 mask26 pos26 neg13 := by decide +kernel
private theorem ok28 : SignCertificate.Excludes 31 6 pos26 neg13 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf28 thresholdOK eq26 checked28
private theorem ok26 : SignCertificate.Excludes 31 6 pos24 neg13 := SignCertificate.splitExcludes box116 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 31 6 pos22 neg13 := SignCertificate.splitExcludes box99 (by decide) ok26 ok25
private theorem ok22 : SignCertificate.Excludes 31 6 pos20 neg13 := SignCertificate.splitExcludes box92 (by decide) ok24 ok23
private theorem ok20 : SignCertificate.Excludes 31 6 pos18 neg13 := SignCertificate.splitExcludes box78 (by decide) ok22 ok21
private theorem ok18 : SignCertificate.Excludes 31 6 pos16 neg13 := SignCertificate.splitExcludes box62 (by decide) ok20 ok19
private theorem ok16 : SignCertificate.Excludes 31 6 pos14 neg13 := SignCertificate.splitExcludes box55 (by decide) ok18 ok17
private theorem ok14 : SignCertificate.Excludes 31 6 pos11 neg13 := SignCertificate.splitExcludes box50 (by decide) ok16 ok15
private noncomputable def box158 : List (Fin 32) := [2,4,8,11,14,16,31]
private noncomputable def pos29 := box158 :: pos13
private noncomputable def neg29 := box158 :: neg8
private noncomputable def mask29 : Nat := unionDigits% 32 1 1 seedMask [0,4,8,13,17,22,29] [0,4,9,12,20,24,27] [1,4,8,11,15,18,22] [0,6,10,14,18,21,25] [1,4,10,14,19,24,27] [3,5,9,11,16,20,26] [0,2,9,15,21,26,30] [2,4,8,11,14,16,31]
private theorem cached29 : fullMask 1 box158 ||| mask13 = mask29 := by decide +kernel
private theorem eq29 : fullUnion 1 pos29 = mask29 := (congrArg (fun a => fullMask 1 box158 ||| a) eq13).trans cached29
private noncomputable def box159 : List (Fin 32) := [3,5,14,15,25,27,30]
private noncomputable def box160 : List (Fin 32) := [5,10,12,18,20,25,27]
private noncomputable def box161 : List (Fin 32) := [3,9,15,19,23,25,27]
private noncomputable def box162 : List (Fin 32) := [4,5,10,20,24,26,30]
private noncomputable def box163 : List (Fin 32) := [3,7,10,18,20,26,30]
private noncomputable def box164 : List (Fin 32) := [5,9,10,15,20,26,29]
private noncomputable def leaf30 : SignCertificate.Tree 32 := .leaf [(32,box159),(224,box158),(448,box30),(32,box160),(96,box161),(64,box162),(96,box163),(32,box164)] [] 224
private theorem checked30 : leaf30.checkCount tally 6 736281 mask13 pos13 neg29 := by decide +kernel
private theorem ok30 : SignCertificate.Excludes 31 6 pos13 neg29 := SignCertificate.excludesBlocks (pairs:=1682928) (steps:=5) leaf30 thresholdOK eq13 checked30
private theorem ok29 : SignCertificate.Excludes 31 6 pos13 neg8 := SignCertificate.splitExcludes box158 (by decide) region1 ok30
private theorem ok13 : SignCertificate.Excludes 31 6 pos11 neg8 := SignCertificate.splitExcludes box49 (by decide) ok29 ok14
private theorem ok11 : SignCertificate.Excludes 31 6 pos9 neg8 := SignCertificate.splitExcludes box43 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 31 6 pos6 neg8 := SignCertificate.splitExcludes box31 (by decide) ok11 ok10
private theorem ok8 : SignCertificate.Excludes 31 6 pos6 seedNeg := SignCertificate.splitExcludes box30 (by decide) region11 ok9
private theorem ok6 : SignCertificate.Excludes 31 6 pos4 seedNeg := SignCertificate.splitExcludes box21 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 31 6 pos2 seedNeg := SignCertificate.splitExcludes box19 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 31 6 pos0 seedNeg := SignCertificate.splitExcludes box6 (by decide) ok4 ok3
private theorem ok0 : SignCertificate.Excludes 31 6 seedPos seedNeg := SignCertificate.splitExcludes box0 (by decide) ok2 ok1

theorem region12 : SignCertificate.Excludes 31 6 [] [] := ok0

end MMSConjecture.N32K7
