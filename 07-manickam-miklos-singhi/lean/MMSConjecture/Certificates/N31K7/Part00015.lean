import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N31K7.Part00001
import MMSConjecture.Certificates.N31K7.Part00003
import MMSConjecture.Certificates.N31K7.Part00014

namespace MMSConjecture.N31K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def seedPos : List (List (Fin 31)) := []
private noncomputable def seedNeg : List (List (Fin 31)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 31 1 1 zeroMask
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 30 6 ≤ 593775 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1314788 5
private noncomputable def box0 : List (Fin 31) := [0,6,8,12,16,20,27]
private noncomputable def pos0 := box0 :: seedPos
private noncomputable def neg0 := box0 :: seedNeg
private noncomputable def mask0 := fullMask 1 box0 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box0 ||| a) seedEq
private noncomputable def box1 : List (Fin 31) := [3,5,11,18,21,26,29]
private noncomputable def box2 : List (Fin 31) := [3,4,11,20,23,26,30]
private noncomputable def box3 : List (Fin 31) := [3,4,11,18,25,26,30]
private noncomputable def box4 : List (Fin 31) := [3,4,15,18,23,25,30]
private noncomputable def box5 : List (Fin 31) := [4,11,14,19,21,24,26]
private noncomputable def box6 : List (Fin 31) := [2,5,11,18,23,25,30]
private noncomputable def box7 : List (Fin 31) := [2,5,15,19,23,25,29]
private noncomputable def box8 : List (Fin 31) := [3,5,10,15,22,26,30]
private noncomputable def box9 : List (Fin 31) := [3,5,14,15,22,24,30]
private noncomputable def leaf1 : SignCertificate.Tree 31 := .leaf [(527,box0),(31,box1),(31,box2),(31,box3),(62,box4),(93,box5),(31,box6),(93,box7),(31,box8),(31,box9)] [] 217
private theorem checked1 : leaf1.checkCount tally 6 593775 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 30 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box10 : List (Fin 31) := [1,4,7,11,14,18,21]
private noncomputable def pos2 := box10 :: pos0
private noncomputable def neg2 := box10 :: seedNeg
private noncomputable def mask2 := fullMask 1 box10 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box10 ||| a) eq0
private noncomputable def box11 : List (Fin 31) := [0,25,26,27,28,29,30]
private noncomputable def leaf3 : SignCertificate.Tree 31 := .leaf [(217,box11),(744,box10)] [] 217
private theorem checked3 : leaf3.checkCount tally 6 593775 mask0 pos0 neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 30 6 pos0 neg2 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf3 thresholdOK eq0 checked3
private noncomputable def box12 : List (Fin 31) := [0,4,7,15,18,23,26]
private noncomputable def pos4 := box12 :: pos2
private noncomputable def neg4 := box12 :: seedNeg
private noncomputable def mask4 := fullMask 1 box12 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box12 ||| a) eq2
private noncomputable def box13 : List (Fin 31) := [3,12,13,14,20,22,30]
private noncomputable def box14 : List (Fin 31) := [3,10,12,16,21,22,29]
private noncomputable def box15 : List (Fin 31) := [2,8,11,13,20,28,30]
private noncomputable def box16 : List (Fin 31) := [2,10,12,14,22,25,29]
private noncomputable def box17 : List (Fin 31) := [5,9,12,14,20,22,29]
private noncomputable def box18 : List (Fin 31) := [3,7,11,13,21,28,29]
private noncomputable def box19 : List (Fin 31) := [6,9,11,13,21,22,30]
private noncomputable def box20 : List (Fin 31) := [6,10,11,14,20,22,29]
private noncomputable def box21 : List (Fin 31) := [3,10,12,14,17,25,30]
private noncomputable def leaf5 : SignCertificate.Tree 31 := .leaf [(558,box12),(62,box13),(31,box14),(62,box15),(31,box16),(31,box17),(62,box18),(31,box19),(31,box20),(62,box21)] [] 217
private theorem checked5 : leaf5.checkCount tally 6 593775 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 30 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box22 : List (Fin 31) := [0,3,6,10,15,23,29]
private noncomputable def pos6 := box22 :: pos4
private noncomputable def neg6 := box22 :: seedNeg
private noncomputable def mask6 := fullMask 1 box22 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box22 ||| a) eq4
private noncomputable def box23 : List (Fin 31) := [4,9,14,17,19,24,27]
private noncomputable def box24 : List (Fin 31) := [4,11,16,19,20,22,27]
private noncomputable def box25 : List (Fin 31) := [5,9,13,15,20,22,28]
private noncomputable def box26 : List (Fin 31) := [2,12,13,20,22,26,27]
private noncomputable def box27 : List (Fin 31) := [2,8,14,17,20,26,28]
private noncomputable def box28 : List (Fin 31) := [2,9,13,18,20,25,28]
private noncomputable def box29 : List (Fin 31) := [2,8,13,18,21,25,28]
private noncomputable def box30 : List (Fin 31) := [5,9,14,19,20,24,26]
private noncomputable def box31 : List (Fin 31) := [9,12,14,17,21,22,26]
private noncomputable def box32 : List (Fin 31) := [5,8,12,16,19,26,27]
private noncomputable def box33 : List (Fin 31) := [7,9,11,14,21,26,27]
private noncomputable def leaf7 : SignCertificate.Tree 31 := .leaf [(868,box22),(124,box23),(155,box24),(62,box25),(62,box26),(93,box27),(31,box28),(248,box29),(31,box30),(155,box31),(62,box32),(31,box33)] [] 434
private theorem checked7 : leaf7.checkCount tally 6 593775 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 30 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box34 : List (Fin 31) := [0,5,12,14,17,25,28]
private noncomputable def pos8 := box34 :: pos6
private noncomputable def neg8 := box34 :: seedNeg
private noncomputable def mask8 := fullMask 1 box34 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box34 ||| a) eq6
private noncomputable def box35 : List (Fin 31) := [3,4,8,10,19,21,26]
private noncomputable def pos9 := box35 :: pos6
private noncomputable def neg9 := box35 :: neg8
private noncomputable def mask9 := fullMask 1 box35 ||| mask6
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box35 ||| a) eq6
private noncomputable def box36 : List (Fin 31) := [2,8,13,15,19,24,30]
private noncomputable def box37 : List (Fin 31) := [2,10,12,16,20,24,29]
private noncomputable def box38 : List (Fin 31) := [1,10,13,19,22,24,30]
private noncomputable def box39 : List (Fin 31) := [1,8,16,18,23,24,30]
private noncomputable def box40 : List (Fin 31) := [2,9,11,14,20,25,30]
private noncomputable def box41 : List (Fin 31) := [2,8,11,15,21,24,30]
private noncomputable def box42 : List (Fin 31) := [2,7,11,20,22,24,29]
private noncomputable def box43 : List (Fin 31) := [2,7,13,16,21,23,30]
private noncomputable def leaf10 : SignCertificate.Tree 31 := .leaf [(2697,box34),(2480,box35),(93,box36),(403,box37),(93,box38),(682,box39),(31,box40),(93,box41),(372,box42),(744,box43)] [] 1736
private theorem checked10 : leaf10.checkCount tally 6 593775 mask6 pos6 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 30 6 pos6 neg9 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf10 thresholdOK eq6 checked10
private noncomputable def box44 : List (Fin 31) := [1,6,10,15,18,21,23]
private noncomputable def pos11 := box44 :: pos9
private noncomputable def neg11 := box44 :: neg8
private noncomputable def mask11 := fullMask 1 box44 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box44 ||| a) eq9
private noncomputable def box45 : List (Fin 31) := [3,7,9,13,21,27,30]
private noncomputable def box46 : List (Fin 31) := [4,7,11,13,20,26,29]
private noncomputable def box47 : List (Fin 31) := [4,7,9,13,25,27,29]
private noncomputable def box48 : List (Fin 31) := [3,4,9,20,25,28,30]
private noncomputable def box49 : List (Fin 31) := [3,7,8,14,25,27,30]
private noncomputable def leaf12 : SignCertificate.Tree 31 := .leaf [(217,box34),(434,box44),(62,box45),(62,box46),(31,box47),(124,box48),(31,box49)] [] 217
private theorem checked12 : leaf12.checkCount tally 6 593775 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 30 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box50 : List (Fin 31) := [1,3,8,11,19,24,27]
private noncomputable def pos13 := box50 :: pos11
private noncomputable def neg13 := box50 :: neg8
private noncomputable def mask13 := fullMask 1 box50 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box50 ||| a) eq11
private noncomputable def box51 : List (Fin 31) := [5,7,9,15,21,23,30]
private noncomputable def box52 : List (Fin 31) := [4,7,13,16,18,22,30]
private noncomputable def box53 : List (Fin 31) := [6,11,15,18,21,22,26]
private noncomputable def box54 : List (Fin 31) := [8,10,16,17,21,22,26]
private noncomputable def box55 : List (Fin 31) := [6,10,13,18,20,23,26]
private noncomputable def box56 : List (Fin 31) := [4,7,10,17,21,23,29]
private noncomputable def box57 : List (Fin 31) := [2,6,13,18,22,23,30]
private noncomputable def box58 : List (Fin 31) := [5,7,10,16,20,23,29]
private noncomputable def box59 : List (Fin 31) := [2,10,14,16,21,22,30]
private noncomputable def leaf14 : SignCertificate.Tree 31 := .leaf [(217,box34),(62,box51),(341,box50),(62,box52),(31,box53),(31,box54),(31,box55),(31,box56),(31,box57),(62,box58),(62,box59)] [] 217
private theorem checked14 : leaf14.checkCount tally 6 593775 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 30 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box60 : List (Fin 31) := [1,6,8,15,19,22,26]
private noncomputable def pos15 := box60 :: pos13
private noncomputable def neg15 := box60 :: neg8
private noncomputable def mask15 : Nat := unionDigits% 31 1 1 seedMask [0,6,8,12,16,20,27] [1,4,7,11,14,18,21] [0,4,7,15,18,23,26] [0,3,6,10,15,23,29] [3,4,8,10,19,21,26] [1,6,10,15,18,21,23] [1,3,8,11,19,24,27] [1,6,8,15,19,22,26]
private theorem cached15 : fullMask 1 box60 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box60 ||| a) eq13).trans cached15
private noncomputable def box61 : List (Fin 31) := [3,4,13,18,24,27,29]
private noncomputable def box62 : List (Fin 31) := [4,8,11,13,18,24,30]
private noncomputable def box63 : List (Fin 31) := [4,9,11,13,20,24,29]
private noncomputable def box64 : List (Fin 31) := [3,7,12,13,21,24,30]
private noncomputable def box65 : List (Fin 31) := [3,8,11,13,20,24,30]
private noncomputable def box66 : List (Fin 31) := [3,4,11,18,21,27,30]
private noncomputable def leaf16 : SignCertificate.Tree 31 := .leaf [(217,box34),(465,box60),(31,box61),(62,box62),(31,box63),(31,box64),(31,box65),(93,box66)] [] 217
private theorem checked16 : leaf16.checkCount tally 6 593775 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 30 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box67 : List (Fin 31) := [1,3,7,9,15,20,30]
private noncomputable def pos17 := box67 :: pos15
private noncomputable def neg17 := box67 :: neg8
private noncomputable def mask17 := fullMask 1 box67 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box67 ||| a) eq15
private noncomputable def box68 : List (Fin 31) := [2,6,10,19,22,26,29]
private noncomputable def box69 : List (Fin 31) := [4,8,11,19,21,24,27]
private noncomputable def box70 : List (Fin 31) := [2,11,15,19,23,24,27]
private noncomputable def box71 : List (Fin 31) := [2,10,16,21,22,24,27]
private noncomputable def box72 : List (Fin 31) := [4,8,10,16,20,23,29]
private noncomputable def box73 : List (Fin 31) := [2,8,13,17,21,23,29]
private noncomputable def box74 : List (Fin 31) := [6,11,14,16,20,23,26]
private noncomputable def box75 : List (Fin 31) := [5,9,13,18,22,23,26]
private noncomputable def leaf18 : SignCertificate.Tree 31 := .leaf [(62,box68),(620,box34),(434,box67),(341,box69),(62,box70),(31,box71),(93,box72),(93,box73),(31,box74),(155,box75)] [] 434
private theorem checked18 : leaf18.checkCount tally 6 593775 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 30 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf18 thresholdOK eq15 checked18
private theorem ok17 : SignCertificate.Excludes 30 6 pos15 neg8 := SignCertificate.splitExcludes box67 (by decide) region1 ok18
private theorem ok15 : SignCertificate.Excludes 30 6 pos13 neg8 := SignCertificate.splitExcludes box60 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 30 6 pos11 neg8 := SignCertificate.splitExcludes box50 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 30 6 pos9 neg8 := SignCertificate.splitExcludes box44 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 30 6 pos6 neg8 := SignCertificate.splitExcludes box35 (by decide) ok11 ok10
private noncomputable def box76 : List (Fin 31) := [0,6,11,16,19,24,28]
private noncomputable def pos20 := box76 :: pos8
private noncomputable def neg20 := box76 :: seedNeg
private noncomputable def mask20 := fullMask 1 box76 ||| mask8
private theorem eq20 : fullUnion 1 pos20 = mask20 := congrArg (fun a => fullMask 1 box76 ||| a) eq8
private noncomputable def box77 : List (Fin 31) := [2,4,9,13,18,22,26]
private noncomputable def pos21 := box77 :: pos8
private noncomputable def neg21 := box77 :: neg20
private noncomputable def mask21 := fullMask 1 box77 ||| mask8
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box77 ||| a) eq8
private noncomputable def box78 : List (Fin 31) := [5,8,11,13,17,25,30]
private noncomputable def box79 : List (Fin 31) := [5,7,8,13,21,27,30]
private noncomputable def box80 : List (Fin 31) := [1,9,12,15,21,29,30]
private noncomputable def box81 : List (Fin 31) := [1,8,12,15,23,27,30]
private noncomputable def box82 : List (Fin 31) := [3,7,14,15,17,25,30]
private noncomputable def leaf22 : SignCertificate.Tree 31 := .leaf [(372,box76),(403,box77),(31,box78),(62,box79),(31,box80),(31,box81),(31,box82)] [] 217
private theorem checked22 : leaf22.checkCount tally 6 593775 mask8 pos8 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 30 6 pos8 neg21 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf22 thresholdOK eq8 checked22
private noncomputable def box83 : List (Fin 31) := [1,4,8,12,17,21,29]
private noncomputable def pos23 := box83 :: pos21
private noncomputable def neg23 := box83 :: neg20
private noncomputable def mask23 := fullMask 1 box83 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box83 ||| a) eq21
private noncomputable def box84 : List (Fin 31) := [3,9,10,19,24,26,27]
private noncomputable def box85 : List (Fin 31) := [3,9,13,15,22,25,27]
private noncomputable def box86 : List (Fin 31) := [3,7,13,17,22,25,27]
private noncomputable def box87 : List (Fin 31) := [3,6,13,20,23,26,27]
private noncomputable def box88 : List (Fin 31) := [6,9,14,15,20,25,26]
private noncomputable def leaf24 : SignCertificate.Tree 31 := .leaf [(217,box76),(434,box83),(31,box84),(62,box85),(31,box86),(93,box87),(93,box88)] [] 217
private theorem checked24 : leaf24.checkCount tally 6 593775 mask21 pos21 neg23 := by decide +kernel
private theorem ok24 : SignCertificate.Excludes 30 6 pos21 neg23 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf24 thresholdOK eq21 checked24
private noncomputable def box89 : List (Fin 31) := [3,5,8,10,14,21,26]
private noncomputable def pos25 := box89 :: pos23
private noncomputable def neg25 := box89 :: neg20
private noncomputable def mask25 : Nat := unionDigits% 31 1 1 seedMask [0,6,8,12,16,20,27] [1,4,7,11,14,18,21] [0,4,7,15,18,23,26] [0,3,6,10,15,23,29] [0,5,12,14,17,25,28] [2,4,9,13,18,22,26] [1,4,8,12,17,21,29] [3,5,8,10,14,21,26]
private theorem cached25 : fullMask 1 box89 ||| mask23 = mask25 := by decide +kernel
private theorem eq25 : fullUnion 1 pos25 = mask25 := (congrArg (fun a => fullMask 1 box89 ||| a) eq23).trans cached25
private noncomputable def box90 : List (Fin 31) := [2,14,17,21,22,23,27]
private noncomputable def box91 : List (Fin 31) := [2,9,12,18,21,23,29]
private noncomputable def box92 : List (Fin 31) := [2,4,13,18,21,29,30]
private noncomputable def box93 : List (Fin 31) := [2,4,13,19,23,26,30]
private noncomputable def box94 : List (Fin 31) := [2,4,12,18,23,27,30]
private noncomputable def leaf26 : SignCertificate.Tree 31 := .leaf [(1736,box76),(1209,box89),(62,box90),(341,box91),(31,box92),(31,box93),(434,box94)] [] 868
private theorem checked26 : leaf26.checkCount tally 6 593775 mask23 pos23 neg25 := by decide +kernel
private theorem ok26 : SignCertificate.Excludes 30 6 pos23 neg25 := SignCertificate.excludesBlocks (pairs:=1314788) (steps:=5) leaf26 thresholdOK eq23 checked26
private theorem ok25 : SignCertificate.Excludes 30 6 pos23 neg20 := SignCertificate.splitExcludes box89 (by decide) region3 ok26
private theorem ok23 : SignCertificate.Excludes 30 6 pos21 neg20 := SignCertificate.splitExcludes box83 (by decide) ok25 ok24
private theorem ok21 : SignCertificate.Excludes 30 6 pos8 neg20 := SignCertificate.splitExcludes box77 (by decide) ok23 ok22
private theorem ok20 : SignCertificate.Excludes 30 6 pos8 seedNeg := SignCertificate.splitExcludes box76 (by decide) region14 ok21
private theorem ok8 : SignCertificate.Excludes 30 6 pos6 seedNeg := SignCertificate.splitExcludes box34 (by decide) ok20 ok9
private theorem ok6 : SignCertificate.Excludes 30 6 pos4 seedNeg := SignCertificate.splitExcludes box22 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 30 6 pos2 seedNeg := SignCertificate.splitExcludes box12 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 30 6 pos0 seedNeg := SignCertificate.splitExcludes box10 (by decide) ok4 ok3
private theorem ok0 : SignCertificate.Excludes 30 6 seedPos seedNeg := SignCertificate.splitExcludes box0 (by decide) ok2 ok1

theorem region15 : SignCertificate.Excludes 30 6 [] [] := ok0

end MMSConjecture.N31K7
