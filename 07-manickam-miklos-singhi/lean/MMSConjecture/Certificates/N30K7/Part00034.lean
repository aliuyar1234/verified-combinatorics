import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N30K7.Part00003
import MMSConjecture.Certificates.N30K7.Part00033

namespace MMSConjecture.N30K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def seedPos : List (List (Fin 30)) := []
private noncomputable def seedNeg : List (List (Fin 30)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 30 1 1 zeroMask
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 29 6 ≤ 475020 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 1017900 5
private noncomputable def box0 : List (Fin 30) := [0,4,7,12,16,21,27]
private noncomputable def pos0 := box0 :: seedPos
private noncomputable def neg0 := box0 :: seedNeg
private noncomputable def mask0 := fullMask 1 box0 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box0 ||| a) seedEq
private noncomputable def box1 : List (Fin 30) := [9,10,11,20,21,24,25]
private noncomputable def box2 : List (Fin 30) := [3,9,14,17,19,25,26]
private noncomputable def box3 : List (Fin 30) := [3,9,11,18,23,24,26]
private noncomputable def box4 : List (Fin 30) := [10,11,13,15,20,24,25]
private noncomputable def leaf1 : SignCertificate.Tree 30 := .leaf [(630,box0),(30,box1),(150,box2),(60,box3),(30,box4)] [] 210
private theorem checked1 : leaf1.checkCount tally 6 475020 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 29 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box5 : List (Fin 30) := [0,3,8,13,19,22,25]
private noncomputable def pos2 := box5 :: pos0
private noncomputable def neg2 := box5 :: seedNeg
private noncomputable def mask2 := fullMask 1 box5 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box5 ||| a) eq0
private noncomputable def box6 : List (Fin 30) := [2,6,12,15,18,26,29]
private noncomputable def box7 : List (Fin 30) := [5,7,12,15,17,23,28]
private noncomputable def box8 : List (Fin 30) := [2,9,11,14,17,28,29]
private noncomputable def box9 : List (Fin 30) := [2,8,11,17,18,27,28]
private noncomputable def box10 : List (Fin 30) := [6,9,11,12,18,26,28]
private noncomputable def box11 : List (Fin 30) := [5,10,11,15,17,21,29]
private noncomputable def box12 : List (Fin 30) := [5,7,11,16,18,21,29]
private noncomputable def leaf3 : SignCertificate.Tree 30 := .leaf [(60,box6),(510,box5),(120,box7),(30,box8),(30,box9),(30,box10),(30,box11),(90,box12)] [] 210
private theorem checked3 : leaf3.checkCount tally 6 475020 mask0 pos0 neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 29 6 pos0 neg2 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf3 thresholdOK eq0 checked3
private noncomputable def box13 : List (Fin 30) := [1,4,7,10,14,17,20]
private noncomputable def pos4 := box13 :: pos2
private noncomputable def neg4 := box13 :: seedNeg
private noncomputable def mask4 := fullMask 1 box13 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box13 ||| a) eq2
private noncomputable def box14 : List (Fin 30) := [0,24,25,26,27,28,29]
private noncomputable def leaf5 : SignCertificate.Tree 30 := .leaf [(210,box14),(690,box13)] [] 210
private theorem checked5 : leaf5.checkCount tally 6 475020 mask2 pos2 neg4 := by decide +kernel
private theorem ok5 : SignCertificate.Excludes 29 6 pos2 neg4 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf5 thresholdOK eq2 checked5
private noncomputable def box15 : List (Fin 30) := [0,6,9,12,17,20,24]
private noncomputable def pos6 := box15 :: pos4
private noncomputable def neg6 := box15 :: seedNeg
private noncomputable def mask6 := fullMask 1 box15 ||| mask4
private theorem eq6 : fullUnion 1 pos6 = mask6 := congrArg (fun a => fullMask 1 box15 ||| a) eq4
private noncomputable def box16 : List (Fin 30) := [3,4,14,18,23,26,28]
private noncomputable def box17 : List (Fin 30) := [2,4,12,16,22,28,29]
private noncomputable def box18 : List (Fin 30) := [3,5,8,16,22,27,29]
private noncomputable def box19 : List (Fin 30) := [4,5,15,16,19,24,28]
private noncomputable def box20 : List (Fin 30) := [3,5,8,15,23,28,29]
private noncomputable def box21 : List (Fin 30) := [3,4,11,15,22,27,29]
private noncomputable def box22 : List (Fin 30) := [2,5,14,16,21,26,28]
private noncomputable def leaf7 : SignCertificate.Tree 30 := .leaf [(540,box15),(30,box16),(30,box17),(60,box18),(60,box19),(30,box20),(90,box21),(60,box22)] [] 210
private theorem checked7 : leaf7.checkCount tally 6 475020 mask4 pos4 neg6 := by decide +kernel
private theorem ok7 : SignCertificate.Excludes 29 6 pos4 neg6 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf7 thresholdOK eq4 checked7
private noncomputable def box23 : List (Fin 30) := [0,4,11,16,20,24,26]
private noncomputable def pos8 := box23 :: pos6
private noncomputable def neg8 := box23 :: seedNeg
private noncomputable def mask8 := fullMask 1 box23 ||| mask6
private theorem eq8 : fullUnion 1 pos8 = mask8 := congrArg (fun a => fullMask 1 box23 ||| a) eq6
private noncomputable def box24 : List (Fin 30) := [3,5,7,10,14,18,25]
private noncomputable def pos9 := box24 :: pos6
private noncomputable def neg9 := box24 :: neg8
private noncomputable def mask9 := fullMask 1 box24 ||| mask6
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box24 ||| a) eq6
private noncomputable def box25 : List (Fin 30) := [2,6,13,15,21,23,29]
private noncomputable def box26 : List (Fin 30) := [1,9,13,19,22,23,29]
private noncomputable def box27 : List (Fin 30) := [2,8,13,17,19,23,28]
private noncomputable def box28 : List (Fin 30) := [2,9,14,17,20,22,28]
private noncomputable def box29 : List (Fin 30) := [2,8,9,13,22,27,29]
private noncomputable def box30 : List (Fin 30) := [1,7,11,15,22,28,29]
private noncomputable def box31 : List (Fin 30) := [2,9,11,14,20,23,29]
private noncomputable def leaf10 : SignCertificate.Tree 30 := .leaf [(30,box25),(300,box23),(270,box24),(90,box26),(60,box27),(60,box28),(30,box29),(30,box30),(30,box31)] [] 210
private theorem checked10 : leaf10.checkCount tally 6 475020 mask6 pos6 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 29 6 pos6 neg9 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf10 thresholdOK eq6 checked10
private noncomputable def box32 : List (Fin 30) := [1,5,8,10,15,21,28]
private noncomputable def pos11 := box32 :: pos9
private noncomputable def neg11 := box32 :: neg8
private noncomputable def mask11 := fullMask 1 box32 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box32 ||| a) eq9
private noncomputable def box33 : List (Fin 30) := [8,11,14,17,19,22,25]
private noncomputable def box34 : List (Fin 30) := [5,10,14,16,21,23,25]
private noncomputable def box35 : List (Fin 30) := [3,6,13,18,19,25,27]
private noncomputable def box36 : List (Fin 30) := [3,11,13,14,19,24,27]
private noncomputable def box37 : List (Fin 30) := [3,7,13,16,20,23,27]
private noncomputable def leaf12 : SignCertificate.Tree 30 := .leaf [(210,box23),(420,box32),(30,box33),(30,box34),(120,box35),(30,box36),(60,box37)] [] 210
private theorem checked12 : leaf12.checkCount tally 6 475020 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 29 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box38 : List (Fin 30) := [3,7,9,12,14,18,22]
private noncomputable def pos13 := box38 :: pos11
private noncomputable def neg13 := box38 :: neg8
private noncomputable def mask13 := fullMask 1 box38 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box38 ||| a) eq11
private noncomputable def box39 : List (Fin 30) := [2,6,10,14,19,28,29]
private noncomputable def box40 : List (Fin 30) := [2,6,9,18,23,26,28]
private noncomputable def box41 : List (Fin 30) := [2,6,8,20,23,25,29]
private noncomputable def box42 : List (Fin 30) := [2,6,8,17,22,26,29]
private noncomputable def box43 : List (Fin 30) := [2,7,8,16,21,27,29]
private noncomputable def box44 : List (Fin 30) := [1,8,10,15,21,28,29]
private noncomputable def leaf14 : SignCertificate.Tree 30 := .leaf [(90,box39),(30,box40),(390,box23),(270,box38),(30,box41),(30,box42),(30,box43),(30,box44)] [] 210
private theorem checked14 : leaf14.checkCount tally 6 475020 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 29 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=1017900) (steps:=5) leaf14 thresholdOK eq11 checked14
private theorem ok13 : SignCertificate.Excludes 29 6 pos11 neg8 := SignCertificate.splitExcludes box38 (by decide) region3 ok14
private theorem ok11 : SignCertificate.Excludes 29 6 pos9 neg8 := SignCertificate.splitExcludes box32 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 29 6 pos6 neg8 := SignCertificate.splitExcludes box24 (by decide) ok11 ok10
private theorem ok8 : SignCertificate.Excludes 29 6 pos6 seedNeg := SignCertificate.splitExcludes box23 (by decide) region33 ok9
private theorem ok6 : SignCertificate.Excludes 29 6 pos4 seedNeg := SignCertificate.splitExcludes box15 (by decide) ok8 ok7
private theorem ok4 : SignCertificate.Excludes 29 6 pos2 seedNeg := SignCertificate.splitExcludes box13 (by decide) ok6 ok5
private theorem ok2 : SignCertificate.Excludes 29 6 pos0 seedNeg := SignCertificate.splitExcludes box5 (by decide) ok4 ok3
private theorem ok0 : SignCertificate.Excludes 29 6 seedPos seedNeg := SignCertificate.splitExcludes box0 (by decide) ok2 ok1

theorem region34 : SignCertificate.Excludes 29 6 [] [] := ok0

end MMSConjecture.N30K7
