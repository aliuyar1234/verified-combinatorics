import MMSConjecture.BlockCertificate
import MMSConjecture.CertificateLiterals
import MMSConjecture.Certificates.N33K7.Part00004

namespace MMSConjecture.N33K7

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private noncomputable def seedPos : List (List (Fin 33)) := []
private noncomputable def seedNeg : List (List (Fin 33)) := []
private noncomputable def zeroMask : Nat := 0
private noncomputable def seedMask : Nat := unionDigits% 33 1 1 zeroMask
private theorem seedEq : fullUnion 1 seedPos = seedMask := by decide +kernel
private theorem thresholdOK : binom 32 6 ≤ 906192 := by decide +kernel
private noncomputable def tally := Packed.blockPopulation 1 2136024 5
private noncomputable def box0 : List (Fin 33) := [0,5,11,14,18,23,28]
private noncomputable def pos0 := box0 :: seedPos
private noncomputable def neg0 := box0 :: seedNeg
private noncomputable def mask0 := fullMask 1 box0 ||| seedMask
private theorem eq0 : fullUnion 1 pos0 = mask0 := congrArg (fun a => fullMask 1 box0 ||| a) seedEq
private noncomputable def box1 : List (Fin 33) := [3,7,10,15,21,27,32]
private noncomputable def box2 : List (Fin 33) := [3,7,9,17,22,27,32]
private noncomputable def box3 : List (Fin 33) := [3,4,10,20,30,31,32]
private noncomputable def box4 : List (Fin 33) := [3,4,17,20,24,27,32]
private noncomputable def box5 : List (Fin 33) := [4,7,9,19,24,26,31]
private noncomputable def box6 : List (Fin 33) := [4,7,9,18,22,27,31]
private noncomputable def box7 : List (Fin 33) := [4,9,10,16,25,26,30]
private noncomputable def box8 : List (Fin 33) := [4,9,10,20,21,26,30]
private noncomputable def leaf1 : SignCertificate.Tree 33 := .leaf [(99,box1),(66,box2),(693,box0),(33,box3),(33,box4),(33,box5),(33,box6),(33,box7),(66,box8)] [] 231
private theorem checked1 : leaf1.checkCount tally 6 906192 seedMask seedPos neg0 := by decide +kernel
private theorem ok1 : SignCertificate.Excludes 32 6 seedPos neg0 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf1 thresholdOK seedEq checked1
private noncomputable def box9 : List (Fin 33) := [0,3,6,11,18,25,31]
private noncomputable def pos2 := box9 :: pos0
private noncomputable def neg2 := box9 :: seedNeg
private noncomputable def mask2 := fullMask 1 box9 ||| mask0
private theorem eq2 : fullUnion 1 pos2 = mask2 := congrArg (fun a => fullMask 1 box9 ||| a) eq0
private noncomputable def box10 : List (Fin 33) := [2,10,14,16,22,28,30]
private noncomputable def box11 : List (Fin 33) := [5,9,16,20,23,24,28]
private noncomputable def box12 : List (Fin 33) := [2,9,14,19,21,27,30]
private noncomputable def box13 : List (Fin 33) := [7,13,16,19,21,23,28]
private noncomputable def box14 : List (Fin 33) := [5,8,12,16,21,27,29]
private noncomputable def box15 : List (Fin 33) := [5,8,13,15,22,27,29]
private noncomputable def box16 : List (Fin 33) := [7,10,14,16,20,24,29]
private noncomputable def box17 : List (Fin 33) := [8,10,14,17,22,24,28]
private noncomputable def box18 : List (Fin 33) := [2,9,13,17,23,27,30]
private noncomputable def box19 : List (Fin 33) := [5,10,15,18,22,23,29]
private noncomputable def box20 : List (Fin 33) := [5,11,14,16,21,24,29]
private noncomputable def box21 : List (Fin 33) := [2,9,15,17,21,28,30]
private noncomputable def leaf3 : SignCertificate.Tree 33 := .leaf [(462,box9),(33,box10),(33,box11),(66,box12),(33,box13),(33,box14),(33,box15),(33,box16),(99,box17),(99,box18),(66,box19),(66,box20),(33,box21)] [] 231
private theorem checked3 : leaf3.checkCount tally 6 906192 mask0 pos0 neg2 := by decide +kernel
private theorem ok3 : SignCertificate.Excludes 32 6 pos0 neg2 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf3 thresholdOK eq0 checked3
private noncomputable def box22 : List (Fin 33) := [0,8,13,15,21,24,28]
private noncomputable def pos4 := box22 :: pos2
private noncomputable def neg4 := box22 :: seedNeg
private noncomputable def mask4 := fullMask 1 box22 ||| mask2
private theorem eq4 : fullUnion 1 pos4 = mask4 := congrArg (fun a => fullMask 1 box22 ||| a) eq2
private noncomputable def box23 : List (Fin 33) := [1,3,7,16,22,25,29]
private noncomputable def pos5 := box23 :: pos2
private noncomputable def neg5 := box23 :: neg4
private noncomputable def mask5 := fullMask 1 box23 ||| mask2
private theorem eq5 : fullUnion 1 pos5 = mask5 := congrArg (fun a => fullMask 1 box23 ||| a) eq2
private noncomputable def box24 : List (Fin 33) := [5,6,12,14,20,27,32]
private noncomputable def box25 : List (Fin 33) := [4,6,11,17,19,27,32]
private noncomputable def box26 : List (Fin 33) := [5,10,11,17,19,23,32]
private noncomputable def box27 : List (Fin 33) := [4,9,12,14,20,26,31]
private noncomputable def box28 : List (Fin 33) := [6,10,12,14,20,26,30]
private noncomputable def box29 : List (Fin 33) := [2,10,12,18,20,27,31]
private noncomputable def box30 : List (Fin 33) := [5,10,12,18,19,23,31]
private noncomputable def box31 : List (Fin 33) := [4,9,11,14,19,30,31]
private noncomputable def box32 : List (Fin 33) := [2,10,14,17,20,26,31]
private noncomputable def box33 : List (Fin 33) := [6,9,11,14,18,29,31]
private noncomputable def leaf6 : SignCertificate.Tree 33 := .leaf [(231,box22),(66,box24),(99,box25),(363,box23),(66,box26),(33,box27),(33,box28),(66,box29),(33,box30),(33,box31),(33,box32),(33,box33)] [] 231
private theorem checked6 : leaf6.checkCount tally 6 906192 mask2 pos2 neg5 := by decide +kernel
private theorem ok6 : SignCertificate.Excludes 32 6 pos2 neg5 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf6 thresholdOK eq2 checked6
private noncomputable def box34 : List (Fin 33) := [3,5,7,10,12,19,32]
private noncomputable def pos7 := box34 :: pos5
private noncomputable def neg7 := box34 :: neg4
private noncomputable def mask7 := fullMask 1 box34 ||| mask5
private theorem eq7 : fullUnion 1 pos7 = mask7 := congrArg (fun a => fullMask 1 box34 ||| a) eq5
private noncomputable def box35 : List (Fin 33) := [2,6,15,20,26,27,30]
private noncomputable def box36 : List (Fin 33) := [2,6,16,17,23,27,31]
private noncomputable def box37 : List (Fin 33) := [3,4,17,22,26,28,31]
private noncomputable def box38 : List (Fin 33) := [3,10,11,18,20,27,30]
private noncomputable def box39 : List (Fin 33) := [4,6,11,18,23,27,30]
private noncomputable def box40 : List (Fin 33) := [2,9,13,19,20,26,31]
private noncomputable def box41 : List (Fin 33) := [2,8,11,19,23,26,31]
private noncomputable def box42 : List (Fin 33) := [2,6,15,18,25,26,31]
private noncomputable def box43 : List (Fin 33) := [3,4,15,20,26,30,31]
private noncomputable def leaf8 : SignCertificate.Tree 33 := .leaf [(165,box35),(231,box36),(1419,box22),(693,box34),(66,box37),(33,box38),(264,box39),(132,box40),(99,box41),(33,box42),(132,box43)] [] 693
private theorem checked8 : leaf8.checkCount tally 6 906192 mask5 pos5 neg7 := by decide +kernel
private theorem ok8 : SignCertificate.Excludes 32 6 pos5 neg7 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf8 thresholdOK eq5 checked8
private noncomputable def box44 : List (Fin 33) := [3,6,9,12,17,20,26]
private noncomputable def pos9 := box44 :: pos7
private noncomputable def neg9 := box44 :: neg4
private noncomputable def mask9 := fullMask 1 box44 ||| mask7
private theorem eq9 : fullUnion 1 pos9 = mask9 := congrArg (fun a => fullMask 1 box44 ||| a) eq7
private noncomputable def box45 : List (Fin 33) := [1,4,19,23,28,31,32]
private noncomputable def box46 : List (Fin 33) := [2,5,10,18,24,30,32]
private noncomputable def box47 : List (Fin 33) := [1,5,13,19,28,31,32]
private noncomputable def box48 : List (Fin 33) := [2,4,18,22,28,29,31]
private noncomputable def box49 : List (Fin 33) := [1,7,16,20,23,29,31]
private noncomputable def box50 : List (Fin 33) := [2,7,11,19,22,27,31]
private noncomputable def box51 : List (Fin 33) := [2,5,11,21,26,30,31]
private noncomputable def leaf10 : SignCertificate.Tree 33 := .leaf [(330,box22),(396,box44),(33,box45),(132,box46),(66,box47),(33,box48),(33,box49),(33,box50),(33,box51)] [] 231
private theorem checked10 : leaf10.checkCount tally 6 906192 mask7 pos7 neg9 := by decide +kernel
private theorem ok10 : SignCertificate.Excludes 32 6 pos7 neg9 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf10 thresholdOK eq7 checked10
private noncomputable def box52 : List (Fin 33) := [2,4,7,10,18,23,32]
private noncomputable def pos11 := box52 :: pos9
private noncomputable def neg11 := box52 :: neg4
private noncomputable def mask11 := fullMask 1 box52 ||| mask9
private theorem eq11 : fullUnion 1 pos11 = mask11 := congrArg (fun a => fullMask 1 box52 ||| a) eq9
private noncomputable def box53 : List (Fin 33) := [5,10,12,16,18,26,30]
private noncomputable def box54 : List (Fin 33) := [3,6,16,19,20,29,30]
private noncomputable def box55 : List (Fin 33) := [5,6,12,17,19,27,31]
private noncomputable def box56 : List (Fin 33) := [3,9,12,17,20,26,30]
private noncomputable def box57 : List (Fin 33) := [3,5,11,20,24,27,31]
private noncomputable def box58 : List (Fin 33) := [3,10,11,17,20,25,31]
private noncomputable def box59 : List (Fin 33) := [3,6,11,19,23,28,30]
private noncomputable def box60 : List (Fin 33) := [3,6,13,17,23,27,30]
private noncomputable def leaf12 : SignCertificate.Tree 33 := .leaf [(924,box22),(462,box52),(33,box53),(33,box54),(297,box55),(132,box56),(132,box57),(33,box58),(99,box59),(33,box60)] [] 462
private theorem checked12 : leaf12.checkCount tally 6 906192 mask9 pos9 neg11 := by decide +kernel
private theorem ok12 : SignCertificate.Excludes 32 6 pos9 neg11 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf12 thresholdOK eq9 checked12
private noncomputable def box61 : List (Fin 33) := [1,5,10,12,20,22,29]
private noncomputable def pos13 := box61 :: pos11
private noncomputable def neg13 := box61 :: neg4
private noncomputable def mask13 := fullMask 1 box61 ||| mask11
private theorem eq13 : fullUnion 1 pos13 = mask13 := congrArg (fun a => fullMask 1 box61 ||| a) eq11
private noncomputable def box62 : List (Fin 33) := [2,8,15,18,19,27,31]
private noncomputable def box63 : List (Fin 33) := [3,6,9,18,23,27,32]
private noncomputable def box64 : List (Fin 33) := [4,9,13,16,18,25,31]
private noncomputable def box65 : List (Fin 33) := [4,9,11,17,18,26,31]
private noncomputable def box66 : List (Fin 33) := [4,6,13,17,19,27,31]
private noncomputable def box67 : List (Fin 33) := [3,7,14,16,19,25,32]
private noncomputable def box68 : List (Fin 33) := [3,4,15,19,23,27,32]
private noncomputable def box69 : List (Fin 33) := [3,4,11,17,27,29,32]
private noncomputable def box70 : List (Fin 33) := [2,7,9,18,26,30,31]
private noncomputable def leaf14 : SignCertificate.Tree 33 := .leaf [(693,box22),(1188,box61),(33,box62),(231,box63),(99,box64),(165,box65),(231,box66),(264,box67),(165,box68),(33,box69),(165,box70)] [] 693
private theorem checked14 : leaf14.checkCount tally 6 906192 mask11 pos11 neg13 := by decide +kernel
private theorem ok14 : SignCertificate.Excludes 32 6 pos11 neg13 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf14 thresholdOK eq11 checked14
private noncomputable def box71 : List (Fin 33) := [1,4,10,16,19,25,29]
private noncomputable def pos15 := box71 :: pos13
private noncomputable def neg15 := box71 :: neg4
private noncomputable def mask15 : Nat := unionDigits% 33 1 1 seedMask [0,5,11,14,18,23,28] [0,3,6,11,18,25,31] [1,3,7,16,22,25,29] [3,5,7,10,12,19,32] [3,6,9,12,17,20,26] [2,4,7,10,18,23,32] [1,5,10,12,20,22,29] [1,4,10,16,19,25,29]
private theorem cached15 : fullMask 1 box71 ||| mask13 = mask15 := by decide +kernel
private theorem eq15 : fullUnion 1 pos15 = mask15 := (congrArg (fun a => fullMask 1 box71 ||| a) eq13).trans cached15
private noncomputable def box72 : List (Fin 33) := [6,7,9,14,22,29,31]
private noncomputable def box73 : List (Fin 33) := [6,8,9,14,23,27,31]
private noncomputable def box74 : List (Fin 33) := [3,7,14,18,21,23,32]
private noncomputable def box75 : List (Fin 33) := [3,7,12,14,21,26,32]
private noncomputable def box76 : List (Fin 33) := [4,7,11,18,22,23,32]
private noncomputable def box77 : List (Fin 33) := [5,7,9,17,18,30,32]
private noncomputable def box78 : List (Fin 33) := [3,8,12,17,22,23,32]
private noncomputable def leaf16 : SignCertificate.Tree 33 := .leaf [(528,box71),(231,box22),(33,box72),(66,box73),(33,box74),(99,box75),(33,box76),(33,box77),(33,box78)] [] 231
private theorem checked16 : leaf16.checkCount tally 6 906192 mask13 pos13 neg15 := by decide +kernel
private theorem ok16 : SignCertificate.Excludes 32 6 pos13 neg15 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf16 thresholdOK eq13 checked16
private noncomputable def box79 : List (Fin 33) := [2,3,6,11,18,27,32]
private noncomputable def pos17 := box79 :: pos15
private noncomputable def neg17 := box79 :: neg4
private noncomputable def mask17 := fullMask 1 box79 ||| mask15
private theorem eq17 : fullUnion 1 pos17 = mask17 := congrArg (fun a => fullMask 1 box79 ||| a) eq15
private noncomputable def box80 : List (Fin 33) := [5,7,10,17,22,26,30]
private noncomputable def box81 : List (Fin 33) := [3,10,17,19,20,23,30]
private noncomputable def box82 : List (Fin 33) := [4,6,10,17,20,29,31]
private noncomputable def box83 : List (Fin 33) := [4,5,12,19,20,30,31]
private noncomputable def box84 : List (Fin 33) := [4,5,15,17,22,26,31]
private noncomputable def box85 : List (Fin 33) := [4,7,9,18,22,26,31]
private noncomputable def box86 : List (Fin 33) := [4,7,12,19,20,25,30]
private noncomputable def box87 : List (Fin 33) := [5,10,12,15,19,23,31]
private noncomputable def leaf18 : SignCertificate.Tree 33 := .leaf [(1848,box22),(231,box80),(924,box79),(33,box81),(99,box82),(165,box83),(99,box84),(198,box85),(396,box86),(363,box87)] [] 924
private theorem checked18 : leaf18.checkCount tally 6 906192 mask15 pos15 neg17 := by decide +kernel
private theorem ok18 : SignCertificate.Excludes 32 6 pos15 neg17 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf18 thresholdOK eq15 checked18
private noncomputable def box88 : List (Fin 33) := [1,3,5,14,20,25,32]
private noncomputable def pos19 := box88 :: pos17
private noncomputable def neg19 := box88 :: neg4
private noncomputable def mask19 := fullMask 1 box88 ||| mask17
private theorem eq19 : fullUnion 1 pos19 = mask19 := congrArg (fun a => fullMask 1 box88 ||| a) eq17
private noncomputable def box89 : List (Fin 33) := [6,9,12,16,19,23,30]
private noncomputable def box90 : List (Fin 33) := [7,9,11,18,19,23,30]
private noncomputable def box91 : List (Fin 33) := [7,9,12,16,21,23,29]
private noncomputable def box92 : List (Fin 33) := [2,8,11,18,23,27,30]
private noncomputable def box93 : List (Fin 33) := [2,10,12,16,22,27,30]
private noncomputable def box94 : List (Fin 33) := [2,7,11,15,23,29,31]
private noncomputable def box95 : List (Fin 33) := [4,7,11,15,19,27,31]
private noncomputable def box96 : List (Fin 33) := [2,7,10,18,22,29,31]
private noncomputable def box97 : List (Fin 33) := [2,6,11,19,22,28,31]
private noncomputable def box98 : List (Fin 33) := [5,10,11,17,19,26,29]
private noncomputable def box99 : List (Fin 33) := [4,10,12,16,19,23,31]
private noncomputable def box100 : List (Fin 33) := [6,9,12,17,18,26,29]
private noncomputable def box101 : List (Fin 33) := [2,6,12,18,23,27,31]
private noncomputable def box102 : List (Fin 33) := [4,6,11,16,23,27,30]
private noncomputable def box103 : List (Fin 33) := [4,7,10,17,22,26,30]
private noncomputable def leaf20 : SignCertificate.Tree 33 := .leaf [(1320,box22),(1155,box88),(66,box89),(99,box90),(66,box91),(330,box92),(66,box93),(33,box94),(297,box95),(99,box96),(198,box97),(165,box98),(264,box99),(429,box100),(264,box101),(33,box102),(561,box103)] [] 1155
private theorem checked20 : leaf20.checkCount tally 6 906192 mask17 pos17 neg19 := by decide +kernel
private theorem ok20 : SignCertificate.Excludes 32 6 pos17 neg19 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf20 thresholdOK eq17 checked20
private noncomputable def box104 : List (Fin 33) := [2,5,7,11,18,26,31]
private noncomputable def pos21 := box104 :: pos19
private noncomputable def neg21 := box104 :: neg4
private noncomputable def mask21 := fullMask 1 box104 ||| mask19
private theorem eq21 : fullUnion 1 pos21 = mask21 := congrArg (fun a => fullMask 1 box104 ||| a) eq19
private noncomputable def box105 : List (Fin 33) := [3,4,13,17,23,29,32]
private noncomputable def box106 : List (Fin 33) := [3,4,12,19,23,28,32]
private noncomputable def box107 : List (Fin 33) := [4,10,13,18,20,23,29]
private noncomputable def box108 : List (Fin 33) := [2,6,16,19,22,27,30]
private noncomputable def leaf22 : SignCertificate.Tree 33 := .leaf [(462,box22),(396,box104),(33,box105),(33,box106),(99,box107),(66,box108)] [] 231
private theorem checked22 : leaf22.checkCount tally 6 906192 mask19 pos19 neg21 := by decide +kernel
private theorem ok22 : SignCertificate.Excludes 32 6 pos19 neg21 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf22 thresholdOK eq19 checked22
private noncomputable def box109 : List (Fin 33) := [0,8,11,16,22,25,27]
private noncomputable def pos23 := box109 :: pos21
private noncomputable def neg23 := box109 :: neg4
private noncomputable def mask23 := fullMask 1 box109 ||| mask21
private theorem eq23 : fullUnion 1 pos23 = mask23 := congrArg (fun a => fullMask 1 box109 ||| a) eq21
private noncomputable def box110 : List (Fin 33) := [1,7,11,16,17,20,25]
private noncomputable def pos24 := box110 :: pos21
private noncomputable def neg24 := box110 :: neg23
private noncomputable def mask24 := fullMask 1 box110 ||| mask21
private theorem eq24 : fullUnion 1 pos24 = mask24 := congrArg (fun a => fullMask 1 box110 ||| a) eq21
private noncomputable def box111 : List (Fin 33) := [3,5,10,22,25,27,31]
private noncomputable def box112 : List (Fin 33) := [3,6,10,14,27,30,31]
private noncomputable def box113 : List (Fin 33) := [4,6,10,14,23,29,31]
private noncomputable def box114 : List (Fin 33) := [3,5,13,14,23,29,32]
private noncomputable def box115 : List (Fin 33) := [2,5,14,19,26,29,30]
private noncomputable def box116 : List (Fin 33) := [2,4,12,19,23,30,32]
private noncomputable def box117 : List (Fin 33) := [3,5,10,18,24,29,31]
private noncomputable def box118 : List (Fin 33) := [3,5,9,17,24,29,32]
private noncomputable def box119 : List (Fin 33) := [3,6,12,19,21,27,30]
private noncomputable def box120 : List (Fin 33) := [4,6,9,15,23,27,32]
private noncomputable def box121 : List (Fin 33) := [4,5,9,19,22,28,32]
private noncomputable def box122 : List (Fin 33) := [2,5,9,20,24,30,32]
private noncomputable def leaf25 : SignCertificate.Tree 33 := .leaf [(33,box111),(33,box109),(198,box22),(330,box110),(66,box112),(99,box113),(33,box114),(33,box115),(66,box116),(33,box117),(33,box118),(33,box119),(33,box120),(33,box121),(33,box122)] [] 231
private theorem checked25 : leaf25.checkCount tally 6 906192 mask21 pos21 neg24 := by decide +kernel
private theorem ok25 : SignCertificate.Excludes 32 6 pos21 neg24 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf25 thresholdOK eq21 checked25
private noncomputable def box123 : List (Fin 33) := [2,3,6,18,20,29,30]
private noncomputable def pos26 := box123 :: pos24
private noncomputable def neg26 := box123 :: neg23
private noncomputable def mask26 := fullMask 1 box123 ||| mask24
private theorem eq26 : fullUnion 1 pos26 = mask26 := congrArg (fun a => fullMask 1 box123 ||| a) eq24
private noncomputable def box124 : List (Fin 33) := [5,7,9,15,23,26,31]
private noncomputable def box125 : List (Fin 33) := [4,10,12,14,17,26,32]
private noncomputable def box126 : List (Fin 33) := [5,7,11,14,19,25,32]
private noncomputable def box127 : List (Fin 33) := [5,10,13,14,19,22,32]
private noncomputable def box128 : List (Fin 33) := [5,7,13,14,19,24,32]
private noncomputable def box129 : List (Fin 33) := [5,8,12,15,19,23,31]
private noncomputable def box130 : List (Fin 33) := [5,7,13,17,18,23,32]
private noncomputable def box131 : List (Fin 33) := [4,7,10,17,23,24,31]
private noncomputable def leaf27 : SignCertificate.Tree 33 := .leaf [(33,box124),(165,box22),(297,box123),(297,box109),(99,box125),(33,box126),(33,box127),(33,box128),(33,box129),(33,box130),(33,box131)] [] 231
private theorem checked27 : leaf27.checkCount tally 6 906192 mask24 pos24 neg26 := by decide +kernel
private theorem ok27 : SignCertificate.Excludes 32 6 pos24 neg26 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf27 thresholdOK eq24 checked27
private noncomputable def box132 : List (Fin 33) := [1,3,9,14,19,28,31]
private noncomputable def pos28 := box132 :: pos26
private noncomputable def neg28 := box132 :: neg23
private noncomputable def mask28 := fullMask 1 box132 ||| mask26
private theorem eq28 : fullUnion 1 pos28 = mask28 := congrArg (fun a => fullMask 1 box132 ||| a) eq26
private noncomputable def box133 : List (Fin 33) := [5,7,12,15,18,24,32]
private noncomputable def box134 : List (Fin 33) := [5,7,12,18,20,23,30]
private noncomputable def box135 : List (Fin 33) := [2,6,13,16,22,26,32]
private noncomputable def box136 : List (Fin 33) := [2,6,12,17,22,26,32]
private noncomputable def box137 : List (Fin 33) := [4,6,13,17,20,23,32]
private noncomputable def box138 : List (Fin 33) := [4,6,13,18,22,23,31]
private noncomputable def box139 : List (Fin 33) := [5,6,12,16,24,26,29]
private noncomputable def box140 : List (Fin 33) := [4,6,15,17,21,24,30]
private noncomputable def box141 : List (Fin 33) := [3,7,13,18,21,26,29]
private noncomputable def box142 : List (Fin 33) := [5,7,10,16,21,26,30]
private noncomputable def box143 : List (Fin 33) := [4,6,12,18,20,26,30]
private noncomputable def leaf29 : SignCertificate.Tree 33 := .leaf [(99,box22),(297,box132),(231,box109),(33,box133),(99,box134),(33,box135),(33,box136),(33,box137),(33,box138),(33,box139),(33,box140),(33,box141),(66,box142),(33,box143)] [] 231
private theorem checked29 : leaf29.checkCount tally 6 906192 mask26 pos26 neg28 := by decide +kernel
private theorem ok29 : SignCertificate.Excludes 32 6 pos26 neg28 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf29 thresholdOK eq26 checked29
private noncomputable def box144 : List (Fin 33) := [0,8,12,17,18,26,28]
private noncomputable def pos30 := box144 :: pos28
private noncomputable def neg30 := box144 :: neg23
private noncomputable def mask30 := fullMask 1 box144 ||| mask28
private theorem eq30 : fullUnion 1 pos30 = mask30 := congrArg (fun a => fullMask 1 box144 ||| a) eq28
private noncomputable def box145 : List (Fin 33) := [3,5,7,17,20,23,30]
private noncomputable def pos31 := box145 :: pos28
private noncomputable def neg31 := box145 :: neg30
private noncomputable def mask31 := fullMask 1 box145 ||| mask28
private theorem eq31 : fullUnion 1 pos31 = mask31 := congrArg (fun a => fullMask 1 box145 ||| a) eq28
private noncomputable def box146 : List (Fin 33) := [2,6,13,14,25,27,32]
private noncomputable def box147 : List (Fin 33) := [3,10,12,14,19,26,31]
private noncomputable def box148 : List (Fin 33) := [4,6,10,14,19,31,32]
private noncomputable def box149 : List (Fin 33) := [2,6,10,18,25,28,31]
private noncomputable def box150 : List (Fin 33) := [2,4,12,17,26,29,32]
private noncomputable def box151 : List (Fin 33) := [2,6,12,16,22,29,31]
private noncomputable def leaf32 : SignCertificate.Tree 33 := .leaf [(231,box145),(99,box144),(231,box22),(198,box109),(33,box146),(33,box147),(132,box148),(33,box149),(66,box150),(33,box151)] [] 231
private theorem checked32 : leaf32.checkCount tally 6 906192 mask28 pos28 neg31 := by decide +kernel
private theorem ok32 : SignCertificate.Excludes 32 6 pos28 neg31 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf32 thresholdOK eq28 checked32
private noncomputable def box152 : List (Fin 33) := [2,3,6,10,24,30,32]
private noncomputable def pos33 := box152 :: pos31
private noncomputable def neg33 := box152 :: neg30
private noncomputable def mask33 : Nat := unionDigits% 33 1 1 mask15 [2,3,6,11,18,27,32] [1,3,5,14,20,25,32] [2,5,7,11,18,26,31] [1,7,11,16,17,20,25] [2,3,6,18,20,29,30] [1,3,9,14,19,28,31] [3,5,7,17,20,23,30] [2,3,6,10,24,30,32]
private theorem cached33 : fullMask 1 box152 ||| mask31 = mask33 := by decide +kernel
private theorem eq33 : fullUnion 1 pos33 = mask33 := (congrArg (fun a => fullMask 1 box152 ||| a) eq31).trans cached33
private noncomputable def box153 : List (Fin 33) := [4,5,11,18,23,26,31]
private noncomputable def box154 : List (Fin 33) := [5,9,11,14,19,22,32]
private noncomputable def box155 : List (Fin 33) := [2,12,15,19,20,23,30]
private noncomputable def box156 : List (Fin 33) := [3,9,13,16,19,23,31]
private noncomputable def box157 : List (Fin 33) := [4,7,15,19,20,23,29]
private noncomputable def box158 : List (Fin 33) := [5,12,14,17,20,22,27]
private noncomputable def box159 : List (Fin 33) := [4,10,14,16,20,22,29]
private noncomputable def box160 : List (Fin 33) := [5,9,13,16,19,22,29]
private noncomputable def box161 : List (Fin 33) := [3,5,11,17,22,29,31]
private noncomputable def box162 : List (Fin 33) := [4,5,13,18,20,27,31]
private noncomputable def box163 : List (Fin 33) := [6,7,13,14,20,23,31]
private noncomputable def box164 : List (Fin 33) := [4,7,11,14,20,26,31]
private noncomputable def box165 : List (Fin 33) := [4,7,14,16,21,22,31]
private noncomputable def box166 : List (Fin 33) := [5,7,13,14,21,23,31]
private noncomputable def box167 : List (Fin 33) := [5,10,15,17,19,21,29]
private noncomputable def box168 : List (Fin 33) := [5,6,11,18,20,23,32]
private noncomputable def leaf34 : SignCertificate.Tree 33 := .leaf [(66,box153),(66,box154),(1980,box22),(2970,box109),(4290,box144),(4356,box152),(264,box155),(231,box156),(1881,box157),(99,box158),(363,box159),(528,box160),(33,box161),(1551,box162),(66,box163),(198,box164),(561,box165),(1914,box166),(165,box167),(198,box168)] [] 4620
private theorem checked34 : leaf34.checkCount tally 6 906192 mask31 pos31 neg33 := by decide +kernel
private theorem ok34 : SignCertificate.Excludes 32 6 pos31 neg33 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf34 thresholdOK eq31 checked34
private noncomputable def box169 : List (Fin 33) := [2,6,10,15,18,22,29]
private noncomputable def pos35 := box169 :: pos33
private noncomputable def neg35 := box169 :: neg30
private noncomputable def mask35 := fullMask 1 box169 ||| mask33
private theorem eq35 : fullUnion 1 pos35 = mask35 := congrArg (fun a => fullMask 1 box169 ||| a) eq33
private noncomputable def box170 : List (Fin 33) := [1,7,9,17,25,30,32]
private noncomputable def box171 : List (Fin 33) := [3,4,11,19,27,28,31]
private noncomputable def box172 : List (Fin 33) := [3,7,12,14,20,26,31]
private noncomputable def box173 : List (Fin 33) := [4,5,9,14,24,30,32]
private noncomputable def box174 : List (Fin 33) := [1,5,12,21,24,27,32]
private noncomputable def box175 : List (Fin 33) := [1,4,12,21,25,29,32]
private noncomputable def box176 : List (Fin 33) := [1,4,13,20,23,31,32]
private noncomputable def box177 : List (Fin 33) := [3,5,12,18,21,27,31]
private noncomputable def box178 : List (Fin 33) := [4,5,13,18,20,26,31]
private noncomputable def box179 : List (Fin 33) := [4,5,14,16,20,27,31]
private noncomputable def box180 : List (Fin 33) := [3,5,14,19,21,25,31]
private noncomputable def box181 : List (Fin 33) := [4,7,9,14,19,28,32]
private noncomputable def leaf36 : SignCertificate.Tree 33 := .leaf [(66,box170),(627,box169),(165,box144),(264,box109),(231,box22),(33,box171),(198,box172),(165,box173),(99,box174),(66,box175),(33,box176),(33,box177),(99,box178),(33,box179),(33,box180),(33,box181)] [] 462
private theorem checked36 : leaf36.checkCount tally 6 906192 mask33 pos33 neg35 := by decide +kernel
private theorem ok36 : SignCertificate.Excludes 32 6 pos33 neg35 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf36 thresholdOK eq33 checked36
private noncomputable def box182 : List (Fin 33) := [1,6,9,14,20,25,30]
private noncomputable def pos37 := box182 :: pos35
private noncomputable def neg37 := box182 :: neg30
private noncomputable def mask37 := fullMask 1 box182 ||| mask35
private theorem eq37 : fullUnion 1 pos37 = mask37 := congrArg (fun a => fullMask 1 box182 ||| a) eq35
private noncomputable def box183 : List (Fin 33) := [2,4,15,19,21,27,32]
private noncomputable def box184 : List (Fin 33) := [3,4,12,17,22,27,32]
private noncomputable def box185 : List (Fin 33) := [5,7,14,17,19,23,29]
private noncomputable def box186 : List (Fin 33) := [4,7,11,18,19,22,32]
private noncomputable def box187 : List (Fin 33) := [4,7,11,16,19,24,31]
private noncomputable def box188 : List (Fin 33) := [2,5,13,18,22,27,31]
private noncomputable def box189 : List (Fin 33) := [3,5,11,17,22,27,31]
private noncomputable def box190 : List (Fin 33) := [2,5,11,15,23,29,32]
private noncomputable def box191 : List (Fin 33) := [4,5,12,19,22,28,29]
private noncomputable def box192 : List (Fin 33) := [4,7,12,16,19,26,29]
private noncomputable def box193 : List (Fin 33) := [3,9,13,16,22,23,29]
private noncomputable def box194 : List (Fin 33) := [3,5,10,18,22,26,32]
private noncomputable def leaf38 : SignCertificate.Tree 33 := .leaf [(363,box22),(627,box182),(231,box144),(33,box183),(132,box184),(33,box185),(99,box186),(99,box187),(33,box188),(165,box189),(99,box190),(33,box191),(66,box192),(66,box193),(99,box194)] [] 462
private theorem checked38 : leaf38.checkCount tally 6 906192 mask35 pos35 neg37 := by decide +kernel
private theorem ok38 : SignCertificate.Excludes 32 6 pos35 neg37 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf38 thresholdOK eq35 checked38
private noncomputable def box195 : List (Fin 33) := [1,3,10,19,22,25,30]
private noncomputable def pos39 := box195 :: pos37
private noncomputable def neg39 := box195 :: neg30
private noncomputable def mask39 := fullMask 1 box195 ||| mask37
private theorem eq39 : fullUnion 1 pos39 = mask39 := congrArg (fun a => fullMask 1 box195 ||| a) eq37
private noncomputable def box196 : List (Fin 33) := [4,7,9,14,19,27,32]
private noncomputable def box197 : List (Fin 33) := [2,7,11,14,21,27,32]
private noncomputable def box198 : List (Fin 33) := [4,7,11,15,16,27,32]
private noncomputable def box199 : List (Fin 33) := [4,7,13,14,18,23,32]
private noncomputable def box200 : List (Fin 33) := [2,6,13,15,20,27,32]
private noncomputable def box201 : List (Fin 33) := [2,6,13,16,20,26,32]
private noncomputable def box202 : List (Fin 33) := [5,7,12,16,20,23,29]
private noncomputable def box203 : List (Fin 33) := [4,7,11,15,21,23,31]
private noncomputable def box204 : List (Fin 33) := [5,7,9,16,23,27,29]
private noncomputable def box205 : List (Fin 33) := [5,6,13,16,17,27,31]
private noncomputable def box206 : List (Fin 33) := [5,7,11,14,19,24,31]
private noncomputable def box207 : List (Fin 33) := [4,6,13,16,19,24,31]
private noncomputable def box208 : List (Fin 33) := [6,9,11,14,18,24,29]
private noncomputable def box209 : List (Fin 33) := [4,6,12,14,19,27,31]
private noncomputable def box210 : List (Fin 33) := [4,6,12,15,18,27,31]
private noncomputable def box211 : List (Fin 33) := [4,6,9,14,20,29,32]
private noncomputable def box212 : List (Fin 33) := [2,6,13,17,21,26,31]
private noncomputable def box213 : List (Fin 33) := [2,5,11,16,23,27,32]
private noncomputable def leaf40 : SignCertificate.Tree 33 := .leaf [(1584,box144),(2079,box195),(165,box196),(33,box197),(66,box198),(165,box199),(66,box200),(231,box201),(165,box202),(561,box203),(1221,box22),(429,box204),(231,box205),(495,box206),(198,box207),(165,box208),(165,box209),(165,box210),(594,box211),(264,box212),(759,box213)] [] 2079
private theorem checked40 : leaf40.checkCount tally 6 906192 mask37 pos37 neg39 := by decide +kernel
private theorem ok40 : SignCertificate.Excludes 32 6 pos37 neg39 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf40 thresholdOK eq37 checked40
private noncomputable def box214 : List (Fin 33) := [5,7,9,12,15,20,29]
private noncomputable def pos41 := box214 :: pos39
private noncomputable def neg41 := box214 :: neg30
private noncomputable def mask41 := fullMask 1 box214 ||| mask39
private theorem eq41 : fullUnion 1 pos41 = mask41 := congrArg (fun a => fullMask 1 box214 ||| a) eq39
private noncomputable def box215 : List (Fin 33) := [1,6,12,18,23,28,31]
private noncomputable def box216 : List (Fin 33) := [1,4,13,17,23,30,32]
private noncomputable def box217 : List (Fin 33) := [2,3,14,18,23,31,32]
private noncomputable def box218 : List (Fin 33) := [2,6,14,19,21,23,32]
private noncomputable def box219 : List (Fin 33) := [3,4,10,18,26,29,31]
private noncomputable def box220 : List (Fin 33) := [2,4,10,19,24,28,32]
private noncomputable def box221 : List (Fin 33) := [3,6,13,19,21,24,30]
private noncomputable def box222 : List (Fin 33) := [3,5,14,18,21,26,30]
private noncomputable def box223 : List (Fin 33) := [3,6,14,18,19,26,30]
private noncomputable def box224 : List (Fin 33) := [2,4,14,21,22,27,31]
private noncomputable def box225 : List (Fin 33) := [2,5,12,18,23,26,31]
private noncomputable def box226 : List (Fin 33) := [2,4,14,19,22,28,31]
private noncomputable def box227 : List (Fin 33) := [2,6,11,17,21,26,32]
private noncomputable def box228 : List (Fin 33) := [1,6,11,19,24,26,32]
private noncomputable def box229 : List (Fin 33) := [1,4,13,19,26,30,31]
private noncomputable def box230 : List (Fin 33) := [1,6,13,18,25,26,31]
private noncomputable def box231 : List (Fin 33) := [2,7,11,19,21,25,31]
private noncomputable def box232 : List (Fin 33) := [2,6,15,18,21,26,30]
private noncomputable def box233 : List (Fin 33) := [2,4,15,20,23,26,31]
private noncomputable def box234 : List (Fin 33) := [3,6,10,20,23,26,30]
private noncomputable def box235 : List (Fin 33) := [3,6,10,16,23,26,31]
private noncomputable def leaf42 : SignCertificate.Tree 33 := .leaf [(528,box215),(3003,box216),(7986,box109),(4884,box22),(8679,box214),(2244,box217),(99,box218),(330,box219),(2970,box220),(1089,box221),(198,box222),(2970,box223),(1023,box224),(132,box225),(627,box226),(627,box227),(66,box228),(858,box229),(693,box230),(330,box231),(759,box232),(198,box233),(132,box234),(2046,box235)] [] 9009
private theorem checked42 : leaf42.checkCount tally 6 906192 mask39 pos39 neg41 := by decide +kernel
private theorem ok42 : SignCertificate.Excludes 32 6 pos39 neg41 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf42 thresholdOK eq39 checked42
private noncomputable def box236 : List (Fin 33) := [1,3,13,17,22,24,31]
private noncomputable def pos43 := box236 :: pos41
private noncomputable def neg43 := box236 :: neg30
private noncomputable def mask43 := fullMask 1 box236 ||| mask41
private theorem eq43 : fullUnion 1 pos43 = mask43 := congrArg (fun a => fullMask 1 box236 ||| a) eq41
private noncomputable def box237 : List (Fin 33) := [2,7,9,17,20,27,32]
private noncomputable def box238 : List (Fin 33) := [2,7,9,15,21,27,32]
private noncomputable def box239 : List (Fin 33) := [3,5,11,15,20,26,32]
private noncomputable def box240 : List (Fin 33) := [1,5,16,19,23,27,30]
private noncomputable def box241 : List (Fin 33) := [5,6,10,17,21,25,30]
private noncomputable def box242 : List (Fin 33) := [5,7,11,16,21,23,29]
private noncomputable def box243 : List (Fin 33) := [4,9,11,14,19,23,30]
private noncomputable def box244 : List (Fin 33) := [2,5,12,15,20,28,32]
private noncomputable def box245 : List (Fin 33) := [2,6,10,15,20,29,32]
private noncomputable def box246 : List (Fin 33) := [4,7,9,14,20,27,31]
private noncomputable def box247 : List (Fin 33) := [5,7,10,14,21,25,30]
private noncomputable def box248 : List (Fin 33) := [2,5,9,19,22,27,32]
private noncomputable def box249 : List (Fin 33) := [5,6,9,18,22,28,29]
private noncomputable def box250 : List (Fin 33) := [4,6,10,15,23,28,29]
private noncomputable def box251 : List (Fin 33) := [4,5,9,19,24,27,30]
private noncomputable def box252 : List (Fin 33) := [4,6,12,16,20,26,29]
private noncomputable def box253 : List (Fin 33) := [2,5,16,19,21,28,29]
private noncomputable def box254 : List (Fin 33) := [4,6,14,15,19,27,29]
private noncomputable def box255 : List (Fin 33) := [4,6,9,16,19,29,31]
private noncomputable def box256 : List (Fin 33) := [2,5,13,19,21,27,30]
private noncomputable def box257 : List (Fin 33) := [5,9,10,15,20,25,28]
private noncomputable def box258 : List (Fin 33) := [5,7,11,14,19,25,30]
private noncomputable def box259 : List (Fin 33) := [2,5,11,16,20,28,32]
private noncomputable def box260 : List (Fin 33) := [4,7,9,15,19,25,32]
private noncomputable def box261 : List (Fin 33) := [4,7,14,16,20,23,28]
private noncomputable def box262 : List (Fin 33) := [4,6,11,16,20,28,29]
private noncomputable def leaf44 : SignCertificate.Tree 33 := .leaf [(33,box237),(35343,box238),(1848,box239),(1848,box240),(55968,box144),(4785,box241),(87087,box236),(3729,box242),(33297,box243),(32967,box109),(1848,box244),(31845,box245),(528,box246),(42174,box247),(7656,box248),(3036,box249),(5313,box250),(1848,box251),(31119,box252),(1056,box253),(6864,box254),(1320,box255),(1848,box256),(4818,box257),(3135,box258),(9306,box259),(1056,box260),(2937,box261),(4653,box262)] [] 88935
private theorem checked44 : leaf44.checkCount tally 6 906192 mask41 pos41 neg43 := by decide +kernel
private theorem ok44 : SignCertificate.Excludes 32 6 pos41 neg43 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf44 thresholdOK eq41 checked44
private noncomputable def box263 : List (Fin 33) := [2,4,13,14,19,29,32]
private noncomputable def pos45 := box263 :: pos43
private noncomputable def neg45 := box263 :: neg30
private noncomputable def mask45 := fullMask 1 box263 ||| mask43
private theorem eq45 : fullUnion 1 pos45 = mask45 := congrArg (fun a => fullMask 1 box263 ||| a) eq43
private noncomputable def box264 : List (Fin 33) := [4,6,12,15,20,24,30]
private noncomputable def box265 : List (Fin 33) := [3,7,9,18,20,25,31]
private noncomputable def box266 : List (Fin 33) := [3,5,10,18,21,26,31]
private noncomputable def box267 : List (Fin 33) := [3,7,12,14,20,26,29]
private noncomputable def box268 : List (Fin 33) := [4,6,10,13,20,24,32]
private noncomputable def box269 : List (Fin 33) := [1,5,12,17,20,29,32]
private noncomputable def box270 : List (Fin 33) := [2,5,7,18,23,30,32]
private noncomputable def box271 : List (Fin 33) := [2,5,10,19,22,27,31]
private noncomputable def box272 : List (Fin 33) := [3,6,15,17,20,23,30]
private noncomputable def box273 : List (Fin 33) := [2,5,11,17,23,26,31]
private noncomputable def box274 : List (Fin 33) := [3,6,10,14,19,29,31]
private noncomputable def box275 : List (Fin 33) := [4,7,14,17,21,23,26]
private noncomputable def box276 : List (Fin 33) := [4,7,10,16,21,23,30]
private noncomputable def leaf46 : SignCertificate.Tree 33 := .leaf [(66,box263),(132,box22),(198,box109),(99,box144),(66,box264),(33,box265),(33,box266),(33,box267),(33,box268),(33,box269),(99,box270),(33,box271),(33,box272),(33,box273),(99,box274),(33,box275),(33,box276)] [] 231
private theorem checked46 : leaf46.checkCount tally 6 906192 mask43 pos43 neg45 := by decide +kernel
private theorem ok46 : SignCertificate.Excludes 32 6 pos43 neg45 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf46 thresholdOK eq43 checked46
private noncomputable def box277 : List (Fin 33) := [1,8,9,13,23,25,31]
private noncomputable def box278 : List (Fin 33) := [1,7,15,16,23,24,26]
private noncomputable def box279 : List (Fin 33) := [1,7,14,18,20,22,28]
private noncomputable def box280 : List (Fin 33) := [2,4,6,20,23,29,31]
private noncomputable def box281 : List (Fin 33) := [2,4,5,18,26,28,32]
private noncomputable def box282 : List (Fin 33) := [1,5,6,17,25,30,31]
private noncomputable def box283 : List (Fin 33) := [0,7,8,15,24,29,31]
private noncomputable def box284 : List (Fin 33) := [0,7,8,18,21,27,32]
private noncomputable def box285 : List (Fin 33) := [6,10,13,14,16,17,27]
private noncomputable def box286 : List (Fin 33) := [5,9,11,14,17,19,25]
private noncomputable def box287 : List (Fin 33) := [4,10,13,14,18,19,24]
private noncomputable def box288 : List (Fin 33) := [6,8,11,13,18,19,26]
private noncomputable def box289 : List (Fin 33) := [2,3,12,20,22,28,30]
private noncomputable def leaf47 : SignCertificate.Tree 33 := .leaf [(66,box277),(99,box278),(33,box279),(33,box280),(99,box281),(33,box282),(99,box283),(132,box284),(99,box285),(132,box286),(33,box287),(33,box288),(198,box289)] [] 231
private theorem checked47 : leaf47.checkCount tally 6 906192 mask45 pos45 neg30 := by decide +kernel
private theorem ok47 : SignCertificate.Excludes 32 6 pos45 neg30 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf47 thresholdOK eq45 checked47
private theorem ok45 : SignCertificate.Excludes 32 6 pos43 neg30 := SignCertificate.splitExcludes box263 (by decide) ok47 ok46
private theorem ok43 : SignCertificate.Excludes 32 6 pos41 neg30 := SignCertificate.splitExcludes box236 (by decide) ok45 ok44
private theorem ok41 : SignCertificate.Excludes 32 6 pos39 neg30 := SignCertificate.splitExcludes box214 (by decide) ok43 ok42
private theorem ok39 : SignCertificate.Excludes 32 6 pos37 neg30 := SignCertificate.splitExcludes box195 (by decide) ok41 ok40
private theorem ok37 : SignCertificate.Excludes 32 6 pos35 neg30 := SignCertificate.splitExcludes box182 (by decide) ok39 ok38
private theorem ok35 : SignCertificate.Excludes 32 6 pos33 neg30 := SignCertificate.splitExcludes box169 (by decide) ok37 ok36
private theorem ok33 : SignCertificate.Excludes 32 6 pos31 neg30 := SignCertificate.splitExcludes box152 (by decide) ok35 ok34
private theorem ok31 : SignCertificate.Excludes 32 6 pos28 neg30 := SignCertificate.splitExcludes box145 (by decide) ok33 ok32
private noncomputable def box290 : List (Fin 33) := [3,4,11,12,17,22,29]
private noncomputable def pos48 := box290 :: pos30
private noncomputable def neg48 := box290 :: neg23
private noncomputable def mask48 : Nat := unionDigits% 33 1 1 mask15 [2,3,6,11,18,27,32] [1,3,5,14,20,25,32] [2,5,7,11,18,26,31] [1,7,11,16,17,20,25] [2,3,6,18,20,29,30] [1,3,9,14,19,28,31] [0,8,12,17,18,26,28] [3,4,11,12,17,22,29]
private theorem cached48 : fullMask 1 box290 ||| mask30 = mask48 := by decide +kernel
private theorem eq48 : fullUnion 1 pos48 = mask48 := (congrArg (fun a => fullMask 1 box290 ||| a) eq30).trans cached48
private noncomputable def box291 : List (Fin 33) := [5,7,10,16,20,25,30]
private noncomputable def box292 : List (Fin 33) := [1,7,9,17,26,31,32]
private noncomputable def box293 : List (Fin 33) := [2,6,10,17,24,26,32]
private noncomputable def box294 : List (Fin 33) := [5,6,10,17,19,27,31]
private noncomputable def box295 : List (Fin 33) := [1,6,10,19,26,28,32]
private noncomputable def box296 : List (Fin 33) := [2,7,14,19,20,25,31]
private noncomputable def box297 : List (Fin 33) := [2,6,9,18,25,29,31]
private noncomputable def box298 : List (Fin 33) := [2,7,9,18,22,27,32]
private noncomputable def leaf49 : SignCertificate.Tree 33 := .leaf [(33,box291),(297,box290),(231,box22),(99,box109),(33,box292),(33,box293),(66,box294),(99,box295),(99,box296),(33,box297),(66,box298)] [] 231
private theorem checked49 : leaf49.checkCount tally 6 906192 mask30 pos30 neg48 := by decide +kernel
private theorem ok49 : SignCertificate.Excludes 32 6 pos30 neg48 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf49 thresholdOK eq30 checked49
private noncomputable def box299 : List (Fin 33) := [4,6,9,14,15,19,29]
private noncomputable def pos50 := box299 :: pos48
private noncomputable def neg50 := box299 :: neg23
private noncomputable def mask50 := fullMask 1 box299 ||| mask48
private theorem eq50 : fullUnion 1 pos50 = mask50 := congrArg (fun a => fullMask 1 box299 ||| a) eq48
private noncomputable def box300 : List (Fin 33) := [3,5,12,19,24,26,30]
private noncomputable def box301 : List (Fin 33) := [2,5,9,18,23,30,32]
private noncomputable def box302 : List (Fin 33) := [2,7,10,17,23,25,32]
private noncomputable def box303 : List (Fin 33) := [2,7,11,17,20,30,31]
private noncomputable def box304 : List (Fin 33) := [1,7,12,18,23,26,32]
private noncomputable def box305 : List (Fin 33) := [2,7,12,16,20,26,32]
private noncomputable def box306 : List (Fin 33) := [1,3,17,21,27,30,32]
private noncomputable def box307 : List (Fin 33) := [3,5,12,17,21,28,31]
private noncomputable def box308 : List (Fin 33) := [3,5,10,18,23,28,31]
private noncomputable def box309 : List (Fin 33) := [2,5,10,21,23,30,31]
private noncomputable def box310 : List (Fin 33) := [2,3,13,19,26,31,32]
private noncomputable def box311 : List (Fin 33) := [2,5,12,19,22,28,31]
private noncomputable def box312 : List (Fin 33) := [2,5,13,18,25,26,31]
private noncomputable def box313 : List (Fin 33) := [3,7,13,18,20,24,30]
private noncomputable def leaf51 : SignCertificate.Tree 33 := .leaf [(462,box299),(264,box22),(396,box109),(99,box300),(33,box301),(33,box302),(66,box303),(198,box304),(66,box305),(66,box306),(33,box307),(99,box308),(99,box309),(66,box310),(66,box311),(33,box312),(99,box313)] [] 462
private theorem checked51 : leaf51.checkCount tally 6 906192 mask48 pos48 neg50 := by decide +kernel
private theorem ok51 : SignCertificate.Excludes 32 6 pos48 neg50 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf51 thresholdOK eq48 checked51
private noncomputable def box314 : List (Fin 33) := [3,5,10,12,17,25,30]
private noncomputable def pos52 := box314 :: pos50
private noncomputable def neg52 := box314 :: neg23
private noncomputable def mask52 := fullMask 1 box314 ||| mask50
private theorem eq52 : fullUnion 1 pos52 = mask52 := congrArg (fun a => fullMask 1 box314 ||| a) eq50
private noncomputable def box315 : List (Fin 33) := [4,6,7,20,22,29,32]
private noncomputable def box316 : List (Fin 33) := [2,7,14,17,22,27,29]
private noncomputable def box317 : List (Fin 33) := [2,7,16,19,21,26,29]
private noncomputable def box318 : List (Fin 33) := [2,4,14,17,22,28,32]
private noncomputable def box319 : List (Fin 33) := [2,7,14,19,22,23,31]
private noncomputable def box320 : List (Fin 33) := [1,4,14,19,23,29,32]
private noncomputable def box321 : List (Fin 33) := [2,6,15,18,20,26,31]
private noncomputable def box322 : List (Fin 33) := [2,7,11,16,19,28,32]
private noncomputable def box323 : List (Fin 33) := [2,6,11,18,20,27,32]
private noncomputable def box324 : List (Fin 33) := [1,7,14,18,20,27,32]
private noncomputable def box325 : List (Fin 33) := [2,9,13,16,20,23,32]
private noncomputable def box326 : List (Fin 33) := [4,9,14,16,18,21,32]
private noncomputable def box327 : List (Fin 33) := [2,6,9,17,23,27,32]
private noncomputable def box328 : List (Fin 33) := [4,7,17,18,19,24,29]
private noncomputable def box329 : List (Fin 33) := [4,7,13,16,19,27,29]
private noncomputable def box330 : List (Fin 33) := [2,6,9,19,23,29,31]
private noncomputable def box331 : List (Fin 33) := [2,7,9,16,21,29,32]
private noncomputable def box332 : List (Fin 33) := [4,7,11,17,20,23,31]
private noncomputable def leaf53 : SignCertificate.Tree 33 := .leaf [(1551,box315),(8415,box314),(4092,box109),(6699,box22),(561,box316),(132,box317),(165,box318),(792,box319),(1881,box320),(1683,box321),(297,box322),(231,box323),(1650,box324),(759,box325),(231,box326),(297,box327),(462,box328),(330,box329),(2145,box330),(99,box331),(1287,box332)] [] 7161
private theorem checked53 : leaf53.checkCount tally 6 906192 mask50 pos50 neg52 := by decide +kernel
private theorem ok53 : SignCertificate.Excludes 32 6 pos50 neg52 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf53 thresholdOK eq50 checked53
private noncomputable def box333 : List (Fin 33) := [1,4,7,14,21,26,32]
private noncomputable def pos54 := box333 :: pos52
private noncomputable def neg54 := box333 :: neg23
private noncomputable def mask54 := fullMask 1 box333 ||| mask52
private theorem eq54 : fullUnion 1 pos54 = mask54 := congrArg (fun a => fullMask 1 box333 ||| a) eq52
private noncomputable def box334 : List (Fin 33) := [2,6,13,18,19,30,31]
private noncomputable def box335 : List (Fin 33) := [2,5,10,19,24,28,31]
private noncomputable def box336 : List (Fin 33) := [3,9,12,17,20,24,29]
private noncomputable def box337 : List (Fin 33) := [3,6,11,15,20,29,31]
private noncomputable def box338 : List (Fin 33) := [5,9,10,15,18,27,30]
private noncomputable def box339 : List (Fin 33) := [5,10,12,16,18,23,29]
private noncomputable def box340 : List (Fin 33) := [3,9,13,17,19,23,30]
private noncomputable def box341 : List (Fin 33) := [5,10,11,16,19,23,29]
private noncomputable def box342 : List (Fin 33) := [3,10,15,17,19,23,29]
private noncomputable def box343 : List (Fin 33) := [2,6,12,18,20,28,31]
private noncomputable def box344 : List (Fin 33) := [3,6,12,17,22,25,30]
private noncomputable def box345 : List (Fin 33) := [5,6,13,16,20,25,30]
private noncomputable def leaf55 : SignCertificate.Tree 33 := .leaf [(231,box333),(165,box109),(99,box22),(33,box334),(66,box335),(66,box336),(33,box337),(66,box338),(33,box339),(66,box340),(33,box341),(33,box342),(99,box343),(33,box344),(33,box345)] [] 231
private theorem checked55 : leaf55.checkCount tally 6 906192 mask52 pos52 neg54 := by decide +kernel
private theorem ok55 : SignCertificate.Excludes 32 6 pos52 neg54 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf55 thresholdOK eq52 checked55
private noncomputable def box346 : List (Fin 33) := [1,5,13,17,20,23,28]
private noncomputable def pos56 := box346 :: pos54
private noncomputable def neg56 := box346 :: neg23
private noncomputable def mask56 := fullMask 1 box346 ||| mask54
private theorem eq56 : fullUnion 1 pos56 = mask56 := congrArg (fun a => fullMask 1 box346 ||| a) eq54
private noncomputable def box347 : List (Fin 33) := [3,7,12,15,19,26,31]
private noncomputable def box348 : List (Fin 33) := [4,7,9,15,21,26,31]
private noncomputable def box349 : List (Fin 33) := [2,6,9,14,23,30,32]
private noncomputable def box350 : List (Fin 33) := [2,7,10,15,19,30,32]
private noncomputable def box351 : List (Fin 33) := [2,4,10,18,24,29,32]
private noncomputable def box352 : List (Fin 33) := [2,4,9,17,26,30,32]
private noncomputable def box353 : List (Fin 33) := [4,9,11,12,19,30,31]
private noncomputable def box354 : List (Fin 33) := [3,9,12,15,19,25,30]
private noncomputable def box355 : List (Fin 33) := [4,6,10,14,19,28,32]
private noncomputable def box356 : List (Fin 33) := [4,7,10,14,20,26,31]
private noncomputable def box357 : List (Fin 33) := [4,8,10,16,18,26,31]
private noncomputable def box358 : List (Fin 33) := [3,6,10,18,21,26,31]
private noncomputable def box359 : List (Fin 33) := [4,7,12,14,18,27,31]
private noncomputable def box360 : List (Fin 33) := [3,7,10,12,21,30,32]
private noncomputable def box361 : List (Fin 33) := [4,7,11,15,18,24,32]
private noncomputable def box362 : List (Fin 33) := [4,9,12,14,18,22,32]
private noncomputable def box363 : List (Fin 33) := [2,6,9,18,22,30,31]
private noncomputable def box364 : List (Fin 33) := [2,6,10,18,24,28,30]
private noncomputable def box365 : List (Fin 33) := [3,6,9,18,21,28,31]
private noncomputable def box366 : List (Fin 33) := [2,6,9,16,24,30,31]
private noncomputable def box367 : List (Fin 33) := [3,7,9,17,24,26,30]
private noncomputable def leaf57 : SignCertificate.Tree 33 := .leaf [(5775,box109),(8250,box346),(2079,box347),(1221,box348),(1188,box349),(396,box350),(1749,box351),(33,box352),(363,box353),(1980,box354),(462,box22),(1419,box355),(561,box356),(198,box357),(429,box358),(462,box359),(1221,box360),(99,box361),(132,box362),(330,box363),(264,box364),(330,box365),(264,box366),(198,box367)] [] 6237
private theorem checked57 : leaf57.checkCount tally 6 906192 mask54 pos54 neg56 := by decide +kernel
private theorem ok57 : SignCertificate.Excludes 32 6 pos54 neg56 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf57 thresholdOK eq54 checked57
private noncomputable def box368 : List (Fin 33) := [1,4,6,17,20,30,32]
private noncomputable def pos58 := box368 :: pos56
private noncomputable def neg58 := box368 :: neg23
private noncomputable def mask58 := fullMask 1 box368 ||| mask56
private theorem eq58 : fullUnion 1 pos58 = mask58 := congrArg (fun a => fullMask 1 box368 ||| a) eq56
private noncomputable def box369 : List (Fin 33) := [3,9,11,17,19,26,29]
private noncomputable def box370 : List (Fin 33) := [5,7,13,15,21,26,27]
private noncomputable def box371 : List (Fin 33) := [5,7,12,14,21,26,28]
private noncomputable def box372 : List (Fin 33) := [5,7,11,18,19,26,28]
private noncomputable def box373 : List (Fin 33) := [3,6,14,18,19,24,31]
private noncomputable def box374 : List (Fin 33) := [3,8,12,14,19,25,31]
private noncomputable def box375 : List (Fin 33) := [3,7,12,15,21,23,31]
private noncomputable def box376 : List (Fin 33) := [2,5,14,19,23,26,30]
private noncomputable def box377 : List (Fin 33) := [4,5,9,19,23,26,31]
private noncomputable def box378 : List (Fin 33) := [2,10,14,16,19,23,31]
private noncomputable def box379 : List (Fin 33) := [4,11,13,14,19,23,29]
private noncomputable def box380 : List (Fin 33) := [5,9,10,18,19,23,29]
private noncomputable def box381 : List (Fin 33) := [5,7,10,14,22,26,29]
private noncomputable def box382 : List (Fin 33) := [5,7,10,17,19,26,29]
private noncomputable def box383 : List (Fin 33) := [3,7,10,18,23,25,29]
private noncomputable def box384 : List (Fin 33) := [2,5,12,18,22,27,31]
private noncomputable def box385 : List (Fin 33) := [5,7,10,14,18,26,31]
private noncomputable def box386 : List (Fin 33) := [2,5,12,15,23,29,31]
private noncomputable def box387 : List (Fin 33) := [2,7,12,19,20,23,32]
private noncomputable def box388 : List (Fin 33) := [3,7,12,16,19,26,30]
private noncomputable def box389 : List (Fin 33) := [3,7,12,14,23,27,29]
private noncomputable def box390 : List (Fin 33) := [4,10,12,14,19,24,29]
private noncomputable def box391 : List (Fin 33) := [3,10,12,16,19,24,29]
private noncomputable def leaf59 : SignCertificate.Tree 33 := .leaf [(165,box369),(660,box370),(4719,box371),(2772,box372),(32505,box109),(34782,box22),(40887,box368),(1386,box373),(13464,box374),(2475,box375),(726,box376),(132,box377),(3927,box378),(6831,box379),(3498,box380),(1155,box381),(1221,box382),(18084,box383),(8250,box384),(8283,box385),(4356,box386),(1386,box387),(660,box388),(858,box389),(924,box390),(5181,box391)] [] 42273
private theorem checked59 : leaf59.checkCount tally 6 906192 mask56 pos56 neg58 := by decide +kernel
private theorem ok59 : SignCertificate.Excludes 32 6 pos56 neg58 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf59 thresholdOK eq56 checked59
private noncomputable def box392 : List (Fin 33) := [3,6,9,14,19,26,30]
private noncomputable def pos60 := box392 :: pos58
private noncomputable def neg60 := box392 :: neg23
private noncomputable def mask60 := fullMask 1 box392 ||| mask58
private theorem eq60 : fullUnion 1 pos60 = mask60 := congrArg (fun a => fullMask 1 box392 ||| a) eq58
private noncomputable def box393 : List (Fin 33) := [2,7,11,17,20,25,31]
private noncomputable def box394 : List (Fin 33) := [2,5,15,17,23,26,30]
private noncomputable def box395 : List (Fin 33) := [2,5,15,16,19,28,32]
private noncomputable def box396 : List (Fin 33) := [3,9,10,17,21,23,30]
private noncomputable def box397 : List (Fin 33) := [1,6,10,18,23,27,32]
private noncomputable def box398 : List (Fin 33) := [1,4,12,18,23,30,32]
private noncomputable def box399 : List (Fin 33) := [1,5,12,18,22,28,32]
private noncomputable def box400 : List (Fin 33) := [4,5,12,16,23,27,29]
private noncomputable def box401 : List (Fin 33) := [4,9,12,18,21,23,26]
private noncomputable def box402 : List (Fin 33) := [4,10,12,17,20,22,27]
private noncomputable def box403 : List (Fin 33) := [4,5,10,17,20,28,31]
private noncomputable def box404 : List (Fin 33) := [4,7,10,15,18,23,32]
private noncomputable def box405 : List (Fin 33) := [2,6,12,16,21,24,32]
private noncomputable def box406 : List (Fin 33) := [2,4,12,17,23,29,31]
private noncomputable def box407 : List (Fin 33) := [2,5,10,18,23,27,31]
private noncomputable def box408 : List (Fin 33) := [3,5,13,17,20,24,32]
private noncomputable def box409 : List (Fin 33) := [1,4,12,20,24,27,32]
private noncomputable def box410 : List (Fin 33) := [4,7,12,16,20,21,31]
private noncomputable def box411 : List (Fin 33) := [4,7,13,15,20,23,29]
private noncomputable def box412 : List (Fin 33) := [4,7,12,17,21,23,28]
private noncomputable def box413 : List (Fin 33) := [2,7,12,17,21,27,29]
private noncomputable def leaf61 : SignCertificate.Tree 33 := .leaf [(9339,box393),(528,box394),(1089,box395),(33,box396),(16698,box22),(660,box397),(19008,box392),(528,box398),(9636,box399),(693,box400),(561,box401),(660,box402),(10758,box109),(3168,box403),(4785,box404),(429,box405),(3300,box406),(3927,box407),(1056,box408),(1914,box409),(363,box410),(3597,box411),(528,box412),(1485,box413)] [] 20097
private theorem checked61 : leaf61.checkCount tally 6 906192 mask58 pos58 neg60 := by decide +kernel
private theorem ok61 : SignCertificate.Excludes 32 6 pos58 neg60 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf61 thresholdOK eq58 checked61
private noncomputable def box414 : List (Fin 33) := [2,5,11,15,20,27,32]
private noncomputable def box415 : List (Fin 33) := [3,7,14,17,19,25,28]
private noncomputable def box416 : List (Fin 33) := [3,7,13,15,19,26,29]
private noncomputable def box417 : List (Fin 33) := [3,7,14,16,18,26,29]
private noncomputable def box418 : List (Fin 33) := [2,6,12,18,21,25,30]
private noncomputable def box419 : List (Fin 33) := [6,9,12,14,18,19,30]
private noncomputable def box420 : List (Fin 33) := [3,7,12,17,19,23,30]
private noncomputable def box421 : List (Fin 33) := [3,5,9,20,23,26,30]
private noncomputable def box422 : List (Fin 33) := [1,4,10,17,26,29,31]
private noncomputable def box423 : List (Fin 33) := [2,5,9,17,23,27,31]
private noncomputable def box424 : List (Fin 33) := [2,6,14,18,20,23,31]
private noncomputable def box425 : List (Fin 33) := [2,6,9,14,21,29,32]
private noncomputable def box426 : List (Fin 33) := [1,6,10,16,21,28,32]
private noncomputable def box427 : List (Fin 33) := [1,5,9,18,23,27,32]
private noncomputable def box428 : List (Fin 33) := [1,3,10,19,24,29,32]
private noncomputable def box429 : List (Fin 33) := [5,7,12,14,19,22,29]
private noncomputable def box430 : List (Fin 33) := [3,6,7,16,22,28,32]
private noncomputable def box431 : List (Fin 33) := [4,5,10,18,20,28,30]
private noncomputable def box432 : List (Fin 33) := [5,7,10,13,18,24,31]
private noncomputable def box433 : List (Fin 33) := [4,6,10,13,19,26,32]
private noncomputable def box434 : List (Fin 33) := [4,6,11,14,18,24,32]
private noncomputable def box435 : List (Fin 33) := [4,6,11,16,20,24,30]
private noncomputable def box436 : List (Fin 33) := [4,7,12,14,18,24,30]
private noncomputable def box437 : List (Fin 33) := [3,5,9,16,22,25,32]
private noncomputable def box438 : List (Fin 33) := [3,6,13,16,18,25,31]
private noncomputable def box439 : List (Fin 33) := [3,9,14,15,18,20,31]
private noncomputable def box440 : List (Fin 33) := [3,7,9,12,20,28,32]
private noncomputable def leaf62 : SignCertificate.Tree 33 := .leaf [(55902,box414),(136917,box22),(133617,box109),(5742,box415),(2244,box416),(23034,box417),(31812,box418),(9339,box419),(77847,box420),(27258,box421),(96624,box422),(17523,box423),(70785,box424),(21714,box425),(7293,box426),(4323,box427),(16698,box428),(37422,box429),(66,box430),(18612,box431),(10065,box432),(48444,box433),(1188,box434),(7029,box435),(25839,box436),(26631,box437),(66,box438),(2673,box439),(15477,box440)] [] 197736
private theorem checked62 : leaf62.checkCount tally 6 906192 mask60 pos60 neg23 := by decide +kernel
private theorem ok62 : SignCertificate.Excludes 32 6 pos60 neg23 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf62 thresholdOK eq60 checked62
private theorem ok60 : SignCertificate.Excludes 32 6 pos58 neg23 := SignCertificate.splitExcludes box392 (by decide) ok62 ok61
private theorem ok58 : SignCertificate.Excludes 32 6 pos56 neg23 := SignCertificate.splitExcludes box368 (by decide) ok60 ok59
private theorem ok56 : SignCertificate.Excludes 32 6 pos54 neg23 := SignCertificate.splitExcludes box346 (by decide) ok58 ok57
private theorem ok54 : SignCertificate.Excludes 32 6 pos52 neg23 := SignCertificate.splitExcludes box333 (by decide) ok56 ok55
private theorem ok52 : SignCertificate.Excludes 32 6 pos50 neg23 := SignCertificate.splitExcludes box314 (by decide) ok54 ok53
private theorem ok50 : SignCertificate.Excludes 32 6 pos48 neg23 := SignCertificate.splitExcludes box299 (by decide) ok52 ok51
private theorem ok48 : SignCertificate.Excludes 32 6 pos30 neg23 := SignCertificate.splitExcludes box290 (by decide) ok50 ok49
private theorem ok30 : SignCertificate.Excludes 32 6 pos28 neg23 := SignCertificate.splitExcludes box144 (by decide) ok48 ok31
private theorem ok28 : SignCertificate.Excludes 32 6 pos26 neg23 := SignCertificate.splitExcludes box132 (by decide) ok30 ok29
private theorem ok26 : SignCertificate.Excludes 32 6 pos24 neg23 := SignCertificate.splitExcludes box123 (by decide) ok28 ok27
private theorem ok24 : SignCertificate.Excludes 32 6 pos21 neg23 := SignCertificate.splitExcludes box110 (by decide) ok26 ok25
private noncomputable def box441 : List (Fin 33) := [1,3,10,14,22,26,29]
private noncomputable def pos63 := box441 :: pos23
private noncomputable def neg63 := box441 :: neg4
private noncomputable def mask63 := fullMask 1 box441 ||| mask23
private theorem eq63 : fullUnion 1 pos63 = mask63 := congrArg (fun a => fullMask 1 box441 ||| a) eq23
private noncomputable def box442 : List (Fin 33) := [2,9,12,18,19,27,31]
private noncomputable def box443 : List (Fin 33) := [6,9,15,18,19,20,32]
private noncomputable def box444 : List (Fin 33) := [5,6,12,17,20,24,31]
private noncomputable def box445 : List (Fin 33) := [6,7,12,16,18,23,32]
private noncomputable def box446 : List (Fin 33) := [4,6,11,15,19,30,31]
private noncomputable def box447 : List (Fin 33) := [5,7,11,15,19,25,31]
private noncomputable def box448 : List (Fin 33) := [5,7,9,17,20,25,32]
private noncomputable def leaf64 : SignCertificate.Tree 33 := .leaf [(396,box441),(231,box22),(66,box442),(33,box443),(66,box444),(66,box445),(66,box446),(33,box447),(132,box448)] [] 231
private theorem checked64 : leaf64.checkCount tally 6 906192 mask23 pos23 neg63 := by decide +kernel
private theorem ok64 : SignCertificate.Excludes 32 6 pos23 neg63 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf64 thresholdOK eq23 checked64
private noncomputable def box449 : List (Fin 33) := [3,5,7,11,19,26,30]
private noncomputable def pos65 := box449 :: pos63
private noncomputable def neg65 := box449 :: neg4
private noncomputable def mask65 := fullMask 1 box449 ||| mask63
private theorem eq65 : fullUnion 1 pos65 = mask65 := congrArg (fun a => fullMask 1 box449 ||| a) eq63
private noncomputable def box450 : List (Fin 33) := [2,10,17,18,20,23,31]
private noncomputable def box451 : List (Fin 33) := [2,4,14,18,23,28,32]
private noncomputable def box452 : List (Fin 33) := [4,6,11,17,18,27,32]
private noncomputable def leaf66 : SignCertificate.Tree 33 := .leaf [(462,box22),(363,box449),(99,box450),(66,box451),(33,box452),(66,box136)] [] 231
private theorem checked66 : leaf66.checkCount tally 6 906192 mask63 pos63 neg65 := by decide +kernel
private theorem ok66 : SignCertificate.Excludes 32 6 pos63 neg65 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf66 thresholdOK eq63 checked66
private noncomputable def box453 : List (Fin 33) := [2,6,9,11,18,20,31]
private noncomputable def pos67 := box453 :: pos65
private noncomputable def neg67 := box453 :: neg4
private noncomputable def mask67 := fullMask 1 box453 ||| mask65
private theorem eq67 : fullUnion 1 pos67 = mask67 := congrArg (fun a => fullMask 1 box453 ||| a) eq65
private noncomputable def box454 : List (Fin 33) := [3,4,12,17,26,27,32]
private noncomputable def box455 : List (Fin 33) := [3,5,16,17,23,27,30]
private noncomputable def box456 : List (Fin 33) := [3,7,14,17,23,25,29]
private noncomputable def box457 : List (Fin 33) := [1,7,13,17,22,27,32]
private noncomputable def box458 : List (Fin 33) := [4,7,12,17,19,25,30]
private noncomputable def box459 : List (Fin 33) := [4,5,12,19,24,26,30]
private noncomputable def box460 : List (Fin 33) := [4,5,11,18,25,27,30]
private noncomputable def box461 : List (Fin 33) := [4,7,12,15,22,27,29]
private noncomputable def box462 : List (Fin 33) := [1,5,10,23,26,29,32]
private noncomputable def box463 : List (Fin 33) := [4,7,10,18,24,26,29]
private noncomputable def box464 : List (Fin 33) := [1,4,14,23,25,28,32]
private noncomputable def leaf68 : SignCertificate.Tree 33 := .leaf [(33,box454),(660,box22),(627,box453),(231,box455),(33,box456),(132,box457),(33,box458),(165,box459),(33,box460),(33,box461),(33,box462),(66,box463),(99,box464)] [] 462
private theorem checked68 : leaf68.checkCount tally 6 906192 mask65 pos65 neg67 := by decide +kernel
private theorem ok68 : SignCertificate.Excludes 32 6 pos65 neg67 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf68 thresholdOK eq65 checked68
private noncomputable def box465 : List (Fin 33) := [0,6,13,20,23,25,27]
private noncomputable def pos69 := box465 :: pos67
private noncomputable def neg69 := box465 :: neg4
private noncomputable def mask69 : Nat := unionDigits% 33 1 1 mask15 [2,3,6,11,18,27,32] [1,3,5,14,20,25,32] [2,5,7,11,18,26,31] [0,8,11,16,22,25,27] [1,3,10,14,22,26,29] [3,5,7,11,19,26,30] [2,6,9,11,18,20,31] [0,6,13,20,23,25,27]
private theorem cached69 : fullMask 1 box465 ||| mask67 = mask69 := by decide +kernel
private theorem eq69 : fullUnion 1 pos69 = mask69 := (congrArg (fun a => fullMask 1 box465 ||| a) eq67).trans cached69
private noncomputable def box466 : List (Fin 33) := [1,4,9,10,16,29,32]
private noncomputable def pos70 := box466 :: pos67
private noncomputable def neg70 := box466 :: neg69
private noncomputable def mask70 : Nat := unionDigits% 33 1 1 mask15 [2,3,6,11,18,27,32] [1,3,5,14,20,25,32] [2,5,7,11,18,26,31] [0,8,11,16,22,25,27] [1,3,10,14,22,26,29] [3,5,7,11,19,26,30] [2,6,9,11,18,20,31] [1,4,9,10,16,29,32]
private theorem cached70 : fullMask 1 box466 ||| mask67 = mask70 := by decide +kernel
private theorem eq70 : fullUnion 1 pos70 = mask70 := (congrArg (fun a => fullMask 1 box466 ||| a) eq67).trans cached70
private noncomputable def box467 : List (Fin 33) := [4,5,12,17,22,26,31]
private noncomputable def box468 : List (Fin 33) := [3,7,11,18,21,26,30]
private noncomputable def box469 : List (Fin 33) := [3,7,12,16,20,25,31]
private noncomputable def box470 : List (Fin 33) := [3,6,12,17,22,25,31]
private noncomputable def box471 : List (Fin 33) := [3,11,12,18,19,24,30]
private noncomputable def box472 : List (Fin 33) := [4,7,12,14,19,27,31]
private noncomputable def box473 : List (Fin 33) := [5,7,12,15,18,27,30]
private noncomputable def box474 : List (Fin 33) := [5,6,13,15,19,26,31]
private noncomputable def box475 : List (Fin 33) := [5,7,13,17,19,23,30]
private noncomputable def box476 : List (Fin 33) := [2,5,18,19,22,26,31]
private noncomputable def box477 : List (Fin 33) := [2,7,11,17,23,26,31]
private noncomputable def box478 : List (Fin 33) := [5,11,14,17,19,22,28]
private noncomputable def box479 : List (Fin 33) := [3,5,12,18,23,28,30]
private noncomputable def box480 : List (Fin 33) := [2,6,11,19,22,27,31]
private noncomputable def box481 : List (Fin 33) := [3,8,12,16,19,25,31]
private noncomputable def box482 : List (Fin 33) := [3,6,11,18,22,27,30]
private noncomputable def box483 : List (Fin 33) := [5,11,14,15,18,22,30]
private noncomputable def box484 : List (Fin 33) := [5,8,12,15,20,22,31]
private noncomputable def box485 : List (Fin 33) := [2,8,12,17,20,26,31]
private noncomputable def leaf71 : SignCertificate.Tree 33 := .leaf [(13563,box465),(18711,box466),(14817,box22),(1122,box467),(7854,box468),(1947,box469),(3696,box470),(3894,box471),(1353,box472),(2607,box473),(264,box474),(3300,box475),(4026,box476),(1650,box477),(3696,box478),(198,box479),(759,box480),(693,box481),(429,box482),(429,box483),(594,box484),(2607,box485)] [] 18711
private theorem checked71 : leaf71.checkCount tally 6 906192 mask67 pos67 neg70 := by decide +kernel
private theorem ok71 : SignCertificate.Excludes 32 6 pos67 neg70 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf71 thresholdOK eq67 checked71
private noncomputable def box486 : List (Fin 33) := [3,7,10,12,18,19,29]
private noncomputable def pos72 := box486 :: pos70
private noncomputable def neg72 := box486 :: neg69
private noncomputable def mask72 := fullMask 1 box486 ||| mask70
private theorem eq72 : fullUnion 1 pos72 = mask72 := congrArg (fun a => fullMask 1 box486 ||| a) eq70
private noncomputable def box487 : List (Fin 33) := [2,5,9,16,25,31,32]
private noncomputable def box488 : List (Fin 33) := [3,4,16,20,23,26,31]
private noncomputable def box489 : List (Fin 33) := [2,4,11,21,25,30,31]
private noncomputable def box490 : List (Fin 33) := [2,9,11,15,26,27,30]
private noncomputable def box491 : List (Fin 33) := [3,5,13,17,22,26,31]
private noncomputable def box492 : List (Fin 33) := [2,6,11,16,22,30,31]
private noncomputable def box493 : List (Fin 33) := [2,5,11,16,22,30,32]
private noncomputable def box494 : List (Fin 33) := [2,4,10,17,26,31,32]
private noncomputable def box495 : List (Fin 33) := [4,6,9,17,22,25,32]
private noncomputable def box496 : List (Fin 33) := [3,5,9,17,26,29,31]
private noncomputable def box497 : List (Fin 33) := [4,5,10,17,23,27,31]
private noncomputable def leaf73 : SignCertificate.Tree 33 := .leaf [(1023,box465),(1518,box486),(396,box487),(1749,box22),(99,box488),(66,box489),(99,box490),(99,box491),(99,box492),(495,box493),(231,box494),(264,box495),(132,box496),(264,box497)] [] 1386
private theorem checked73 : leaf73.checkCount tally 6 906192 mask70 pos70 neg72 := by decide +kernel
private theorem ok73 : SignCertificate.Excludes 32 6 pos70 neg72 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf73 thresholdOK eq70 checked73
private noncomputable def box498 : List (Fin 33) := [3,7,9,14,16,21,28]
private noncomputable def pos74 := box498 :: pos72
private noncomputable def neg74 := box498 :: neg69
private noncomputable def mask74 := fullMask 1 box498 ||| mask72
private theorem eq74 : fullUnion 1 pos74 = mask74 := congrArg (fun a => fullMask 1 box498 ||| a) eq72
private noncomputable def box499 : List (Fin 33) := [2,10,12,18,19,27,30]
private noncomputable def box500 : List (Fin 33) := [1,5,11,17,24,31,32]
private noncomputable def box501 : List (Fin 33) := [2,5,11,18,20,30,32]
private noncomputable def box502 : List (Fin 33) := [2,5,12,17,23,26,32]
private noncomputable def box503 : List (Fin 33) := [2,4,12,19,24,29,31]
private noncomputable def box504 : List (Fin 33) := [2,4,11,19,25,30,31]
private noncomputable def box505 : List (Fin 33) := [1,11,12,17,23,26,31]
private noncomputable def box506 : List (Fin 33) := [1,9,12,19,22,26,31]
private noncomputable def box507 : List (Fin 33) := [2,6,12,18,25,26,30]
private noncomputable def box508 : List (Fin 33) := [1,5,10,18,26,30,32]
private noncomputable def box509 : List (Fin 33) := [1,5,15,19,24,26,32]
private noncomputable def leaf75 : SignCertificate.Tree 33 := .leaf [(99,box499),(792,box498),(99,box22),(363,box465),(198,box500),(66,box501),(33,box502),(99,box503),(33,box504),(66,box505),(33,box485),(33,box506),(99,box507),(99,box508),(66,box509)] [] 462
private theorem checked75 : leaf75.checkCount tally 6 906192 mask72 pos72 neg74 := by decide +kernel
private theorem ok75 : SignCertificate.Excludes 32 6 pos72 neg74 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf75 thresholdOK eq72 checked75
private noncomputable def box510 : List (Fin 33) := [2,5,11,16,19,22,27]
private noncomputable def pos76 := box510 :: pos74
private noncomputable def neg76 := box510 :: neg69
private noncomputable def mask76 := fullMask 1 box510 ||| mask74
private theorem eq76 : fullUnion 1 pos76 = mask76 := congrArg (fun a => fullMask 1 box510 ||| a) eq74
private noncomputable def box511 : List (Fin 33) := [3,4,9,17,25,29,32]
private noncomputable def box512 : List (Fin 33) := [1,7,10,17,26,30,31]
private noncomputable def box513 : List (Fin 33) := [4,6,12,14,20,25,32]
private noncomputable def box514 : List (Fin 33) := [4,8,10,14,19,25,32]
private noncomputable def box515 : List (Fin 33) := [4,9,12,14,18,25,31]
private noncomputable def box516 : List (Fin 33) := [3,6,9,14,23,28,32]
private noncomputable def box517 : List (Fin 33) := [4,7,10,18,20,26,30]
private noncomputable def box518 : List (Fin 33) := [1,7,12,17,23,26,32]
private noncomputable def leaf77 : SignCertificate.Tree 33 := .leaf [(330,box510),(33,box465),(231,box22),(66,box511),(165,box512),(33,box513),(33,box514),(66,box515),(66,box516),(33,box517),(33,box518)] [] 231
private theorem checked77 : leaf77.checkCount tally 6 906192 mask74 pos74 neg76 := by decide +kernel
private theorem ok77 : SignCertificate.Excludes 32 6 pos74 neg76 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf77 thresholdOK eq74 checked77
private noncomputable def box519 : List (Fin 33) := [1,6,9,14,19,25,30]
private noncomputable def pos78 := box519 :: pos76
private noncomputable def neg78 := box519 :: neg69
private noncomputable def mask78 := fullMask 1 box519 ||| mask76
private theorem eq78 : fullUnion 1 pos78 = mask78 := congrArg (fun a => fullMask 1 box519 ||| a) eq76
private noncomputable def box520 : List (Fin 33) := [2,9,12,17,20,26,30]
private noncomputable def box521 : List (Fin 33) := [2,9,12,16,22,23,32]
private noncomputable def box522 : List (Fin 33) := [3,11,15,16,21,23,29]
private noncomputable def box523 : List (Fin 33) := [4,7,15,17,18,23,31]
private noncomputable def box524 : List (Fin 33) := [4,7,11,18,20,22,32]
private noncomputable def box525 : List (Fin 33) := [2,5,11,17,22,27,32]
private noncomputable def box526 : List (Fin 33) := [2,4,11,18,25,29,31]
private noncomputable def box527 : List (Fin 33) := [3,4,9,18,23,29,32]
private noncomputable def box528 : List (Fin 33) := [4,7,13,18,21,23,29]
private noncomputable def box529 : List (Fin 33) := [4,10,11,17,22,23,29]
private noncomputable def box530 : List (Fin 33) := [3,5,11,18,23,26,31]
private noncomputable def box531 : List (Fin 33) := [3,5,12,18,21,26,31]
private noncomputable def box532 : List (Fin 33) := [3,7,12,15,20,24,32]
private noncomputable def box533 : List (Fin 33) := [4,7,12,16,20,27,29]
private noncomputable def box534 : List (Fin 33) := [3,9,12,17,18,23,32]
private noncomputable def leaf79 : SignCertificate.Tree 33 := .leaf [(231,box520),(132,box521),(132,box522),(2541,box22),(3432,box519),(99,box523),(33,box524),(1254,box525),(33,box526),(693,box527),(132,box528),(330,box529),(759,box530),(528,box531),(165,box532),(1221,box533),(264,box534)] [] 2541
private theorem checked79 : leaf79.checkCount tally 6 906192 mask76 pos76 neg78 := by decide +kernel
private theorem ok79 : SignCertificate.Excludes 32 6 pos76 neg78 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf79 thresholdOK eq76 checked79
private noncomputable def box535 : List (Fin 33) := [1,4,9,18,20,26,29]
private noncomputable def pos80 := box535 :: pos78
private noncomputable def neg80 := box535 :: neg69
private noncomputable def mask80 := fullMask 1 box535 ||| mask78
private theorem eq80 : fullUnion 1 pos80 = mask80 := congrArg (fun a => fullMask 1 box535 ||| a) eq78
private noncomputable def box536 : List (Fin 33) := [5,10,12,14,17,23,31]
private noncomputable def box537 : List (Fin 33) := [3,6,12,17,22,24,31]
private noncomputable def box538 : List (Fin 33) := [3,6,11,16,21,25,32]
private noncomputable def box539 : List (Fin 33) := [6,7,12,15,17,25,31]
private noncomputable def box540 : List (Fin 33) := [2,7,12,16,23,25,31]
private noncomputable def box541 : List (Fin 33) := [2,7,11,17,22,26,31]
private noncomputable def box542 : List (Fin 33) := [2,7,11,16,23,26,31]
private noncomputable def box543 : List (Fin 33) := [5,7,12,14,17,25,32]
private noncomputable def box544 : List (Fin 33) := [3,7,11,14,19,28,32]
private noncomputable def box545 : List (Fin 33) := [3,6,12,16,22,27,30]
private noncomputable def box546 : List (Fin 33) := [3,7,14,17,19,26,30]
private noncomputable def box547 : List (Fin 33) := [2,6,14,17,19,26,32]
private noncomputable def leaf81 : SignCertificate.Tree 33 := .leaf [(462,box22),(198,box536),(726,box535),(33,box537),(231,box538),(66,box539),(66,box540),(33,box541),(66,box542),(66,box543),(132,box544),(33,box545),(33,box546),(33,box547)] [] 462
private theorem checked81 : leaf81.checkCount tally 6 906192 mask78 pos78 neg80 := by decide +kernel
private theorem ok81 : SignCertificate.Excludes 32 6 pos78 neg80 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf81 thresholdOK eq78 checked81
private noncomputable def box548 : List (Fin 33) := [5,8,10,11,16,18,26]
private noncomputable def pos82 := box548 :: pos80
private noncomputable def neg82 := box548 :: neg69
private noncomputable def mask82 := fullMask 1 box548 ||| mask80
private theorem eq82 : fullUnion 1 pos82 = mask82 := congrArg (fun a => fullMask 1 box548 ||| a) eq80
private noncomputable def box549 : List (Fin 33) := [2,4,12,18,21,28,32]
private noncomputable def box550 : List (Fin 33) := [1,3,14,20,24,29,32]
private noncomputable def box551 : List (Fin 33) := [3,7,9,14,23,29,31]
private noncomputable def box552 : List (Fin 33) := [2,7,13,17,20,25,31]
private noncomputable def box553 : List (Fin 33) := [3,4,9,19,24,30,31]
private noncomputable def box554 : List (Fin 33) := [1,3,12,22,25,29,32]
private noncomputable def box555 : List (Fin 33) := [3,4,12,17,23,28,31]
private noncomputable def box556 : List (Fin 33) := [3,7,11,15,19,28,31]
private noncomputable def box557 : List (Fin 33) := [1,4,13,19,22,29,32]
private noncomputable def box558 : List (Fin 33) := [3,6,12,17,21,26,30]
private noncomputable def box559 : List (Fin 33) := [3,7,11,17,22,25,30]
private noncomputable def box560 : List (Fin 33) := [3,7,12,17,22,24,30]
private noncomputable def box561 : List (Fin 33) := [3,7,9,17,21,27,31]
private noncomputable def box562 : List (Fin 33) := [3,6,7,20,22,29,32]
private noncomputable def box563 : List (Fin 33) := [2,6,10,17,21,30,31]
private noncomputable def box564 : List (Fin 33) := [2,7,12,16,19,29,31]
private noncomputable def box565 : List (Fin 33) := [2,4,12,20,25,29,30]
private noncomputable def box566 : List (Fin 33) := [2,7,12,17,20,26,31]
private noncomputable def box567 : List (Fin 33) := [2,4,7,22,27,30,32]
private noncomputable def box568 : List (Fin 33) := [2,3,14,22,23,30,31]
private noncomputable def box569 : List (Fin 33) := [3,5,7,16,25,30,32]
private noncomputable def box570 : List (Fin 33) := [1,3,15,18,24,30,32]
private noncomputable def box571 : List (Fin 33) := [2,6,9,15,22,29,32]
private noncomputable def leaf83 : SignCertificate.Tree 33 := .leaf [(924,box549),(16896,box548),(594,box550),(132,box551),(12276,box22),(561,box552),(12771,box465),(726,box553),(363,box554),(3432,box555),(1155,box556),(7788,box557),(726,box558),(330,box559),(2409,box560),(2970,box561),(825,box562),(891,box563),(6303,box564),(2871,box565),(165,box566),(2046,box567),(1452,box568),(891,box569),(1782,box570),(2574,box571)] [] 17787
private theorem checked83 : leaf83.checkCount tally 6 906192 mask80 pos80 neg82 := by decide +kernel
private theorem ok83 : SignCertificate.Excludes 32 6 pos80 neg82 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf83 thresholdOK eq80 checked83
private noncomputable def box572 : List (Fin 33) := [1,3,6,17,25,26,31]
private noncomputable def pos84 := box572 :: pos82
private noncomputable def neg84 := box572 :: neg69
private noncomputable def mask84 := fullMask 1 box572 ||| mask82
private theorem eq84 : fullUnion 1 pos84 = mask84 := congrArg (fun a => fullMask 1 box572 ||| a) eq82
private noncomputable def box573 : List (Fin 33) := [2,8,10,18,22,27,30]
private noncomputable def box574 : List (Fin 33) := [4,11,13,15,18,22,30]
private noncomputable def box575 : List (Fin 33) := [4,9,11,15,18,22,32]
private noncomputable def box576 : List (Fin 33) := [4,7,10,15,20,23,32]
private noncomputable def box577 : List (Fin 33) := [2,7,11,14,19,29,32]
private noncomputable def box578 : List (Fin 33) := [2,7,12,14,20,27,32]
private noncomputable def box579 : List (Fin 33) := [4,9,12,18,22,23,27]
private noncomputable def box580 : List (Fin 33) := [4,9,10,14,22,27,29]
private noncomputable def box581 : List (Fin 33) := [5,9,11,14,20,23,30]
private noncomputable def box582 : List (Fin 33) := [4,9,12,15,20,23,29]
private noncomputable def box583 : List (Fin 33) := [4,7,12,19,21,22,30]
private noncomputable def box584 : List (Fin 33) := [4,7,11,15,19,27,30]
private noncomputable def box585 : List (Fin 33) := [5,7,13,19,20,22,29]
private noncomputable def box586 : List (Fin 33) := [4,9,14,16,18,23,29]
private noncomputable def box587 : List (Fin 33) := [4,8,12,14,19,22,32]
private noncomputable def box588 : List (Fin 33) := [2,5,10,18,20,29,32]
private noncomputable def box589 : List (Fin 33) := [2,7,12,18,21,26,30]
private noncomputable def box590 : List (Fin 33) := [7,9,12,14,18,22,30]
private noncomputable def leaf85 : SignCertificate.Tree 33 := .leaf [(1188,box573),(9933,box572),(9933,box22),(165,box574),(561,box575),(1023,box576),(264,box577),(2376,box578),(561,box579),(495,box580),(2508,box581),(693,box582),(4092,box341),(462,box583),(2343,box584),(198,box585),(1056,box586),(2574,box587),(3135,box588),(2970,box589),(297,box590)] [] 9933
private theorem checked85 : leaf85.checkCount tally 6 906192 mask82 pos82 neg84 := by decide +kernel
private theorem ok85 : SignCertificate.Excludes 32 6 pos82 neg84 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf85 thresholdOK eq82 checked85
private noncomputable def box591 : List (Fin 33) := [1,3,12,18,22,25,30]
private noncomputable def pos86 := box591 :: pos84
private noncomputable def neg86 := box591 :: neg69
private noncomputable def mask86 : Nat := unionDigits% 33 1 1 mask70 [3,7,10,12,18,19,29] [3,7,9,14,16,21,28] [2,5,11,16,19,22,27] [1,6,9,14,19,25,30] [1,4,9,18,20,26,29] [5,8,10,11,16,18,26] [1,3,6,17,25,26,31] [1,3,12,18,22,25,30]
private theorem cached86 : fullMask 1 box591 ||| mask84 = mask86 := by decide +kernel
private theorem eq86 : fullUnion 1 pos86 = mask86 := (congrArg (fun a => fullMask 1 box591 ||| a) eq84).trans cached86
private noncomputable def box592 : List (Fin 33) := [2,7,13,14,20,27,31]
private noncomputable def box593 : List (Fin 33) := [4,6,10,14,19,26,32]
private noncomputable def box594 : List (Fin 33) := [3,7,9,16,20,28,31]
private noncomputable def box595 : List (Fin 33) := [5,7,10,17,20,25,29]
private noncomputable def box596 : List (Fin 33) := [2,5,9,17,23,27,32]
private noncomputable def box597 : List (Fin 33) := [2,8,9,16,20,27,32]
private noncomputable def box598 : List (Fin 33) := [2,7,9,16,24,27,31]
private noncomputable def box599 : List (Fin 33) := [4,9,11,15,18,26,29]
private noncomputable def box600 : List (Fin 33) := [4,6,10,15,18,29,31]
private noncomputable def box601 : List (Fin 33) := [6,9,10,15,17,23,31]
private noncomputable def box602 : List (Fin 33) := [2,6,10,17,21,28,31]
private noncomputable def box603 : List (Fin 33) := [4,6,11,14,19,27,31]
private noncomputable def box604 : List (Fin 33) := [4,7,12,17,20,23,29]
private noncomputable def box605 : List (Fin 33) := [4,7,10,14,20,25,31]
private noncomputable def box606 : List (Fin 33) := [2,7,10,16,23,26,31]
private noncomputable def box607 : List (Fin 33) := [4,7,9,14,17,29,32]
private noncomputable def box608 : List (Fin 33) := [6,7,10,16,20,25,29]
private noncomputable def box609 : List (Fin 33) := [5,9,11,15,19,23,29]
private noncomputable def box610 : List (Fin 33) := [4,6,11,16,20,26,30]
private noncomputable def box611 : List (Fin 33) := [5,9,11,16,20,22,29]
private noncomputable def box612 : List (Fin 33) := [4,7,9,17,19,26,31]
private noncomputable def box613 : List (Fin 33) := [2,6,11,17,20,26,32]
private noncomputable def leaf87 : SignCertificate.Tree 33 := .leaf [(462,box592),(1452,box593),(330,box465),(4620,box591),(4752,box22),(231,box594),(1254,box595),(660,box259),(1254,box596),(198,box597),(99,box598),(33,box599),(198,box600),(264,box601),(99,box602),(1485,box603),(231,box604),(231,box605),(1320,box606),(528,box607),(33,box608),(1452,box609),(231,box610),(231,box611),(462,box612),(759,box613)] [] 4851
private theorem checked87 : leaf87.checkCount tally 6 906192 mask84 pos84 neg86 := by decide +kernel
private theorem ok87 : SignCertificate.Excludes 32 6 pos84 neg86 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf87 thresholdOK eq84 checked87
private noncomputable def box614 : List (Fin 33) := [1,5,12,14,19,29,30]
private noncomputable def pos88 := box614 :: pos86
private noncomputable def neg88 := box614 :: neg69
private noncomputable def mask88 := fullMask 1 box614 ||| mask86
private theorem eq88 : fullUnion 1 pos88 = mask88 := congrArg (fun a => fullMask 1 box614 ||| a) eq86
private noncomputable def box615 : List (Fin 33) := [3,8,9,15,22,25,31]
private noncomputable def box616 : List (Fin 33) := [3,5,10,16,20,26,32]
private noncomputable def box617 : List (Fin 33) := [2,7,11,16,18,26,32]
private noncomputable def box618 : List (Fin 33) := [2,4,10,17,23,27,32]
private noncomputable def box619 : List (Fin 33) := [4,9,11,18,21,22,28]
private noncomputable def box620 : List (Fin 33) := [4,7,9,15,22,27,29]
private noncomputable def box621 : List (Fin 33) := [4,7,11,16,20,24,29]
private noncomputable def box622 : List (Fin 33) := [3,10,11,16,19,22,31]
private noncomputable def box623 : List (Fin 33) := [2,9,10,16,22,26,30]
private noncomputable def box624 : List (Fin 33) := [3,9,11,16,18,25,30]
private noncomputable def box625 : List (Fin 33) := [4,5,9,15,22,27,31]
private noncomputable def box626 : List (Fin 33) := [4,6,10,15,19,26,31]
private noncomputable def box627 : List (Fin 33) := [3,8,10,16,21,23,31]
private noncomputable def box628 : List (Fin 33) := [4,7,10,12,22,26,31]
private noncomputable def box629 : List (Fin 33) := [2,6,12,16,21,26,31]
private noncomputable def box630 : List (Fin 33) := [3,6,11,16,21,26,30]
private noncomputable def box631 : List (Fin 33) := [3,6,11,18,22,23,31]
private noncomputable def box632 : List (Fin 33) := [2,7,9,18,20,26,32]
private noncomputable def box633 : List (Fin 33) := [4,9,12,17,19,23,27]
private noncomputable def box634 : List (Fin 33) := [3,6,9,16,22,24,32]
private noncomputable def box635 : List (Fin 33) := [3,6,9,15,20,26,32]
private noncomputable def box636 : List (Fin 33) := [4,7,10,17,22,25,28]
private noncomputable def box637 : List (Fin 33) := [3,7,11,17,18,25,31]
private noncomputable def box638 : List (Fin 33) := [2,8,10,17,20,26,31]
private noncomputable def leaf89 : SignCertificate.Tree 33 := .leaf [(99,box615),(2673,box614),(1485,box465),(2310,box22),(330,box616),(726,box617),(924,box618),(495,box619),(330,box620),(231,box621),(66,box622),(330,box623),(231,box624),(231,box625),(231,box626),(198,box627),(99,box628),(198,box629),(132,box630),(363,box631),(429,box632),(264,box633),(693,box634),(132,box635),(429,box636),(990,box637),(627,box638)] [] 3234
private theorem checked89 : leaf89.checkCount tally 6 906192 mask86 pos86 neg88 := by decide +kernel
private theorem ok89 : SignCertificate.Excludes 32 6 pos86 neg88 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf89 thresholdOK eq86 checked89
private noncomputable def box639 : List (Fin 33) := [2,7,11,14,18,22,32]
private noncomputable def pos90 := box639 :: pos88
private noncomputable def neg90 := box639 :: neg69
private noncomputable def mask90 := fullMask 1 box639 ||| mask88
private theorem eq90 : fullUnion 1 pos90 = mask90 := congrArg (fun a => fullMask 1 box639 ||| a) eq88
private noncomputable def box640 : List (Fin 33) := [3,7,10,12,19,27,32]
private noncomputable def box641 : List (Fin 33) := [1,9,10,17,23,26,31]
private noncomputable def box642 : List (Fin 33) := [2,6,10,15,23,26,31]
private noncomputable def box643 : List (Fin 33) := [3,5,9,16,20,29,31]
private noncomputable def box644 : List (Fin 33) := [3,5,10,19,22,26,30]
private noncomputable def box645 : List (Fin 33) := [4,7,10,14,19,23,31]
private noncomputable def box646 : List (Fin 33) := [1,4,9,16,25,30,32]
private noncomputable def box647 : List (Fin 33) := [4,7,10,16,18,27,29]
private noncomputable def box648 : List (Fin 33) := [4,5,9,17,23,26,30]
private noncomputable def box649 : List (Fin 33) := [4,6,12,17,19,26,28]
private noncomputable def box650 : List (Fin 33) := [4,6,10,17,18,27,30]
private noncomputable def box651 : List (Fin 33) := [1,5,11,17,24,29,31]
private noncomputable def box652 : List (Fin 33) := [2,10,12,15,18,26,30]
private noncomputable def box653 : List (Fin 33) := [3,7,12,16,20,23,30]
private noncomputable def box654 : List (Fin 33) := [2,5,9,19,22,27,31]
private noncomputable def box655 : List (Fin 33) := [4,9,10,16,19,23,29]
private noncomputable def box656 : List (Fin 33) := [3,5,10,16,21,26,31]
private noncomputable def box657 : List (Fin 33) := [2,8,12,17,20,25,29]
private noncomputable def box658 : List (Fin 33) := [1,4,10,20,26,29,31]
private noncomputable def box659 : List (Fin 33) := [1,8,12,18,20,26,31]
private noncomputable def box660 : List (Fin 33) := [3,6,12,18,20,25,29]
private noncomputable def box661 : List (Fin 33) := [4,6,12,14,19,26,30]
private noncomputable def box662 : List (Fin 33) := [3,6,11,14,19,27,31]
private noncomputable def box663 : List (Fin 33) := [2,6,12,17,22,27,29]
private noncomputable def box664 : List (Fin 33) := [3,9,12,15,19,22,30]
private noncomputable def box665 : List (Fin 33) := [2,9,11,15,19,27,30]
private noncomputable def leaf91 : SignCertificate.Tree 33 := .leaf [(19404,box640),(167904,box22),(26565,box641),(1386,box642),(35673,box643),(42339,box644),(96492,box465),(6534,box645),(135696,box639),(59268,box646),(32472,box647),(15345,box648),(46464,box649),(15477,box650),(60819,box651),(1518,box652),(20262,box653),(13728,box654),(20229,box655),(46464,box656),(30756,box657),(1980,box658),(15708,box659),(13497,box660),(16599,box661),(5511,box662),(18942,box663),(31218,box664),(12342,box665)] [] 214368
private theorem checked91 : leaf91.checkCount tally 6 906192 mask88 pos88 neg90 := by decide +kernel
private theorem ok91 : SignCertificate.Excludes 32 6 pos88 neg90 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf91 thresholdOK eq88 checked91
private noncomputable def box666 : List (Fin 33) := [2,3,7,16,26,28,32]
private noncomputable def box667 : List (Fin 33) := [2,3,6,21,23,29,32]
private noncomputable def box668 : List (Fin 33) := [1,13,17,18,21,23,25]
private noncomputable def box669 : List (Fin 33) := [1,13,15,16,19,21,30]
private noncomputable def box670 : List (Fin 33) := [1,10,11,21,22,23,29]
private noncomputable def box671 : List (Fin 33) := [3,4,11,16,19,27,31]
private noncomputable def box672 : List (Fin 33) := [6,9,11,14,15,23,27]
private noncomputable def box673 : List (Fin 33) := [0,6,15,20,21,25,31]
private noncomputable def box674 : List (Fin 33) := [0,6,16,18,22,25,31]
private noncomputable def box675 : List (Fin 33) := [0,7,8,19,22,28,32]
private noncomputable def box676 : List (Fin 33) := [0,7,9,15,21,31,32]
private noncomputable def box677 : List (Fin 33) := [0,7,9,22,23,27,31]
private noncomputable def box678 : List (Fin 33) := [5,6,10,12,18,26,30]
private noncomputable def box679 : List (Fin 33) := [2,5,10,18,20,28,30]
private noncomputable def box680 : List (Fin 33) := [5,8,10,15,17,20,30]
private noncomputable def box681 : List (Fin 33) := [5,6,9,13,20,25,29]
private noncomputable def box682 : List (Fin 33) := [2,11,12,17,19,24,26]
private noncomputable def box683 : List (Fin 33) := [1,2,10,19,24,29,32]
private noncomputable def box684 : List (Fin 33) := [2,9,12,14,20,24,29]
private noncomputable def box685 : List (Fin 33) := [1,4,9,20,23,26,32]
private noncomputable def box686 : List (Fin 33) := [0,2,11,20,24,31,32]
private noncomputable def box687 : List (Fin 33) := [1,2,9,19,24,30,32]
private noncomputable def box688 : List (Fin 33) := [4,8,12,14,17,21,29]
private noncomputable def leaf92 : SignCertificate.Tree 33 := .leaf [(16434,box666),(957,box667),(15543,box668),(3696,box669),(4752,box670),(20724,box671),(5511,box672),(4422,box673),(924,box674),(1419,box675),(693,box676),(6864,box677),(19569,box678),(957,box679),(4488,box680),(16269,box681),(2640,box682),(8349,box683),(3003,box684),(4488,box685),(4488,box686),(1287,box687),(12903,box688),(19305,box22)] [] 38115
private theorem checked92 : leaf92.checkCount tally 6 906192 mask90 pos90 neg69 := by decide +kernel
private theorem ok92 : SignCertificate.Excludes 32 6 pos90 neg69 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf92 thresholdOK eq90 checked92
private theorem ok90 : SignCertificate.Excludes 32 6 pos88 neg69 := SignCertificate.splitExcludes box639 (by decide) ok92 ok91
private theorem ok88 : SignCertificate.Excludes 32 6 pos86 neg69 := SignCertificate.splitExcludes box614 (by decide) ok90 ok89
private theorem ok86 : SignCertificate.Excludes 32 6 pos84 neg69 := SignCertificate.splitExcludes box591 (by decide) ok88 ok87
private theorem ok84 : SignCertificate.Excludes 32 6 pos82 neg69 := SignCertificate.splitExcludes box572 (by decide) ok86 ok85
private theorem ok82 : SignCertificate.Excludes 32 6 pos80 neg69 := SignCertificate.splitExcludes box548 (by decide) ok84 ok83
private theorem ok80 : SignCertificate.Excludes 32 6 pos78 neg69 := SignCertificate.splitExcludes box535 (by decide) ok82 ok81
private theorem ok78 : SignCertificate.Excludes 32 6 pos76 neg69 := SignCertificate.splitExcludes box519 (by decide) ok80 ok79
private theorem ok76 : SignCertificate.Excludes 32 6 pos74 neg69 := SignCertificate.splitExcludes box510 (by decide) ok78 ok77
private theorem ok74 : SignCertificate.Excludes 32 6 pos72 neg69 := SignCertificate.splitExcludes box498 (by decide) ok76 ok75
private theorem ok72 : SignCertificate.Excludes 32 6 pos70 neg69 := SignCertificate.splitExcludes box486 (by decide) ok74 ok73
private theorem ok70 : SignCertificate.Excludes 32 6 pos67 neg69 := SignCertificate.splitExcludes box466 (by decide) ok72 ok71
private noncomputable def box689 : List (Fin 33) := [1,7,11,16,18,23,26]
private noncomputable def pos93 := box689 :: pos69
private noncomputable def neg93 := box689 :: neg4
private noncomputable def mask93 := fullMask 1 box689 ||| mask69
private theorem eq93 : fullUnion 1 pos93 = mask93 := congrArg (fun a => fullMask 1 box689 ||| a) eq69
private noncomputable def box690 : List (Fin 33) := [2,6,9,16,24,28,32]
private noncomputable def box691 : List (Fin 33) := [3,6,12,14,20,27,32]
private noncomputable def box692 : List (Fin 33) := [3,6,10,14,20,29,32]
private noncomputable def box693 : List (Fin 33) := [4,5,10,16,24,27,31]
private noncomputable def box694 : List (Fin 33) := [4,5,10,18,20,27,32]
private noncomputable def box695 : List (Fin 33) := [4,5,10,19,22,25,32]
private noncomputable def box696 : List (Fin 33) := [2,5,8,18,25,30,32]
private noncomputable def box697 : List (Fin 33) := [2,8,9,15,22,28,32]
private noncomputable def box698 : List (Fin 33) := [4,8,9,15,22,28,30]
private noncomputable def box699 : List (Fin 33) := [2,5,12,18,22,28,31]
private noncomputable def box700 : List (Fin 33) := [3,5,10,17,22,29,31]
private noncomputable def box701 : List (Fin 33) := [2,4,9,19,25,30,32]
private noncomputable def box702 : List (Fin 33) := [4,6,10,18,20,29,30]
private noncomputable def box703 : List (Fin 33) := [4,5,12,18,22,27,30]
private noncomputable def box704 : List (Fin 33) := [5,6,9,14,25,27,31]
private noncomputable def box705 : List (Fin 33) := [4,6,10,14,20,30,31]
private noncomputable def leaf94 : SignCertificate.Tree 33 := .leaf [(165,box690),(4389,box689),(3960,box22),(1452,box691),(264,box692),(66,box693),(33,box694),(66,box695),(165,box696),(33,box697),(33,box698),(396,box699),(1749,box700),(1287,box701),(330,box702),(693,box703),(297,box704),(957,box705)] [] 3465
private theorem checked94 : leaf94.checkCount tally 6 906192 mask69 pos69 neg93 := by decide +kernel
private theorem ok94 : SignCertificate.Excludes 32 6 pos69 neg93 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf94 thresholdOK eq69 checked94
private noncomputable def box706 : List (Fin 33) := [1,5,9,14,18,26,31]
private noncomputable def pos95 := box706 :: pos93
private noncomputable def neg95 := box706 :: neg4
private noncomputable def mask95 := fullMask 1 box706 ||| mask93
private theorem eq95 : fullUnion 1 pos95 = mask95 := congrArg (fun a => fullMask 1 box706 ||| a) eq93
private noncomputable def box707 : List (Fin 33) := [4,7,11,19,21,23,30]
private noncomputable def box708 : List (Fin 33) := [3,7,12,16,20,27,30]
private noncomputable def box709 : List (Fin 33) := [3,7,15,17,21,25,29]
private noncomputable def box710 : List (Fin 33) := [2,4,11,16,24,29,32]
private noncomputable def box711 : List (Fin 33) := [3,6,12,18,22,28,29]
private noncomputable def box712 : List (Fin 33) := [4,7,11,17,22,25,29]
private noncomputable def box713 : List (Fin 33) := [3,9,12,17,20,25,29]
private noncomputable def box714 : List (Fin 33) := [3,10,12,17,20,23,30]
private noncomputable def box715 : List (Fin 33) := [2,4,11,19,25,27,32]
private noncomputable def box716 : List (Fin 33) := [3,6,12,17,22,26,30]
private noncomputable def box717 : List (Fin 33) := [2,6,12,17,22,25,32]
private noncomputable def leaf96 : SignCertificate.Tree 33 := .leaf [(363,box706),(231,box22),(132,box707),(33,box708),(33,box709),(33,box710),(33,box711),(33,box712),(66,box713),(33,box714),(33,box715),(33,box716),(33,box717)] [] 231
private theorem checked96 : leaf96.checkCount tally 6 906192 mask93 pos93 neg95 := by decide +kernel
private theorem ok96 : SignCertificate.Excludes 32 6 pos93 neg95 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf96 thresholdOK eq93 checked96
private noncomputable def box718 : List (Fin 33) := [1,4,6,17,23,25,31]
private noncomputable def pos97 := box718 :: pos95
private noncomputable def neg97 := box718 :: neg4
private noncomputable def mask97 := fullMask 1 box718 ||| mask95
private theorem eq97 : fullUnion 1 pos97 = mask97 := congrArg (fun a => fullMask 1 box718 ||| a) eq95
private noncomputable def box719 : List (Fin 33) := [5,7,11,16,19,27,29]
private noncomputable def box720 : List (Fin 33) := [3,10,12,14,20,26,30]
private noncomputable def box721 : List (Fin 33) := [3,10,11,16,19,26,30]
private noncomputable def box722 : List (Fin 33) := [2,7,11,19,20,25,32]
private noncomputable def box723 : List (Fin 33) := [7,9,12,18,20,22,27]
private noncomputable def box724 : List (Fin 33) := [2,9,14,18,20,26,29]
private noncomputable def box725 : List (Fin 33) := [3,5,11,17,20,27,32]
private noncomputable def box726 : List (Fin 33) := [7,10,11,14,19,22,30]
private noncomputable def leaf98 : SignCertificate.Tree 33 := .leaf [(363,box718),(363,box22),(66,box719),(165,box720),(33,box721),(66,box722),(66,box723),(33,box724),(33,box725),(33,box726)] [(132,box465)] 231
private theorem checked98 : leaf98.checkCount tally 6 906192 mask95 pos95 neg97 := by decide +kernel
private theorem ok98 : SignCertificate.Excludes 32 6 pos95 neg97 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf98 thresholdOK eq95 checked98
private noncomputable def box727 : List (Fin 33) := [1,2,5,16,25,30,31]
private noncomputable def pos99 := box727 :: pos97
private noncomputable def neg99 := box727 :: neg4
private noncomputable def mask99 := fullMask 1 box727 ||| mask97
private theorem eq99 : fullUnion 1 pos99 = mask99 := congrArg (fun a => fullMask 1 box727 ||| a) eq97
private noncomputable def box728 : List (Fin 33) := [6,7,12,14,19,26,29]
private noncomputable def box729 : List (Fin 33) := [4,6,11,16,18,25,32]
private noncomputable def box730 : List (Fin 33) := [4,9,10,12,20,26,32]
private noncomputable def box731 : List (Fin 33) := [3,9,11,13,18,27,32]
private noncomputable def box732 : List (Fin 33) := [3,7,10,14,22,25,32]
private noncomputable def box733 : List (Fin 33) := [4,9,12,18,19,22,29]
private noncomputable def box734 : List (Fin 33) := [3,6,12,18,20,23,32]
private noncomputable def box735 : List (Fin 33) := [3,9,12,14,19,23,32]
private noncomputable def box736 : List (Fin 33) := [7,9,11,16,19,25,27]
private noncomputable def box737 : List (Fin 33) := [4,9,14,17,20,23,27]
private noncomputable def box738 : List (Fin 33) := [6,10,11,17,20,23,27]
private noncomputable def box739 : List (Fin 33) := [3,7,11,17,22,26,29]
private noncomputable def box740 : List (Fin 33) := [6,7,10,14,19,23,32]
private noncomputable def box741 : List (Fin 33) := [4,7,11,16,19,27,29]
private noncomputable def box742 : List (Fin 33) := [3,8,10,14,19,27,32]
private noncomputable def leaf100 : SignCertificate.Tree 33 := .leaf [(693,box727),(693,box22),(132,box728),(66,box729),(66,box730),(33,box731),(231,box732),(297,box733),(165,box734),(33,box735),(33,box736),(165,box737),(297,box738),(165,box739),(33,box740),(99,box741),(66,box742)] [] 693
private theorem checked100 : leaf100.checkCount tally 6 906192 mask97 pos97 neg99 := by decide +kernel
private theorem ok100 : SignCertificate.Excludes 32 6 pos97 neg99 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf100 thresholdOK eq97 checked100
private noncomputable def box743 : List (Fin 33) := [2,5,10,16,18,22,30]
private noncomputable def pos101 := box743 :: pos99
private noncomputable def neg101 := box743 :: neg4
private noncomputable def mask101 := fullMask 1 box743 ||| mask99
private theorem eq101 : fullUnion 1 pos101 = mask101 := congrArg (fun a => fullMask 1 box743 ||| a) eq99
private noncomputable def box744 : List (Fin 33) := [3,4,9,20,25,27,32]
private noncomputable def box745 : List (Fin 33) := [1,4,16,20,24,27,32]
private noncomputable def box746 : List (Fin 33) := [4,7,9,12,25,26,32]
private noncomputable def box747 : List (Fin 33) := [3,7,12,17,22,24,29]
private noncomputable def box748 : List (Fin 33) := [3,7,14,17,19,26,29]
private noncomputable def box749 : List (Fin 33) := [4,7,11,14,20,27,29]
private noncomputable def box750 : List (Fin 33) := [1,7,12,16,23,27,32]
private noncomputable def box751 : List (Fin 33) := [1,7,11,20,25,27,31]
private noncomputable def box752 : List (Fin 33) := [1,6,9,20,24,29,32]
private noncomputable def box753 : List (Fin 33) := [3,9,11,12,24,25,32]
private noncomputable def box754 : List (Fin 33) := [3,11,12,14,19,27,29]
private noncomputable def box755 : List (Fin 33) := [4,6,12,14,19,26,31]
private noncomputable def leaf102 : SignCertificate.Tree 33 := .leaf [(1452,box22),(1617,box743),(297,box744),(33,box745),(99,box746),(132,box747),(66,box748),(264,box749),(264,box750),(231,box751),(330,box752),(132,box753),(66,box754),(462,box755)] [] 1155
private theorem checked102 : leaf102.checkCount tally 6 906192 mask99 pos99 neg101 := by decide +kernel
private theorem ok102 : SignCertificate.Excludes 32 6 pos99 neg101 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf102 thresholdOK eq99 checked102
private noncomputable def box756 : List (Fin 33) := [4,7,12,14,16,18,23]
private noncomputable def pos103 := box756 :: pos101
private noncomputable def neg103 := box756 :: neg4
private noncomputable def mask103 := fullMask 1 box756 ||| mask101
private theorem eq103 : fullUnion 1 pos103 = mask103 := congrArg (fun a => fullMask 1 box756 ||| a) eq101
private noncomputable def box757 : List (Fin 33) := [1,6,10,19,25,29,31]
private noncomputable def box758 : List (Fin 33) := [2,5,11,17,21,27,32]
private noncomputable def box759 : List (Fin 33) := [3,9,10,19,20,24,30]
private noncomputable def box760 : List (Fin 33) := [3,6,9,20,25,26,30]
private noncomputable def box761 : List (Fin 33) := [2,3,10,18,27,31,32]
private noncomputable def box762 : List (Fin 33) := [2,5,8,20,26,30,31]
private noncomputable def box763 : List (Fin 33) := [1,9,11,19,22,29,30]
private noncomputable def box764 : List (Fin 33) := [3,5,10,16,25,27,31]
private noncomputable def box765 : List (Fin 33) := [1,3,15,20,24,29,32]
private noncomputable def leaf104 : SignCertificate.Tree 33 := .leaf [(231,box756),(132,box757),(231,box22),(165,box758),(33,box759),(99,box760),(33,box761),(33,box762),(66,box763),(33,box764),(33,box765)] [] 231
private theorem checked104 : leaf104.checkCount tally 6 906192 mask101 pos101 neg103 := by decide +kernel
private theorem ok104 : SignCertificate.Excludes 32 6 pos101 neg103 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf104 thresholdOK eq101 checked104
private noncomputable def box766 : List (Fin 33) := [1,4,13,14,18,25,30]
private noncomputable def pos105 := box766 :: pos103
private noncomputable def neg105 := box766 :: neg4
private noncomputable def mask105 := fullMask 1 box766 ||| mask103
private theorem eq105 : fullUnion 1 pos105 = mask105 := congrArg (fun a => fullMask 1 box766 ||| a) eq103
private noncomputable def box767 : List (Fin 33) := [5,9,10,12,19,23,32]
private noncomputable def box768 : List (Fin 33) := [3,6,10,20,23,26,29]
private noncomputable def box769 : List (Fin 33) := [3,6,10,15,19,27,32]
private noncomputable def box770 : List (Fin 33) := [2,6,11,17,23,27,30]
private noncomputable def box771 : List (Fin 33) := [6,7,9,12,20,27,31]
private noncomputable def box772 : List (Fin 33) := [2,6,9,17,25,27,31]
private noncomputable def box773 : List (Fin 33) := [4,7,10,12,21,27,31]
private noncomputable def box774 : List (Fin 33) := [2,5,11,18,20,27,32]
private noncomputable def box775 : List (Fin 33) := [5,7,11,17,19,23,29]
private noncomputable def box776 : List (Fin 33) := [3,5,9,17,22,26,32]
private noncomputable def box777 : List (Fin 33) := [3,5,11,17,22,26,31]
private noncomputable def box778 : List (Fin 33) := [2,6,10,18,22,25,32]
private noncomputable def box779 : List (Fin 33) := [2,10,11,16,22,26,29]
private noncomputable def box780 : List (Fin 33) := [1,7,11,18,23,27,31]
private noncomputable def box781 : List (Fin 33) := [3,5,12,19,22,27,29]
private noncomputable def box782 : List (Fin 33) := [3,7,10,12,23,28,31]
private noncomputable def box783 : List (Fin 33) := [6,9,10,17,19,22,29]
private noncomputable def box784 : List (Fin 33) := [2,6,12,20,22,27,29]
private noncomputable def box785 : List (Fin 33) := [3,7,9,12,20,29,32]
private noncomputable def box786 : List (Fin 33) := [2,9,11,16,19,26,31]
private noncomputable def leaf106 : SignCertificate.Tree 33 := .leaf [(495,box767),(1848,box22),(1683,box766),(429,box768),(363,box237),(66,box769),(165,box770),(231,box771),(132,box772),(165,box773),(132,box774),(396,box775),(33,box776),(726,box777),(429,box778),(33,box779),(165,box780),(66,box781),(198,box782),(33,box783),(363,box784),(330,box785),(231,box786)] [] 1848
private theorem checked106 : leaf106.checkCount tally 6 906192 mask103 pos103 neg105 := by decide +kernel
private theorem ok106 : SignCertificate.Excludes 32 6 pos103 neg105 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf106 thresholdOK eq103 checked106
private noncomputable def box787 : List (Fin 33) := [2,3,10,14,18,27,32]
private noncomputable def pos107 := box787 :: pos105
private noncomputable def neg107 := box787 :: neg4
private noncomputable def mask107 : Nat := unionDigits% 33 1 1 mask69 [1,7,11,16,18,23,26] [1,5,9,14,18,26,31] [1,4,6,17,23,25,31] [1,2,5,16,25,30,31] [2,5,10,16,18,22,30] [4,7,12,14,16,18,23] [1,4,13,14,18,25,30] [2,3,10,14,18,27,32]
private theorem cached107 : fullMask 1 box787 ||| mask105 = mask107 := by decide +kernel
private theorem eq107 : fullUnion 1 pos107 = mask107 := (congrArg (fun a => fullMask 1 box787 ||| a) eq105).trans cached107
private noncomputable def box788 : List (Fin 33) := [2,7,11,20,22,26,29]
private noncomputable def box789 : List (Fin 33) := [4,5,12,17,23,26,29]
private noncomputable def box790 : List (Fin 33) := [4,6,11,16,20,23,31]
private noncomputable def box791 : List (Fin 33) := [4,6,12,17,20,23,30]
private noncomputable def box792 : List (Fin 33) := [1,9,12,16,22,26,31]
private noncomputable def box793 : List (Fin 33) := [1,7,11,18,21,26,32]
private noncomputable def box794 : List (Fin 33) := [5,6,9,16,22,25,30]
private noncomputable def box795 : List (Fin 33) := [1,6,9,19,26,29,31]
private noncomputable def box796 : List (Fin 33) := [4,6,9,18,20,25,31]
private noncomputable def box797 : List (Fin 33) := [5,6,12,16,19,25,29]
private noncomputable def box798 : List (Fin 33) := [3,7,11,17,19,26,30]
private noncomputable def box799 : List (Fin 33) := [5,7,11,17,20,26,27]
private noncomputable def box800 : List (Fin 33) := [5,7,10,17,20,23,29]
private noncomputable def box801 : List (Fin 33) := [4,7,9,19,20,23,31]
private noncomputable def box802 : List (Fin 33) := [4,7,9,15,22,25,30]
private noncomputable def box803 : List (Fin 33) := [4,7,12,15,19,23,30]
private noncomputable def box804 : List (Fin 33) := [2,7,9,18,23,26,31]
private noncomputable def box805 : List (Fin 33) := [4,6,11,17,22,23,30]
private noncomputable def box806 : List (Fin 33) := [1,5,11,19,25,28,31]
private noncomputable def leaf108 : SignCertificate.Tree 33 := .leaf [(33,box788),(528,box22),(396,box787),(33,box789),(33,box790),(198,box791),(132,box792),(66,box793),(66,box794),(33,box795),(33,box796),(66,box797),(66,box798),(66,box799),(66,box800),(33,box801),(66,box802),(33,box803),(33,box804),(33,box805),(165,box806)] [] 462
private theorem checked108 : leaf108.checkCount tally 6 906192 mask105 pos105 neg107 := by decide +kernel
private theorem ok108 : SignCertificate.Excludes 32 6 pos105 neg107 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf108 thresholdOK eq105 checked108
private noncomputable def box807 : List (Fin 33) := [4,7,10,12,17,23,30]
private noncomputable def pos109 := box807 :: pos107
private noncomputable def neg109 := box807 :: neg4
private noncomputable def mask109 := fullMask 1 box807 ||| mask107
private theorem eq109 : fullUnion 1 pos109 = mask109 := congrArg (fun a => fullMask 1 box807 ||| a) eq107
private noncomputable def box808 : List (Fin 33) := [2,6,15,16,20,25,31]
private noncomputable def box809 : List (Fin 33) := [1,6,10,19,25,27,31]
private noncomputable def box810 : List (Fin 33) := [1,6,11,16,23,27,32]
private noncomputable def box811 : List (Fin 33) := [2,5,12,19,21,26,31]
private noncomputable def box812 : List (Fin 33) := [3,7,11,17,19,26,29]
private noncomputable def box813 : List (Fin 33) := [3,7,11,18,22,23,29]
private noncomputable def box814 : List (Fin 33) := [3,9,11,16,20,23,29]
private noncomputable def box815 : List (Fin 33) := [3,6,9,18,20,26,31]
private noncomputable def box816 : List (Fin 33) := [2,4,11,18,25,27,31]
private noncomputable def box817 : List (Fin 33) := [3,6,11,19,20,26,29]
private noncomputable def box818 : List (Fin 33) := [3,5,11,18,24,26,29]
private noncomputable def box819 : List (Fin 33) := [3,6,14,16,19,25,30]
private noncomputable def box820 : List (Fin 33) := [1,5,15,18,22,27,31]
private noncomputable def box821 : List (Fin 33) := [2,5,14,16,20,26,32]
private noncomputable def box822 : List (Fin 33) := [2,5,9,18,22,27,32]
private noncomputable def box823 : List (Fin 33) := [2,5,11,17,22,27,31]
private noncomputable def box824 : List (Fin 33) := [1,5,11,20,22,27,32]
private noncomputable def box825 : List (Fin 33) := [1,9,12,16,20,25,32]
private noncomputable def box826 : List (Fin 33) := [1,3,13,19,24,29,32]
private noncomputable def box827 : List (Fin 33) := [1,6,12,18,22,27,31]
private noncomputable def box828 : List (Fin 33) := [1,9,11,14,19,29,32]
private noncomputable def leaf110 : SignCertificate.Tree 33 := .leaf [(297,box808),(1056,box809),(165,box810),(231,box811),(6204,box22),(363,box812),(132,box813),(198,box814),(4356,box807),(1287,box815),(495,box816),(1254,box817),(165,box818),(561,box819),(396,box820),(1551,box821),(1485,box822),(792,box823),(231,box824),(33,box825),(891,box826),(231,box827),(495,box828)] [] 4851
private theorem checked110 : leaf110.checkCount tally 6 906192 mask107 pos107 neg109 := by decide +kernel
private theorem ok110 : SignCertificate.Excludes 32 6 pos107 neg109 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf110 thresholdOK eq107 checked110
private noncomputable def box829 : List (Fin 33) := [2,4,13,18,23,25,30]
private noncomputable def box830 : List (Fin 33) := [2,4,12,20,22,27,29]
private noncomputable def box831 : List (Fin 33) := [2,4,12,18,20,27,31]
private noncomputable def box832 : List (Fin 33) := [2,3,13,18,23,25,32]
private noncomputable def box833 : List (Fin 33) := [2,8,10,11,23,28,31]
private noncomputable def box834 : List (Fin 33) := [4,6,7,10,22,31,32]
private noncomputable def box835 : List (Fin 33) := [4,5,9,11,23,30,31]
private noncomputable def box836 : List (Fin 33) := [1,5,9,19,23,26,32]
private noncomputable def box837 : List (Fin 33) := [1,5,9,17,23,27,32]
private noncomputable def box838 : List (Fin 33) := [1,5,10,17,22,29,31]
private noncomputable def box839 : List (Fin 33) := [6,10,12,15,17,22,25]
private noncomputable def box840 : List (Fin 33) := [0,9,12,15,22,26,32]
private noncomputable def box841 : List (Fin 33) := [3,7,8,18,19,26,31]
private noncomputable def box842 : List (Fin 33) := [2,5,11,19,20,25,31]
private noncomputable def box843 : List (Fin 33) := [2,6,11,14,20,27,31]
private noncomputable def box844 : List (Fin 33) := [2,7,11,15,20,26,30]
private noncomputable def box845 : List (Fin 33) := [3,6,11,16,20,25,29]
private noncomputable def box846 : List (Fin 33) := [2,7,12,14,19,28,30]
private noncomputable def box847 : List (Fin 33) := [4,7,10,14,19,25,30]
private noncomputable def box848 : List (Fin 33) := [4,7,11,14,19,24,30]
private noncomputable def box849 : List (Fin 33) := [1,7,9,14,19,30,32]
private noncomputable def leaf111 : SignCertificate.Tree 33 := .leaf [(759,box829),(528,box830),(792,box831),(726,box832),(33,box833),(33,box834),(396,box835),(297,box836),(1716,box837),(1221,box838),(1683,box839),(462,box840),(3465,box22),(792,box841),(297,box842),(363,box843),(231,box844),(2178,box845),(429,box846),(957,box847),(462,box848),(693,box849)] [] 3927
private theorem checked111 : leaf111.checkCount tally 6 906192 mask109 pos109 neg4 := by decide +kernel
private theorem ok111 : SignCertificate.Excludes 32 6 pos109 neg4 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf111 thresholdOK eq109 checked111
private theorem ok109 : SignCertificate.Excludes 32 6 pos107 neg4 := SignCertificate.splitExcludes box807 (by decide) ok111 ok110
private theorem ok107 : SignCertificate.Excludes 32 6 pos105 neg4 := SignCertificate.splitExcludes box787 (by decide) ok109 ok108
private theorem ok105 : SignCertificate.Excludes 32 6 pos103 neg4 := SignCertificate.splitExcludes box766 (by decide) ok107 ok106
private theorem ok103 : SignCertificate.Excludes 32 6 pos101 neg4 := SignCertificate.splitExcludes box756 (by decide) ok105 ok104
private theorem ok101 : SignCertificate.Excludes 32 6 pos99 neg4 := SignCertificate.splitExcludes box743 (by decide) ok103 ok102
private theorem ok99 : SignCertificate.Excludes 32 6 pos97 neg4 := SignCertificate.splitExcludes box727 (by decide) ok101 ok100
private theorem ok97 : SignCertificate.Excludes 32 6 pos95 neg4 := SignCertificate.splitExcludes box718 (by decide) ok99 ok98
private theorem ok95 : SignCertificate.Excludes 32 6 pos93 neg4 := SignCertificate.splitExcludes box706 (by decide) ok97 ok96
private theorem ok93 : SignCertificate.Excludes 32 6 pos69 neg4 := SignCertificate.splitExcludes box689 (by decide) ok95 ok94
private theorem ok69 : SignCertificate.Excludes 32 6 pos67 neg4 := SignCertificate.splitExcludes box465 (by decide) ok93 ok70
private theorem ok67 : SignCertificate.Excludes 32 6 pos65 neg4 := SignCertificate.splitExcludes box453 (by decide) ok69 ok68
private theorem ok65 : SignCertificate.Excludes 32 6 pos63 neg4 := SignCertificate.splitExcludes box449 (by decide) ok67 ok66
private theorem ok63 : SignCertificate.Excludes 32 6 pos23 neg4 := SignCertificate.splitExcludes box441 (by decide) ok65 ok64
private theorem ok23 : SignCertificate.Excludes 32 6 pos21 neg4 := SignCertificate.splitExcludes box109 (by decide) ok63 ok24
private theorem ok21 : SignCertificate.Excludes 32 6 pos19 neg4 := SignCertificate.splitExcludes box104 (by decide) ok23 ok22
private theorem ok19 : SignCertificate.Excludes 32 6 pos17 neg4 := SignCertificate.splitExcludes box88 (by decide) ok21 ok20
private theorem ok17 : SignCertificate.Excludes 32 6 pos15 neg4 := SignCertificate.splitExcludes box79 (by decide) ok19 ok18
private theorem ok15 : SignCertificate.Excludes 32 6 pos13 neg4 := SignCertificate.splitExcludes box71 (by decide) ok17 ok16
private theorem ok13 : SignCertificate.Excludes 32 6 pos11 neg4 := SignCertificate.splitExcludes box61 (by decide) ok15 ok14
private theorem ok11 : SignCertificate.Excludes 32 6 pos9 neg4 := SignCertificate.splitExcludes box52 (by decide) ok13 ok12
private theorem ok9 : SignCertificate.Excludes 32 6 pos7 neg4 := SignCertificate.splitExcludes box44 (by decide) ok11 ok10
private theorem ok7 : SignCertificate.Excludes 32 6 pos5 neg4 := SignCertificate.splitExcludes box34 (by decide) ok9 ok8
private theorem ok5 : SignCertificate.Excludes 32 6 pos2 neg4 := SignCertificate.splitExcludes box23 (by decide) ok7 ok6
private noncomputable def box850 : List (Fin 33) := [1,4,8,12,15,19,23]
private noncomputable def pos112 := box850 :: pos4
private noncomputable def neg112 := box850 :: seedNeg
private noncomputable def mask112 := fullMask 1 box850 ||| mask4
private theorem eq112 : fullUnion 1 pos112 = mask112 := congrArg (fun a => fullMask 1 box850 ||| a) eq4
private noncomputable def box851 : List (Fin 33) := [0,27,28,29,30,31,32]
private noncomputable def leaf113 : SignCertificate.Tree 33 := .leaf [(231,box851),(858,box850)] [] 231
private theorem checked113 : leaf113.checkCount tally 6 906192 mask4 pos4 neg112 := by decide +kernel
private theorem ok113 : SignCertificate.Excludes 32 6 pos4 neg112 := SignCertificate.excludesBlocks (pairs:=2136024) (steps:=5) leaf113 thresholdOK eq4 checked113
private theorem ok112 : SignCertificate.Excludes 32 6 pos4 seedNeg := SignCertificate.splitExcludes box850 (by decide) region4 ok113
private theorem ok4 : SignCertificate.Excludes 32 6 pos2 seedNeg := SignCertificate.splitExcludes box22 (by decide) ok112 ok5
private theorem ok2 : SignCertificate.Excludes 32 6 pos0 seedNeg := SignCertificate.splitExcludes box9 (by decide) ok4 ok3
private theorem ok0 : SignCertificate.Excludes 32 6 seedPos seedNeg := SignCertificate.splitExcludes box0 (by decide) ok2 ok1

theorem region5 : SignCertificate.Excludes 32 6 [] [] := ok0

end MMSConjecture.N33K7
