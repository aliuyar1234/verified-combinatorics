import GracefulTrees.RoundSix.Cover000
import GracefulTrees.RoundSix.Cover001
import GracefulTrees.RoundSix.Cover002
import GracefulTrees.RoundSix.Cover003
import GracefulTrees.RoundSix.Cover010
import GracefulTrees.RoundSix.Cover011
import GracefulTrees.RoundSix.Cover012
import GracefulTrees.RoundSix.Cover013
import GracefulTrees.RoundSix.Cover020
import GracefulTrees.RoundSix.Cover021
import GracefulTrees.RoundSix.Cover022
import GracefulTrees.RoundSix.Cover023
import GracefulTrees.RoundSix.Cover030
import GracefulTrees.RoundSix.Cover031
import GracefulTrees.RoundSix.Cover032
import GracefulTrees.RoundSix.Cover033
import GracefulTrees.RoundSix.Cover100
import GracefulTrees.RoundSix.Cover101
import GracefulTrees.RoundSix.Cover102
import GracefulTrees.RoundSix.Cover103
import GracefulTrees.RoundSix.Cover110
import GracefulTrees.RoundSix.Cover111
import GracefulTrees.RoundSix.Cover112
import GracefulTrees.RoundSix.Cover113
import GracefulTrees.RoundSix.Cover120
import GracefulTrees.RoundSix.Cover121
import GracefulTrees.RoundSix.Cover122
import GracefulTrees.RoundSix.Cover123
import GracefulTrees.RoundSix.Cover130
import GracefulTrees.RoundSix.Cover131
import GracefulTrees.RoundSix.Cover132
import GracefulTrees.RoundSix.Cover133
import GracefulTrees.RoundSix.Cover200
import GracefulTrees.RoundSix.Cover201
import GracefulTrees.RoundSix.Cover202
import GracefulTrees.RoundSix.Cover203
import GracefulTrees.RoundSix.Cover210
import GracefulTrees.RoundSix.Cover211
import GracefulTrees.RoundSix.Cover212
import GracefulTrees.RoundSix.Cover213
import GracefulTrees.RoundSix.Cover220
import GracefulTrees.RoundSix.Cover221
import GracefulTrees.RoundSix.Cover222
import GracefulTrees.RoundSix.Cover223
import GracefulTrees.RoundSix.Cover230
import GracefulTrees.RoundSix.Cover231
import GracefulTrees.RoundSix.Cover232
import GracefulTrees.RoundSix.Cover233
import GracefulTrees.RoundSix.Cover300
import GracefulTrees.RoundSix.Cover301
import GracefulTrees.RoundSix.Cover302
import GracefulTrees.RoundSix.Cover303
import GracefulTrees.RoundSix.Cover310
import GracefulTrees.RoundSix.Cover311
import GracefulTrees.RoundSix.Cover312
import GracefulTrees.RoundSix.Cover313
import GracefulTrees.RoundSix.Cover320
import GracefulTrees.RoundSix.Cover321
import GracefulTrees.RoundSix.Cover322
import GracefulTrees.RoundSix.Cover323
import GracefulTrees.RoundSix.Cover330
import GracefulTrees.RoundSix.Cover331
import GracefulTrees.RoundSix.Cover332
import GracefulTrees.RoundSix.Cover333

namespace GracefulTrees
open RoundSix

private theorem residueCases (x : Nat) :
    (x : Int)=4*(x/4 : Nat)+0 ∨ (x : Int)=4*(x/4 : Nat)+1 ∨
    (x : Int)=4*(x/4 : Nat)+2 ∨ (x : Int)=4*(x/4 : Nat)+3 := by omega

set_option maxHeartbeats 0 in
private theorem sortedInternalZero {a b m c : Nat}
    (ha : 0<a) (hb : 0<b) (hm : 0<m) (hc : 0<c) (ord : a≤b)
    (hne : ¬(a=1 ∧ b=1 ∧ m=1 ∧ c=2)) :
    Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  rcases residueCases a with qa | qa | qa | qa
  · rcases residueCases b with qb | qb | qb | qb
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0000 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0001 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0002 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0003 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0010 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0011 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0012 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0013 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0020 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0021 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0022 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0023 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0030 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0031 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0032 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0033 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0100 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0101 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0102 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0103 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0110 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0111 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0112 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0113 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0120 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0121 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0122 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0123 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0130 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0131 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0132 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0133 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0200 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0201 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0202 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0203 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0210 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0211 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0212 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0213 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0220 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0221 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0222 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0223 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0230 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0231 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0232 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0233 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0300 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0301 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0302 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0303 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0310 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0311 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0312 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0313 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0320 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0321 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0322 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0323 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue0330 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0331 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0332 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue0333 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
  · rcases residueCases b with qb | qb | qb | qb
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1000 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1001 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1002 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1003 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1010 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1011 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1012 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1013 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1020 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1021 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1022 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1023 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1030 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1031 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1032 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1033 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1100 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1101 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1102 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1103 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1110 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1111 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1112 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1113 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1120 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1121 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1122 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1123 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1130 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1131 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1132 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1133 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1200 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1201 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1202 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1203 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1210 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1211 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1212 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1213 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1220 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1221 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1222 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1223 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1230 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1231 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1232 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1233 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1300 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1301 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1302 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1303 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1310 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1311 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1312 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1313 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1320 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1321 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1322 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1323 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue1330 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1331 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1332 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue1333 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
  · rcases residueCases b with qb | qb | qb | qb
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2000 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2001 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2002 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2003 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2010 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2011 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2012 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2013 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2020 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2021 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2022 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2023 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2030 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2031 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2032 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2033 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2100 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2101 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2102 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2103 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2110 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2111 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2112 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2113 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2120 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2121 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2122 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2123 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2130 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2131 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2132 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2133 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2200 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2201 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2202 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2203 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2210 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2211 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2212 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2213 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2220 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2221 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2222 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2223 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2230 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2231 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2232 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2233 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2300 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2301 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2302 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2303 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2310 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2311 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2312 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2313 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2320 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2321 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2322 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2323 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue2330 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2331 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2332 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue2333 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
  · rcases residueCases b with qb | qb | qb | qb
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3000 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3001 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3002 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3003 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3010 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3011 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3012 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3013 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3020 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3021 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3022 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3023 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3030 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3031 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3032 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3033 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3100 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3101 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3102 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3103 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3110 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3111 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3112 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3113 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3120 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3121 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3122 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3123 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3130 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3131 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3132 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3133 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3200 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3201 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3202 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3203 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3210 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3211 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3212 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3213 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3220 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3221 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3222 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3223 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3230 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3231 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3232 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3233 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
    · rcases residueCases m with qm | qm | qm | qm
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3300 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3301 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3302 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3303 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3310 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3311 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3312 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3313 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3320 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3321 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3322 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3323 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
      · rcases residueCases c with qc | qc | qc | qc
        · exact residue3330 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3331 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3332 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc
        · exact residue3333 a b m c (a/4 : Nat) (b/4 : Nat) (m/4 : Nat) (c/4 : Nat) ha hb hm hc ord hne qa qb qm qc

/-- Every positive three-arm spider admits the designated internal zero,
apart from the obstruction with exterior arms one, one and a one-two split. -/
theorem three_spider_internal_zero (a b m c : Nat)
    (ha : 0<a) (hb : 0<b) (hm : 0<m) (hc : 0<c)
    (hne : ¬(a=1 ∧ b=1 ∧ m=1 ∧ c=2)) :
    Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  by_cases sorted : a≤b
  · exact sortedInternalZero ha hb hm hc sorted hne
  · apply internalThreeSpider_swap hb ha hm
    exact sortedInternalZero hb ha hm hc (by omega) (by omega)

end GracefulTrees
