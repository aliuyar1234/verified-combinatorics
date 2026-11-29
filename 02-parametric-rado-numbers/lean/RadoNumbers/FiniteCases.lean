import RadoNumbers.Conj11Lower
import RadoNumbers.Conj12Lower
import RadoNumbers.FiniteCertificate

namespace RadoNumbers

set_option maxHeartbeats 0
set_option maxRecDepth 10000

local macro "check_aab " a:num b:num n:num file:str : tactic =>
  `(tactic| (
    refine ⟨conjecture_1_2_lower $a $b (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
    intro col
    change HasMonoSol3 $a $a $b $n col
    apply Classical.byContradiction
    intro h
    rado_refute h using (include_str $file)))

local macro "check_abb " a:num b:num n:num file:str : tactic =>
  `(tactic| (
    refine ⟨conjecture_1_1_lower $a $b (by decide) (by decide) (by decide) (by decide), ?_⟩
    intro col
    change HasMonoSol3 $a $b $b $n col
    apply Classical.byContradiction
    intro h
    rado_refute h using (include_str $file)))

theorem exact_aab_3_4 : IsRadoNumber3 3 3 4 108 := by
  check_aab 3 4 108 "Certificates/aab_3_4.json"

theorem exact_aab_3_5 : IsRadoNumber3 3 3 5 135 := by
  check_aab 3 5 135 "Certificates/aab_3_5.json"

theorem exact_aab_5_6 : IsRadoNumber3 5 5 6 750 := by
  check_aab 5 6 750 "Certificates/aab_5_6.json"

theorem exact_aab_5_7 : IsRadoNumber3 5 5 7 875 := by
  check_aab 5 7 875 "Certificates/aab_5_7.json"

theorem exact_aab_5_8 : IsRadoNumber3 5 5 8 1000 := by
  check_aab 5 8 1000 "Certificates/aab_5_8.json"

theorem exact_aab_5_9 : IsRadoNumber3 5 5 9 1125 := by
  check_aab 5 9 1125 "Certificates/aab_5_9.json"

theorem exact_abb_4_3 : IsRadoNumber3 4 3 3 109 := by
  check_abb 4 3 109 "Certificates/abb_4_3.json"

theorem exact_abb_5_3 : IsRadoNumber3 5 3 3 186 := by
  check_abb 5 3 186 "Certificates/abb_5_3.json"

end RadoNumbers
