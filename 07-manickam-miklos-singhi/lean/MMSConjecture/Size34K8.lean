import MMSConjecture.Extension
import MMSConjecture.Fours

namespace MMSConjecture

theorem size_34_8 : MMSHolds 34 8 :=
  mms_scale (n:=17) (k:=4) (d:=2) (by decide) (by decide) (by decide) (mms_fours (by decide))

end MMSConjecture
