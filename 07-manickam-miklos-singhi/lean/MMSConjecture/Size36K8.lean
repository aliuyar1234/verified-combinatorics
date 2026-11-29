import MMSConjecture.Extension
import MMSConjecture.Fours

namespace MMSConjecture

theorem size_36_8 : MMSHolds 36 8 :=
  mms_scale (n:=18) (k:=4) (d:=2) (by decide) (by decide) (by decide) (mms_fours (by decide))

end MMSConjecture
