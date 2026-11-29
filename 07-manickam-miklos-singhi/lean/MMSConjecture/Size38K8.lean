import MMSConjecture.Extension
import MMSConjecture.Fours

namespace MMSConjecture

theorem size_38_8 : MMSHolds 38 8 :=
  mms_scale (n:=19) (k:=4) (d:=2) (by decide) (by decide) (by decide) (mms_fours (by decide))

end MMSConjecture
