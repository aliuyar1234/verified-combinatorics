import MMSConjecture.Extension
import MMSConjecture.Pairs

namespace MMSConjecture

theorem size_27_6 : MMSHolds 27 6 :=
  mms_scale (n:=9) (k:=2) (d:=3) (by decide) (by decide) (by decide) (mms_pairs (by decide))

end MMSConjecture
