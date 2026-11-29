import MMSConjecture.Extension
import MMSConjecture.Triples

namespace MMSConjecture

theorem size_28_6 : MMSHolds 28 6 :=
  mms_scale (n:=14) (k:=3) (d:=2) (by decide) (by decide) (by decide) (mms_triples (by decide))

end MMSConjecture
