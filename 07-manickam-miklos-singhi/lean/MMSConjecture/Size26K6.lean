import MMSConjecture.Extension
import MMSConjecture.Triples

namespace MMSConjecture

theorem size_26_6 : MMSHolds 26 6 :=
  mms_scale (n:=13) (k:=3) (d:=2) (by decide) (by decide) (by decide) (mms_triples (by decide))

end MMSConjecture
