import AntimagicTrees.LangfordTemplates

namespace AntimagicTrees

-- The finite certificate for each seed is checked by kernel reduction.
def langfordHook (d t : Nat) : Nat :=
  if (d % 2 = 1 ∧ (t % 4 = 0 ∨ t % 4 = 1)) ∨
      (d % 2 = 0 ∧ (t % 4 = 0 ∨ t % 4 = 3)) then 0 else 1

private def seed3_0 (s : Nat) : LangfordMatching 3 (12+4*s) 0 :=
  expandLangford 3 12 0 [⟨0,0,11,3,1⟩,⟨3,1,6,2,1⟩,⟨14,4,22,7,1⟩,⟨16,5,20,6,1⟩,⟨13,4,23,8,0⟩,⟨1,1,10,3,0⟩,⟨4,2,17,6,0⟩,⟨12,4,18,6,0⟩,⟨5,2,19,6,0⟩,⟨2,1,7,3,0⟩,⟨8,3,15,5,0⟩,⟨9,3,21,7,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed3_1 (s : Nat) : LangfordMatching 3 (9+4*s) 0 :=
  expandLangford 3 9 0 [⟨0,0,7,3,1⟩,⟨2,1,5,2,1⟩,⟨9,4,17,7,1⟩,⟨12,5,16,6,1⟩,⟨1,1,10,5,0⟩,⟨6,3,11,5,0⟩,⟨8,4,14,6,0⟩,⟨3,2,13,6,0⟩,⟨4,2,15,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed3_2 (s : Nat) : LangfordMatching 3 (10+4*s) 1 :=
  expandLangford 3 10 1 [⟨0,0,7,3,1⟩,⟨1,1,5,2,1⟩,⟨10,4,18,7,1⟩,⟨12,5,15,6,1⟩,⟨4,2,13,6,0⟩,⟨6,3,16,7,0⟩,⟨11,5,17,7,0⟩,⟨2,2,14,6,0⟩,⟨3,2,8,4,0⟩,⟨9,4,20,8,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed3_3 (s : Nat) : LangfordMatching 3 (11+4*s) 1 :=
  expandLangford 3 11 1 [⟨1,0,7,3,1⟩,⟨2,1,5,2,1⟩,⟨11,4,18,7,1⟩,⟨12,5,16,6,1⟩,⟨6,3,17,7,0⟩,⟨0,0,8,4,0⟩,⟨9,4,22,8,0⟩,⟨3,2,15,6,0⟩,⟨4,2,13,6,0⟩,⟨10,4,20,8,0⟩,⟨14,6,19,8,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed4_0 (s : Nat) : LangfordMatching 4 (12+4*s) 0 :=
  expandLangford 4 12 0 [⟨0,0,9,3,1⟩,⟨1,1,6,2,1⟩,⟨12,4,22,7,1⟩,⟨15,5,19,6,1⟩,⟨5,2,16,6,0⟩,⟨2,2,10,4,0⟩,⟨3,2,18,6,0⟩,⟨7,3,21,7,0⟩,⟨13,5,20,7,0⟩,⟨4,2,17,6,0⟩,⟨8,3,14,5,0⟩,⟨11,4,23,8,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed4_1 (s : Nat) : LangfordMatching 4 (13+4*s) 1 :=
  expandLangford 4 13 1 [⟨1,0,10,3,1⟩,⟨3,1,9,2,1⟩,⟨15,4,23,7,1⟩,⟨17,5,22,6,1⟩,⟨2,1,16,5,0⟩,⟨4,2,8,2,0⟩,⟨14,4,24,8,0⟩,⟨5,2,21,6,0⟩,⟨11,4,26,8,0⟩,⟨7,2,18,6,0⟩,⟨13,4,20,6,0⟩,⟨0,0,12,4,0⟩,⟨6,2,19,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed4_2 (s : Nat) : LangfordMatching 4 (14+4*s) 1 :=
  expandLangford 4 14 1 [⟨2,0,9,3,1⟩,⟨4,1,8,2,1⟩,⟨14,4,26,7,1⟩,⟨18,5,23,6,1⟩,⟨15,5,25,7,0⟩,⟨1,0,10,4,0⟩,⟨3,1,17,5,0⟩,⟨16,5,24,7,0⟩,⟨0,0,11,4,0⟩,⟨5,2,22,6,0⟩,⟨7,2,20,6,0⟩,⟨13,4,19,6,0⟩,⟨6,2,21,6,0⟩,⟨12,4,28,8,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed4_3 (s : Nat) : LangfordMatching 4 (11+4*s) 0 :=
  expandLangford 4 11 0 [⟨2,0,10,3,1⟩,⟨4,1,9,2,1⟩,⟨14,4,21,7,1⟩,⟨16,5,20,6,1⟩,⟨3,1,15,5,0⟩,⟨8,2,17,6,0⟩,⟨1,0,11,4,0⟩,⟨7,2,18,6,0⟩,⟨5,2,19,6,0⟩,⟨6,2,12,4,0⟩,⟨0,0,13,4,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed5_0 (s : Nat) : LangfordMatching 5 (16+4*s) 0 :=
  expandLangford 5 16 0 [⟨2,0,14,3,1⟩,⟨6,1,12,2,1⟩,⟨19,4,30,7,1⟩,⟨24,5,29,6,1⟩,⟨18,4,31,8,0⟩,⟨1,0,15,4,0⟩,⟨11,2,26,6,0⟩,⟨3,1,20,5,0⟩,⟨5,1,21,5,0⟩,⟨4,1,22,5,0⟩,⟨13,3,23,5,0⟩,⟨10,2,17,4,0⟩,⟨16,4,25,6,0⟩,⟨0,0,8,2,0⟩,⟨7,2,27,6,0⟩,⟨9,2,28,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed5_1 (s : Nat) : LangfordMatching 5 (13+4*s) 0 :=
  expandLangford 5 13 0 [⟨0,0,10,3,1⟩,⟨4,1,9,2,1⟩,⟨14,4,25,7,1⟩,⟨18,5,24,6,1⟩,⟨11,4,19,6,0⟩,⟨12,4,21,6,0⟩,⟨5,2,22,6,0⟩,⟨6,2,13,4,0⟩,⟨7,2,20,6,0⟩,⟨8,2,23,6,0⟩,⟨2,1,16,5,0⟩,⟨1,1,17,5,0⟩,⟨3,1,15,5,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed5_2 (s : Nat) : LangfordMatching 5 (14+4*s) 1 :=
  expandLangford 5 14 1 [⟨1,0,12,3,1⟩,⟨3,1,8,2,1⟩,⟨16,4,26,7,1⟩,⟨18,5,24,6,1⟩,⟨7,2,19,6,0⟩,⟨2,1,11,3,0⟩,⟨9,3,17,5,0⟩,⟨10,3,25,7,0⟩,⟨0,0,14,4,0⟩,⟨15,4,28,8,0⟩,⟨13,4,20,6,0⟩,⟨4,2,21,6,0⟩,⟨5,2,23,6,0⟩,⟨6,2,22,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed5_3 (s : Nat) : LangfordMatching 5 (15+4*s) 1 :=
  expandLangford 5 15 1 [⟨0,0,12,3,1⟩,⟨2,1,7,2,1⟩,⟨14,4,27,7,1⟩,⟨18,5,24,6,1⟩,⟨15,5,26,7,0⟩,⟨1,1,11,3,0⟩,⟨10,3,25,7,0⟩,⟨8,3,17,5,0⟩,⟨9,3,16,5,0⟩,⟨20,6,28,8,0⟩,⟨13,4,30,8,0⟩,⟨6,2,22,6,0⟩,⟨3,2,21,6,0⟩,⟨4,2,23,6,0⟩,⟨5,2,19,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed6_0 (s : Nat) : LangfordMatching 6 (16+4*s) 0 :=
  expandLangford 6 16 0 [⟨5,0,14,3,1⟩,⟨7,1,13,2,1⟩,⟨21,4,31,7,1⟩,⟨23,5,30,6,1⟩,⟨6,1,22,5,0⟩,⟨4,0,15,4,0⟩,⟨12,2,24,6,0⟩,⟨3,0,16,4,0⟩,⟨11,2,25,6,0⟩,⟨2,0,17,4,0⟩,⟨8,2,29,6,0⟩,⟨0,0,20,4,0⟩,⟨9,2,28,6,0⟩,⟨18,4,26,6,0⟩,⟨1,0,19,4,0⟩,⟨10,2,27,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed6_1 (s : Nat) : LangfordMatching 6 (17+4*s) 1 :=
  expandLangford 6 17 1 [⟨0,0,14,3,1⟩,⟨3,1,10,2,1⟩,⟨19,4,32,7,1⟩,⟨21,5,29,6,1⟩,⟨22,6,28,6,0⟩,⟨8,2,23,6,0⟩,⟨9,2,25,6,0⟩,⟨6,2,27,6,0⟩,⟨7,2,18,4,0⟩,⟨4,2,26,6,0⟩,⟨16,4,34,8,0⟩,⟨5,2,17,4,0⟩,⟨13,3,30,7,0⟩,⟨15,4,24,6,0⟩,⟨2,1,12,3,0⟩,⟨1,1,20,5,0⟩,⟨11,3,31,7,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed6_2 (s : Nat) : LangfordMatching 6 (18+4*s) 1 :=
  expandLangford 6 18 1 [⟨1,0,12,3,1⟩,⟨3,1,9,2,1⟩,⟨18,4,34,7,1⟩,⟨21,5,30,6,1⟩,⟨22,6,29,6,0⟩,⟨0,0,13,4,0⟩,⟨8,2,23,6,0⟩,⟨14,4,28,6,0⟩,⟨10,3,33,7,0⟩,⟨2,1,19,5,0⟩,⟨20,5,32,7,0⟩,⟨11,3,31,7,0⟩,⟨4,2,25,6,0⟩,⟨6,2,24,6,0⟩,⟨16,4,26,6,0⟩,⟨5,2,27,6,0⟩,⟨7,2,15,4,0⟩,⟨17,4,36,8,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed6_3 (s : Nat) : LangfordMatching 6 (15+4*s) 0 :=
  expandLangford 6 15 0 [⟨0,0,9,3,1⟩,⟨2,1,8,2,1⟩,⟨15,4,25,7,1⟩,⟨17,5,24,6,1⟩,⟨1,1,16,5,0⟩,⟨7,2,18,6,0⟩,⟨14,4,26,8,0⟩,⟨6,2,19,6,0⟩,⟨13,4,27,8,0⟩,⟨3,2,23,6,0⟩,⟨10,4,29,8,0⟩,⟨11,4,28,8,0⟩,⟨5,2,21,6,0⟩,⟨12,4,20,6,0⟩,⟨4,2,22,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed7_0 (s : Nat) : LangfordMatching 7 (20+4*s) 0 :=
  expandLangford 7 20 0 [⟨1,0,14,3,1⟩,⟨5,1,13,2,1⟩,⟨22,4,36,7,1⟩,⟨27,5,34,6,1⟩,⟨0,0,15,4,0⟩,⟨12,2,28,6,0⟩,⟨20,4,37,8,0⟩,⟨11,2,29,6,0⟩,⟨4,1,23,5,0⟩,⟨6,2,32,6,0⟩,⟨8,2,33,6,0⟩,⟨2,1,26,5,0⟩,⟨3,1,25,5,0⟩,⟨24,5,35,7,0⟩,⟨16,4,39,8,0⟩,⟨7,2,19,4,0⟩,⟨17,4,38,8,0⟩,⟨9,2,18,4,0⟩,⟨10,2,30,6,0⟩,⟨21,4,31,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed7_1 (s : Nat) : LangfordMatching 7 (17+4*s) 0 :=
  expandLangford 7 17 0 [⟨0,0,12,3,1⟩,⟨4,1,11,2,1⟩,⟨18,4,31,7,1⟩,⟨22,5,30,6,1⟩,⟨9,2,23,6,0⟩,⟨10,2,25,6,0⟩,⟨5,2,28,6,0⟩,⟨7,2,29,6,0⟩,⟨6,2,27,6,0⟩,⟨14,4,24,6,0⟩,⟨15,4,26,6,0⟩,⟨8,2,17,4,0⟩,⟨13,4,32,8,0⟩,⟨16,4,33,8,0⟩,⟨2,1,20,5,0⟩,⟨1,1,21,5,0⟩,⟨3,1,19,5,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed7_2 (s : Nat) : LangfordMatching 7 (18+4*s) 1 :=
  expandLangford 7 18 1 [⟨0,0,15,3,1⟩,⟨1,1,8,2,1⟩,⟨18,4,34,7,1⟩,⟨22,5,30,6,1⟩,⟨13,3,31,7,0⟩,⟨14,3,33,7,0⟩,⟨12,3,32,7,0⟩,⟨11,3,20,5,0⟩,⟨10,3,21,5,0⟩,⟨9,3,19,5,0⟩,⟨23,6,36,8,0⟩,⟨7,2,24,6,0⟩,⟨3,2,17,4,0⟩,⟨2,2,25,6,0⟩,⟨5,2,29,6,0⟩,⟨4,2,26,6,0⟩,⟨6,2,27,6,0⟩,⟨16,4,28,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed7_3 (s : Nat) : LangfordMatching 7 (19+4*s) 1 :=
  expandLangford 7 19 1 [⟨1,0,15,3,1⟩,⟨5,1,12,2,1⟩,⟨20,4,35,7,1⟩,⟨26,5,34,6,1⟩,⟨11,2,27,6,0⟩,⟨2,1,21,5,0⟩,⟨4,1,22,5,0⟩,⟨19,4,36,8,0⟩,⟨0,0,9,2,0⟩,⟨3,1,23,5,0⟩,⟨13,3,25,5,0⟩,⟨14,3,24,5,0⟩,⟨16,4,38,8,0⟩,⟨10,2,33,6,0⟩,⟨8,2,29,6,0⟩,⟨17,4,28,6,0⟩,⟨18,4,31,6,0⟩,⟨6,2,30,6,0⟩,⟨7,2,32,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed8_0 (s : Nat) : LangfordMatching 8 (20+4*s) 0 :=
  expandLangford 8 20 0 [⟨0,0,21,3,1⟩,⟨6,1,15,2,1⟩,⟨25,4,39,7,1⟩,⟨29,5,37,6,1⟩,⟨14,2,30,6,0⟩,⟨1,1,20,3,0⟩,⟨13,2,31,6,0⟩,⟨2,1,19,3,0⟩,⟨12,2,32,6,0⟩,⟨7,2,33,6,0⟩,⟨8,2,35,6,0⟩,⟨9,2,24,4,0⟩,⟨5,1,18,3,0⟩,⟨11,2,36,6,0⟩,⟨23,4,34,6,0⟩,⟨10,2,22,4,0⟩,⟨17,3,27,5,0⟩,⟨3,1,26,5,0⟩,⟨4,1,28,5,0⟩,⟨16,3,38,7,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed8_1 (s : Nat) : LangfordMatching 8 (21+4*s) 1 :=
  expandLangford 8 21 1 [⟨0,0,13,3,1⟩,⟨2,1,12,2,1⟩,⟨20,4,36,7,1⟩,⟨23,5,34,6,1⟩,⟨1,1,22,5,0⟩,⟨21,5,35,7,0⟩,⟨24,6,33,6,0⟩,⟨3,2,11,2,0⟩,⟨10,2,25,6,0⟩,⟨9,2,26,6,0⟩,⟨19,4,37,8,0⟩,⟨8,2,27,6,0⟩,⟨18,4,38,8,0⟩,⟨4,2,32,6,0⟩,⟨15,4,42,8,0⟩,⟨14,4,39,8,0⟩,⟨5,2,31,6,0⟩,⟨7,2,29,6,0⟩,⟨6,2,30,6,0⟩,⟨16,4,28,6,0⟩,⟨17,4,40,8,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed8_2 (s : Nat) : LangfordMatching 8 (22+4*s) 1 :=
  expandLangford 8 22 1 [⟨1,0,19,3,1⟩,⟨5,1,16,2,1⟩,⟨23,4,42,7,1⟩,⟨31,5,39,6,1⟩,⟨6,2,15,2,0⟩,⟨24,5,41,7,0⟩,⟨7,2,36,6,0⟩,⟨21,4,37,6,0⟩,⟨10,2,38,6,0⟩,⟨0,0,14,2,0⟩,⟨12,2,32,6,0⟩,⟨13,2,34,6,0⟩,⟨11,2,33,6,0⟩,⟨20,4,44,8,0⟩,⟨8,2,35,6,0⟩,⟨9,2,22,4,0⟩,⟨3,1,26,5,0⟩,⟨25,5,40,7,0⟩,⟨2,1,27,5,0⟩,⟨4,1,30,5,0⟩,⟨17,3,29,5,0⟩,⟨18,3,28,5,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed8_3 (s : Nat) : LangfordMatching 8 (19+4*s) 0 :=
  expandLangford 8 19 0 [⟨0,0,11,3,1⟩,⟨2,1,10,2,1⟩,⟨16,4,34,7,1⟩,⟨21,5,30,6,1⟩,⟨9,2,22,6,0⟩,⟨8,2,23,6,0⟩,⟨3,2,29,6,0⟩,⟨12,4,37,8,0⟩,⟨17,5,33,7,0⟩,⟨19,5,31,7,0⟩,⟨1,1,20,5,0⟩,⟨18,5,32,7,0⟩,⟨7,2,24,6,0⟩,⟨4,2,28,6,0⟩,⟨13,4,36,8,0⟩,⟨14,4,35,8,0⟩,⟨6,2,26,6,0⟩,⟨15,4,25,6,0⟩,⟨5,2,27,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed9_0 (s : Nat) : LangfordMatching 9 (24+4*s) 0 :=
  expandLangford 9 24 0 [⟨1,0,15,3,1⟩,⟨3,1,12,2,1⟩,⟨25,4,42,7,1⟩,⟨27,5,39,6,1⟩,⟨28,6,38,6,0⟩,⟨0,0,16,4,0⟩,⟨11,2,29,6,0⟩,⟨24,4,43,8,0⟩,⟨10,2,30,6,0⟩,⟨23,4,44,8,0⟩,⟨9,2,31,6,0⟩,⟨22,4,45,8,0⟩,⟨2,1,26,5,0⟩,⟨13,3,41,7,0⟩,⟨14,3,40,7,0⟩,⟨4,2,36,6,0⟩,⟨6,2,37,6,0⟩,⟨5,2,35,6,0⟩,⟨17,4,32,6,0⟩,⟨18,4,47,8,0⟩,⟨8,2,19,4,0⟩,⟨21,4,46,8,0⟩,⟨20,4,33,6,0⟩,⟨7,2,34,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed9_1 (s : Nat) : LangfordMatching 9 (21+4*s) 0 :=
  expandLangford 9 21 0 [⟨0,0,17,3,1⟩,⟨6,1,15,2,1⟩,⟨23,4,41,7,1⟩,⟨30,5,40,6,1⟩,⟨5,1,24,5,0⟩,⟨1,1,25,5,0⟩,⟨3,1,26,5,0⟩,⟨4,1,29,5,0⟩,⟨16,3,27,5,0⟩,⟨2,1,28,5,0⟩,⟨13,2,33,6,0⟩,⟨12,2,34,6,0⟩,⟨14,2,35,6,0⟩,⟨11,2,38,6,0⟩,⟨10,2,39,6,0⟩,⟨18,4,32,6,0⟩,⟨19,4,31,6,0⟩,⟨7,2,22,4,0⟩,⟨9,2,37,6,0⟩,⟨8,2,21,4,0⟩,⟨20,4,36,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed9_2 (s : Nat) : LangfordMatching 9 (22+4*s) 1 :=
  expandLangford 9 22 1 [⟨0,0,15,3,1⟩,⟨2,1,11,2,1⟩,⟨20,4,42,7,1⟩,⟨25,5,37,6,1⟩,⟨26,6,36,6,0⟩,⟨10,2,27,6,0⟩,⟨9,2,28,6,0⟩,⟨21,5,41,7,0⟩,⟨12,3,23,5,0⟩,⟨13,3,39,7,0⟩,⟨14,3,38,7,0⟩,⟨1,1,24,5,0⟩,⟨22,5,40,7,0⟩,⟨8,2,29,6,0⟩,⟨7,2,32,6,0⟩,⟨16,4,30,6,0⟩,⟨17,4,44,8,0⟩,⟨4,2,33,6,0⟩,⟨5,2,35,6,0⟩,⟨3,2,19,4,0⟩,⟨6,2,34,6,0⟩,⟨18,4,31,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed9_3 (s : Nat) : LangfordMatching 9 (23+4*s) 1 :=
  expandLangford 9 23 1 [⟨2,0,18,3,1⟩,⟨4,1,14,2,1⟩,⟨24,4,43,7,1⟩,⟨31,5,40,6,1⟩,⟨1,0,19,4,0⟩,⟨25,5,42,7,0⟩,⟨3,1,26,5,0⟩,⟨16,3,27,5,0⟩,⟨28,5,41,7,0⟩,⟨17,3,29,5,0⟩,⟨15,3,30,5,0⟩,⟨0,0,22,4,0⟩,⟨20,4,44,8,0⟩,⟨9,2,23,4,0⟩,⟨21,4,46,8,0⟩,⟨12,2,32,6,0⟩,⟨13,2,34,6,0⟩,⟨5,2,33,6,0⟩,⟨11,2,37,6,0⟩,⟨10,2,39,6,0⟩,⟨6,2,36,6,0⟩,⟨7,2,38,6,0⟩,⟨8,2,35,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed10_0 (s : Nat) : LangfordMatching 10 (24+4*s) 0 :=
  expandLangford 10 24 0 [⟨0,0,16,3,1⟩,⟨3,1,13,2,1⟩,⟨21,4,46,7,1⟩,⟨29,5,40,6,1⟩,⟨12,2,30,6,0⟩,⟨22,5,45,7,0⟩,⟨11,2,31,6,0⟩,⟨23,5,44,7,0⟩,⟨1,1,25,5,0⟩,⟨10,2,32,6,0⟩,⟨24,5,43,7,0⟩,⟨26,5,41,7,0⟩,⟨14,3,27,5,0⟩,⟨2,1,28,5,0⟩,⟨15,3,42,7,0⟩,⟨9,2,37,6,0⟩,⟨5,2,38,6,0⟩,⟨8,2,20,4,0⟩,⟨7,2,39,6,0⟩,⟨4,2,35,6,0⟩,⟨6,2,36,6,0⟩,⟨17,4,34,6,0⟩,⟨18,4,47,8,0⟩,⟨19,4,33,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed10_1 (s : Nat) : LangfordMatching 10 (25+4*s) 1 :=
  expandLangford 10 25 1 [⟨3,0,18,3,1⟩,⟨5,1,15,2,1⟩,⟨26,4,46,7,1⟩,⟨32,5,43,6,1⟩,⟨2,0,19,4,0⟩,⟨27,5,45,7,0⟩,⟨14,2,33,6,0⟩,⟨28,5,44,7,0⟩,⟨4,1,31,5,0⟩,⟨16,3,30,5,0⟩,⟨17,3,29,5,0⟩,⟨20,4,48,8,0⟩,⟨13,2,34,6,0⟩,⟨1,0,23,4,0⟩,⟨0,0,25,4,0⟩,⟨22,4,35,6,0⟩,⟨24,4,47,8,0⟩,⟨21,4,50,8,0⟩,⟨12,2,36,6,0⟩,⟨11,2,37,6,0⟩,⟨6,2,38,6,0⟩,⟨7,2,40,6,0⟩,⟨9,2,39,6,0⟩,⟨8,2,42,6,0⟩,⟨10,2,41,6,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed10_2 (s : Nat) : LangfordMatching 10 (26+4*s) 1 :=
  expandLangford 10 26 1 [⟨2,0,22,3,1⟩,⟨5,1,18,2,1⟩,⟨31,4,50,7,1⟩,⟨35,5,45,6,1⟩,⟨6,2,17,2,0⟩,⟨15,2,36,6,0⟩,⟨1,0,23,4,0⟩,⟨14,2,37,6,0⟩,⟨16,2,40,6,0⟩,⟨7,2,42,6,0⟩,⟨9,2,43,6,0⟩,⟨12,2,44,6,0⟩,⟨8,2,41,6,0⟩,⟨3,1,34,5,0⟩,⟨0,0,30,4,0⟩,⟨13,2,29,4,0⟩,⟨10,2,28,4,0⟩,⟨27,4,52,8,0⟩,⟨24,4,39,6,0⟩,⟨11,2,25,4,0⟩,⟨26,4,38,6,0⟩,⟨4,1,33,5,0⟩,⟨32,5,49,7,0⟩,⟨19,3,46,7,0⟩,⟨20,3,48,7,0⟩,⟨21,3,47,7,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

private def seed10_3 (s : Nat) : LangfordMatching 10 (23+4*s) 0 :=
  expandLangford 10 23 0 [⟨3,0,21,3,1⟩,⟨4,1,15,2,1⟩,⟨28,4,45,7,1⟩,⟨31,5,41,6,1⟩,⟨13,2,32,6,0⟩,⟨14,2,34,6,0⟩,⟨19,3,42,7,0⟩,⟨20,3,44,7,0⟩,⟨18,3,30,5,0⟩,⟨17,3,43,7,0⟩,⟨16,3,29,5,0⟩,⟨0,0,27,4,0⟩,⟨2,0,23,4,0⟩,⟨1,0,26,4,0⟩,⟨12,2,40,6,0⟩,⟨11,2,33,6,0⟩,⟨5,2,35,6,0⟩,⟨7,2,36,6,0⟩,⟨6,2,38,6,0⟩,⟨22,4,37,6,0⟩,⟨9,2,25,4,0⟩,⟨8,2,39,6,0⟩,⟨10,2,24,4,0⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s

/-- All perfect or hooked sequences needed in Meng’s unbounded regime,
    simultaneously for every order at least 20 and each defect from 3 through 7. -/
def largeLangford (d t : Nat) (lo : 3 ≤ d) (hi : d ≤ 7) (ht : 20 ≤ t) :
    LangfordMatching d t (langfordHook d t) := by
  by_cases hd : d = 3
  · subst d
    by_cases hres : t % 4 = 0
    · have order : 12+4*((t-12)/4) = t := by omega
      have hook : langfordHook 3 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed3_0 _
    by_cases hres : t % 4 = 1
    · have order : 9+4*((t-9)/4) = t := by omega
      have hook : langfordHook 3 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed3_1 _
    by_cases hres : t % 4 = 2
    · have order : 10+4*((t-10)/4) = t := by omega
      have hook : langfordHook 3 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed3_2 _
    by_cases hres : t % 4 = 3
    · have order : 11+4*((t-11)/4) = t := by omega
      have hook : langfordHook 3 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed3_3 _
    omega
  by_cases hd : d = 4
  · subst d
    by_cases hres : t % 4 = 0
    · have order : 12+4*((t-12)/4) = t := by omega
      have hook : langfordHook 4 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed4_0 _
    by_cases hres : t % 4 = 1
    · have order : 13+4*((t-13)/4) = t := by omega
      have hook : langfordHook 4 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed4_1 _
    by_cases hres : t % 4 = 2
    · have order : 14+4*((t-14)/4) = t := by omega
      have hook : langfordHook 4 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed4_2 _
    by_cases hres : t % 4 = 3
    · have order : 11+4*((t-11)/4) = t := by omega
      have hook : langfordHook 4 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed4_3 _
    omega
  by_cases hd : d = 5
  · subst d
    by_cases hres : t % 4 = 0
    · have order : 16+4*((t-16)/4) = t := by omega
      have hook : langfordHook 5 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed5_0 _
    by_cases hres : t % 4 = 1
    · have order : 13+4*((t-13)/4) = t := by omega
      have hook : langfordHook 5 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed5_1 _
    by_cases hres : t % 4 = 2
    · have order : 14+4*((t-14)/4) = t := by omega
      have hook : langfordHook 5 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed5_2 _
    by_cases hres : t % 4 = 3
    · have order : 15+4*((t-15)/4) = t := by omega
      have hook : langfordHook 5 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed5_3 _
    omega
  by_cases hd : d = 6
  · subst d
    by_cases hres : t % 4 = 0
    · have order : 16+4*((t-16)/4) = t := by omega
      have hook : langfordHook 6 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed6_0 _
    by_cases hres : t % 4 = 1
    · have order : 17+4*((t-17)/4) = t := by omega
      have hook : langfordHook 6 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed6_1 _
    by_cases hres : t % 4 = 2
    · have order : 18+4*((t-18)/4) = t := by omega
      have hook : langfordHook 6 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed6_2 _
    by_cases hres : t % 4 = 3
    · have order : 15+4*((t-15)/4) = t := by omega
      have hook : langfordHook 6 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed6_3 _
    omega
  by_cases hd : d = 7
  · subst d
    by_cases hres : t % 4 = 0
    · have order : 20+4*((t-20)/4) = t := by omega
      have hook : langfordHook 7 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed7_0 _
    by_cases hres : t % 4 = 1
    · have order : 17+4*((t-17)/4) = t := by omega
      have hook : langfordHook 7 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed7_1 _
    by_cases hres : t % 4 = 2
    · have order : 18+4*((t-18)/4) = t := by omega
      have hook : langfordHook 7 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed7_2 _
    by_cases hres : t % 4 = 3
    · have order : 19+4*((t-19)/4) = t := by omega
      have hook : langfordHook 7 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed7_3 _
    omega
  omega

/-- Perfect or hooked matchings for all defects needed by nine-pair cores. -/
def largeLangfordThroughTen (d t : Nat) (lo : 3 ≤ d) (hi : d ≤ 10) (ht : 26 ≤ t) :
    LangfordMatching d t (langfordHook d t) := by
  by_cases old : d ≤ 7
  · exact largeLangford d t lo old (by omega)
  by_cases hd : d = 8
  · subst d
    by_cases hres : t % 4 = 0
    · have order : 20+4*((t-20)/4) = t := by omega
      have hook : langfordHook 8 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed8_0 _
    by_cases hres : t % 4 = 1
    · have order : 21+4*((t-21)/4) = t := by omega
      have hook : langfordHook 8 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed8_1 _
    by_cases hres : t % 4 = 2
    · have order : 22+4*((t-22)/4) = t := by omega
      have hook : langfordHook 8 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed8_2 _
    by_cases hres : t % 4 = 3
    · have order : 19+4*((t-19)/4) = t := by omega
      have hook : langfordHook 8 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed8_3 _
    omega
  by_cases hd : d = 9
  · subst d
    by_cases hres : t % 4 = 0
    · have order : 24+4*((t-24)/4) = t := by omega
      have hook : langfordHook 9 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed9_0 _
    by_cases hres : t % 4 = 1
    · have order : 21+4*((t-21)/4) = t := by omega
      have hook : langfordHook 9 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed9_1 _
    by_cases hres : t % 4 = 2
    · have order : 22+4*((t-22)/4) = t := by omega
      have hook : langfordHook 9 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed9_2 _
    by_cases hres : t % 4 = 3
    · have order : 23+4*((t-23)/4) = t := by omega
      have hook : langfordHook 9 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed9_3 _
    omega
  by_cases hd : d = 10
  · subst d
    by_cases hres : t % 4 = 0
    · have order : 24+4*((t-24)/4) = t := by omega
      have hook : langfordHook 10 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed10_0 _
    by_cases hres : t % 4 = 1
    · have order : 25+4*((t-25)/4) = t := by omega
      have hook : langfordHook 10 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed10_1 _
    by_cases hres : t % 4 = 2
    · have order : 26+4*((t-26)/4) = t := by omega
      have hook : langfordHook 10 t = 1 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed10_2 _
    by_cases hres : t % 4 = 3
    · have order : 23+4*((t-23)/4) = t := by omega
      have hook : langfordHook 10 t = 0 := by simp [langfordHook,hres]
      rw [hook,← order]
      exact seed10_3 _
    omega
  omega

end AntimagicTrees
