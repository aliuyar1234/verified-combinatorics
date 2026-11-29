import CaccettaHaggkvist.ProductScore6
import CaccettaHaggkvist.PackedGram6
namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
def productGraph (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) : Matrix := [[.z,x0,x1,x2,x3,x4],[x0.rev,.z,x5,x6,x7,x8],[x1.rev,x5.rev,.z,x9,x10,x11],[x2.rev,x6.rev,x9.rev,.z,x12,x13],[x3.rev,x7.rev,x10.rev,x12.rev,.z,x14],[x4.rev,x8.rev,x11.rev,x13.rev,x14.rev,.z]]
def prodEdge (xs : List E) (i : Nat) := xs[i]?.getD .z
def productType1 (u : List E) := pack []
def productPrefix1 (u : List E) := pack [prodEdge u 0,prodEdge u 1,prodEdge u 2,prodEdge u 3,prodEdge u 4,prodEdge u 9]
def pattern1 (t h v : Nat) := productGraph (prodEdge (unpack 6 h) 0) (prodEdge (unpack 6 h) 1) (prodEdge (unpack 6 h) 2) (prodEdge (unpack 6 h) 3) (prodEdge (unpack 1 v) 0) (prodEdge (unpack 6 h) 4) .z .z .z .z .z .z (prodEdge (unpack 6 h) 5) .z .z
theorem pattern1_eq (blocks : Matrix → List (ProductBlock 1)) (p q) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) :
 groupScore blocks p q (pattern1 (pack []) (pack [x0,x1,x2,x3,x5,x12]) (pack [x4])) = groupScore blocks p q (productGraph x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) := by
  unfold pattern1
  rw [show unpack 6 (pack [x0,x1,x2,x3,x5,x12]) = [x0,x1,x2,x3,x5,x12] from unpack_pack [x0,x1,x2,x3,x5,x12]]
  rw [show unpack 1 (pack [x4]) = [x4] from unpack_pack [x4]]
  unfold groupScore groupEval
  congr 1
  funext b
  rcases b with ⟨sz,ps,en,ind,gram,wt⟩
  by_cases ok : 1+(sz+(sz+ps.length))=6 ∧ ps ≠ []
  · simp only [ok, ↓reduceIte]
    have hp : 0 < ps.length := List.length_pos_iff.mpr ok.2
    have hs : sz=0 ∨ sz=1 ∨ sz=2 := by omega
    rcases hs with rfl | rfl | rfl
    · cases ps with | nil => simp at ok | cons z0 ps =>
          cases ps with | nil => simp at ok | cons z1 ps =>
            cases ps with | nil => simp at ok | cons z2 ps =>
              cases ps with | nil => simp at ok | cons z3 ps =>
                cases ps with | nil => simp at ok | cons z4 ps =>
                  cases ps with
                  | nil => rfl
                  | cons z ps => simp at ok <;> omega
    · cases ps with | nil => simp at ok | cons z0 ps =>
          cases ps with | nil => simp at ok | cons z1 ps =>
            cases ps with | nil => simp at ok | cons z2 ps =>
              cases ps with
              | nil => rfl
              | cons z ps => simp at ok <;> omega
    · cases ps with | nil => simp at ok | cons z0 ps =>
          cases ps with
          | nil => rfl
          | cons z ps => simp at ok <;> omega
  · simp [ok]

def productType2 (u : List E) := pack [prodEdge u 0]
def productPrefix2 (u : List E) := pack [prodEdge u 1,prodEdge u 4,prodEdge u 2,prodEdge u 5,prodEdge u 3,prodEdge u 6]
def pattern2 (t h v : Nat) := productGraph (prodEdge (unpack 1 t) 0) (prodEdge (unpack 6 h) 0) (prodEdge (unpack 6 h) 2) (prodEdge (unpack 6 h) 4) (prodEdge (unpack 2 v) 0) (prodEdge (unpack 6 h) 1) (prodEdge (unpack 6 h) 3) (prodEdge (unpack 6 h) 5) (prodEdge (unpack 2 v) 1) .z .z .z .z .z .z
theorem pattern2_eq (blocks : Matrix → List (ProductBlock 2)) (p q) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) :
 groupScore blocks p q (pattern2 (pack [x0]) (pack [x1,x5,x2,x6,x3,x7]) (pack [x4,x8])) = groupScore blocks p q (productGraph x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) := by
  unfold pattern2
  rw [show unpack 1 (pack [x0]) = [x0] from unpack_pack [x0]]
  rw [show unpack 6 (pack [x1,x5,x2,x6,x3,x7]) = [x1,x5,x2,x6,x3,x7] from unpack_pack [x1,x5,x2,x6,x3,x7]]
  rw [show unpack 2 (pack [x4,x8]) = [x4,x8] from unpack_pack [x4,x8]]
  unfold groupScore groupEval
  congr 1
  funext b
  rcases b with ⟨sz,ps,en,ind,gram,wt⟩
  by_cases ok : 2+(sz+(sz+ps.length))=6 ∧ ps ≠ []
  · simp only [ok, ↓reduceIte]
    have hp : 0 < ps.length := List.length_pos_iff.mpr ok.2
    have hs : sz=0 ∨ sz=1 := by omega
    rcases hs with rfl | rfl
    · cases ps with | nil => simp at ok | cons z0 ps =>
          cases ps with | nil => simp at ok | cons z1 ps =>
            cases ps with | nil => simp at ok | cons z2 ps =>
              cases ps with | nil => simp at ok | cons z3 ps =>
                cases ps with
                | nil => rfl
                | cons z ps => simp at ok <;> omega
    · cases ps with | nil => simp at ok | cons z0 ps =>
          cases ps with | nil => simp at ok | cons z1 ps =>
            cases ps with
            | nil => rfl
            | cons z ps => simp at ok <;> omega
  · simp [ok]

def productType3 (u : List E) := pack [prodEdge u 0,prodEdge u 1,prodEdge u 4]
def productPrefix3 (u : List E) := pack [prodEdge u 2,prodEdge u 5,prodEdge u 7,prodEdge u 3,prodEdge u 6,prodEdge u 8]
def pattern3 (t h v : Nat) := productGraph (prodEdge (unpack 3 t) 0) (prodEdge (unpack 3 t) 1) (prodEdge (unpack 6 h) 0) (prodEdge (unpack 6 h) 3) (prodEdge (unpack 3 v) 0) (prodEdge (unpack 3 t) 2) (prodEdge (unpack 6 h) 1) (prodEdge (unpack 6 h) 4) (prodEdge (unpack 3 v) 1) (prodEdge (unpack 6 h) 2) (prodEdge (unpack 6 h) 5) (prodEdge (unpack 3 v) 2) .z .z .z
theorem pattern3_eq (blocks : Matrix → List (ProductBlock 3)) (p q) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) :
 groupScore blocks p q (pattern3 (pack [x0,x1,x5]) (pack [x2,x6,x9,x3,x7,x10]) (pack [x4,x8,x11])) = groupScore blocks p q (productGraph x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) := by
  unfold pattern3
  rw [show unpack 3 (pack [x0,x1,x5]) = [x0,x1,x5] from unpack_pack [x0,x1,x5]]
  rw [show unpack 6 (pack [x2,x6,x9,x3,x7,x10]) = [x2,x6,x9,x3,x7,x10] from unpack_pack [x2,x6,x9,x3,x7,x10]]
  rw [show unpack 3 (pack [x4,x8,x11]) = [x4,x8,x11] from unpack_pack [x4,x8,x11]]
  unfold groupScore groupEval
  congr 1
  funext b
  rcases b with ⟨sz,ps,en,ind,gram,wt⟩
  by_cases ok : 3+(sz+(sz+ps.length))=6 ∧ ps ≠ []
  · simp only [ok, ↓reduceIte]
    have hp : 0 < ps.length := List.length_pos_iff.mpr ok.2
    have hs : sz=0 ∨ sz=1 := by omega
    rcases hs with rfl | rfl
    · cases ps with | nil => simp at ok | cons z0 ps =>
          cases ps with | nil => simp at ok | cons z1 ps =>
            cases ps with | nil => simp at ok | cons z2 ps =>
              cases ps with
              | nil => rfl
              | cons z ps => simp at ok <;> omega
    · cases ps with | nil => simp at ok | cons z0 ps =>
          cases ps with
          | nil => rfl
          | cons z ps => simp at ok <;> omega
  · simp [ok]

def productType4 (u : List E) := pack [prodEdge u 0,prodEdge u 1,prodEdge u 2,prodEdge u 4,prodEdge u 5,prodEdge u 7]
def productPrefix4 (u : List E) := pack [prodEdge u 3,prodEdge u 6,prodEdge u 8,prodEdge u 9]
def pattern4 (t h v : Nat) := productGraph (prodEdge (unpack 6 t) 0) (prodEdge (unpack 6 t) 1) (prodEdge (unpack 6 t) 2) (prodEdge (unpack 4 h) 0) (prodEdge (unpack 4 v) 0) (prodEdge (unpack 6 t) 3) (prodEdge (unpack 6 t) 4) (prodEdge (unpack 4 h) 1) (prodEdge (unpack 4 v) 1) (prodEdge (unpack 6 t) 5) (prodEdge (unpack 4 h) 2) (prodEdge (unpack 4 v) 2) (prodEdge (unpack 4 h) 3) (prodEdge (unpack 4 v) 3) .z
theorem pattern4_eq (blocks : Matrix → List (ProductBlock 4)) (p q) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) :
 groupScore blocks p q (pattern4 (pack [x0,x1,x2,x5,x6,x9]) (pack [x3,x7,x10,x12]) (pack [x4,x8,x11,x13])) = groupScore blocks p q (productGraph x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) := by
  unfold pattern4
  rw [show unpack 6 (pack [x0,x1,x2,x5,x6,x9]) = [x0,x1,x2,x5,x6,x9] from unpack_pack [x0,x1,x2,x5,x6,x9]]
  rw [show unpack 4 (pack [x3,x7,x10,x12]) = [x3,x7,x10,x12] from unpack_pack [x3,x7,x10,x12]]
  rw [show unpack 4 (pack [x4,x8,x11,x13]) = [x4,x8,x11,x13] from unpack_pack [x4,x8,x11,x13]]
  unfold groupScore groupEval
  congr 1
  funext b
  rcases b with ⟨sz,ps,en,ind,gram,wt⟩
  by_cases ok : 4+(sz+(sz+ps.length))=6 ∧ ps ≠ []
  · simp only [ok, ↓reduceIte]
    have hp : 0 < ps.length := List.length_pos_iff.mpr ok.2
    have hs : sz=0 := by omega
    rcases hs with rfl
    · cases ps with | nil => simp at ok | cons z0 ps =>
          cases ps with | nil => simp at ok | cons z1 ps =>
            cases ps with
            | nil => rfl
            | cons z ps => simp at ok <;> omega
  · simp [ok]

end CaccettaHaggkvist.Canon6
