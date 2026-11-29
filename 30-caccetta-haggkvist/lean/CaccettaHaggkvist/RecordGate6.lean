import CaccettaHaggkvist.ProductLookup6
import CaccettaHaggkvist.GateLookup6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def productGate (g : Matrix) : Int :=
  laneSum laneBase productLane 720 (fastKeys (slot g))
/-- Force a shared packed integer before its components are read repeatedly by the kernel. -/
private def forceNat (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private theorem forceNat_eq (n : Nat) (f : Nat → α) : forceNat n f = f n := by
  cases n <;> rfl

open Flag6Data

private def eagerOrdKeys (a b t c d e f v : Nat) : Int :=
  let two := if t < 2 then
    forceNat (index2 c) fun i => forceNat (index2 d) fun j => gram2.dot t i j
    else 0
  let four := if live4.testBit c then
    forceNat (index4 e) fun i => forceNat (index4 f) fun j => gram4.dot c i j
    else 0
  (120*thresholdQ : Nat)*(smallDot a b + two + four) + fastLin e v

private def eagerOrd (u : Nat) : Int :=
  forceNat (u%32) fun a =>
  forceNat ((u >>> 5)%32) fun b =>
  forceNat ((u >>> 10)%4) fun t =>
  forceNat ((u >>> 12)%1024) fun c =>
  forceNat ((u >>> 22)%1024) fun d =>
  forceNat ((u >>> 32)%65536) fun e =>
  forceNat ((u >>> 48)%65536) fun f =>
  forceNat ((u >>> 64)%256) fun v =>
  eagerOrdKeys a b t c d e f v

private theorem eagerOrd_eq (u : Nat) : eagerOrd u = fastLane u := by
  simp only [eagerOrd,eagerOrdKeys,forceNat_eq,fastLane,gatedKeys]

private def eagerProduct (e v : Nat) : Int :=
  forceNat (productStem e) fun z =>
  (forceNat (prodField1 z) fun field =>
    forceNat (field/729) fun t => forceNat (field%729) fun h =>
    forceNat (v%3) fun w => productLookup1 t h w) +
  (forceNat (prodField2 z) fun field =>
    forceNat (field/729) fun t => forceNat (field%729) fun h =>
    forceNat (v%9) fun w => productLookup2 t h w) +
  (forceNat (prodField3 z) fun field =>
    forceNat (field/729) fun t => forceNat (field%729) fun h =>
    forceNat (v%27) fun w => productLookup3 t h w) +
  (forceNat (prodField4 z) fun field =>
    forceNat (field/81) fun t => forceNat (field%81) fun h =>
    forceNat (v%81) fun w => productLookup4 t h w)

private def recordLane (u : Nat) : Int := forceNat u fun u =>
  forceNat ((u >>> 32)%65536) fun e => forceNat ((u >>> 64)%256) fun v =>
  (gatePower : Int)*eagerOrd u + 120*eagerProduct e v

private theorem recordLane_eq (u : Nat) : recordLane u =
    (gatePower : Int)*fastLane u + 120*productLane u := by
  simp only [recordLane,forceNat_eq,eagerOrd_eq,eagerProduct,productLane,fastProductKeys]

def recordGate (g : Matrix) : Int :=
  laneSum laneBase recordLane 720 (fastKeys (slot g))

private theorem combineLanes (n z : Nat) :
    laneSum laneBase (fun u => (gatePower : Int)*fastLane u + 120*productLane u) n z =
      (gatePower : Int)*laneSum laneBase fastLane n z + 120*laneSum laneBase productLane n z := by
  induction n generalizing z with
  | zero => simp [laneSum]
  | succ n ih => simp only [laneSum,ih,Int.mul_add]; omega

theorem recordGate_split (g : Matrix) : recordGate g = (gatePower : Int)*gatedScore g + 120*productGate g := by
  unfold recordGate
  rw [show recordLane = (fun u => (gatePower : Int)*fastLane u + 120*productLane u) from funext recordLane_eq]
  exact combineLanes ..

end CaccettaHaggkvist.Canon6
