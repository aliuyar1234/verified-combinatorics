import InducibilityP4.HostCover

namespace InducibilityP4.Canon
open HostCover

/-- Bit positions follow the column-major upper triangle used by the numerical SDP. -/
def graph (n bits : Nat) : FinGraph n where
  adj i j := i != j && bits.testBit (max i.val j.val * (max i.val j.val-1) / 2 + min i.val j.val)
  irrefl i := by simp
  symm i j := by simp [bne_comm, Nat.min_comm, Nat.max_comm]

def field (bits width index : Nat) : Nat := (bits >>> (width * index)) % 2^width

/-- A catalogue with fixed-width graph codes in a single integer. -/
structure Table (n : Nat) where
  count : Nat
  nonempty : 0 < count
  codes : Nat

def Table.host {n : Nat} (t : Table n) (i : Fin t.count) : FinGraph n :=
  graph n (field t.codes (n*(n-1)/2) i.val)

def Coverage {n : Nat} (t : Table n) := ∀ G : FinGraph n, ∃ i, Equivalent G (t.host i)

theorem base (t : Table 0) : Coverage t := by
  intro G
  exact ⟨⟨0,t.nonempty⟩, ⟨id,id,false⟩, fun _ => rfl, fun _ => rfl, fun x => Fin.elim0 x⟩

/-- One witness contains both vertex maps (four bits per vertex), one flip bit,
and the target index above those fields. -/
def vertexMap (n bits : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨field bits 4 i.val % (n+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

def relabel (n w : Nat) : Relabeling (n+1) where
  forward := vertexMap n w
  backward := vertexMap n (w >>> (4*(n+1)))
  flip := w.testBit (8*(n+1))

def target {n : Nat} (t : Table (n+1)) (w : Nat) : Fin t.count :=
  ⟨(w >>> (8*(n+1)+1)) % t.count, Nat.mod_lt _ t.nonempty⟩

def Row {n : Nat} (s : Table n) (t : Table (n+1)) (i : Fin s.count)
    (width packed : Nat) : Prop :=
  ∀ m : Fin (2^n), let w := field packed width m.val
    Valid (extend (s.host i) m) (t.host (target t w)) (relabel n w)

instance {n : Nat} (s : Table n) (t : Table (n+1)) (i : Fin s.count)
    (width packed : Nat) : Decidable (Row s t i width packed) := by
  unfold Row
  infer_instance

def CertifiedRow {n : Nat} (s : Table n) (t : Table (n+1)) (i : Fin s.count) :=
  ∃ width packed, Row s t i width packed

theorem lift {n : Nat} {s : Table n} {t : Table (n+1)} (prev : Coverage s)
    (checked : ∀ i, CertifiedRow s t i) : Coverage t := by
  intro G
  obtain ⟨i,hi⟩ := prev (deleteLast G)
  obtain ⟨m,hm⟩ := equivalent_extension G (s.host i) hi
  obtain ⟨width,packed,hw⟩ := checked i
  let w := field packed width m.val
  exact ⟨target t w, equivalent_trans hm ⟨relabel n w, hw m⟩⟩

end InducibilityP4.Canon
