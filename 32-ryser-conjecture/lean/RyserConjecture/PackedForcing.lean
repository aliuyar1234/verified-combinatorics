import RyserConjecture.MaskReplay

namespace RyserConjecture.Replay

/-- Postorder bytecode for fixed-rank forcing. Each word contains five query
vertices, a child count and the incoming six-coordinate row. A chunk may use
previously checked subtrees by placing them on the stack before decoding. -/
private def readRow (word : Nat) : Row :=
  (List.range 6).map fun i => (word >>> (i*4)) % 16

private def readQuery (word : Nat) : Query :=
  (List.range 5).map fun i =>
    let vertex := word >>> (i*7)
    (vertex % 8,(vertex >>> 3) % 16)

abbrev ProofStack (k : Nat) := List (Row × MaskTree 6 k)

def unpackForcing (k : Nat) : Nat → Nat → ProofStack k → ProofStack k
  | 0,_,s => s
  | fuel+1,code,s =>
    let row := readRow code
    let q := readQuery (code >>> 24)
    let count := (code >>> 59) % 256
    let kids := s.take count
    unpackForcing k fuel (code >>> 67) ((row,.node q kids) :: s.drop count)

/-- Parsing errors can change the proposed tree. Soundness follows from
checking the resulting tree against the actual board. -/
theorem packedForcing_sound (k fuel words code : Nat) (A : Board)
    (stack : ProofStack k)
    (h : maskCheck 6 k fuel A ((unpackForcing k words code stack).headD ([],.node [] [])).2 = true) :
    Model 6 k A → False :=
  maskCheck_sound 6 k fuel A _ h

end RyserConjecture.Replay

namespace RyserConjecture.Replay

/-- A reference instruction pushes an independently proved subtree. Each
instruction uses 68 bits, with the high bit distinguishing a reference. -/
def unpackShared (k : Nat) (refs : List (MaskTree 6 k)) : Nat → Nat → ProofStack k → ProofStack k
  | 0,_,s => s
  | fuel+1,code,s =>
    let row := readRow code
    let rest := code >>> 68
    if code.testBit 67 then
      let i := (code >>> 24) % 65536
      unpackShared k refs fuel rest ((row,refs[i]?.getD (.node [] [])) :: s)
    else
      let count := (code >>> 59) % 256
      let kids := s.take count
      unpackShared k refs fuel rest ((row,.node (readQuery (code >>> 24)) kids) :: s.drop count)

theorem packedShared_sound (k fuel words code : Nat) (A : Board)
    (refs : List (MaskTree 6 k))
    (h : maskCheck 6 k fuel A ((unpackShared k refs words code []).headD ([],.node [] [])).2 = true) :
    Model 6 k A → False :=
  maskCheck_sound 6 k fuel A _ h

end RyserConjecture.Replay
