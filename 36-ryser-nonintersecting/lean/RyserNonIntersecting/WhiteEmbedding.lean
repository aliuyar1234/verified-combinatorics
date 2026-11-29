import RyserNonIntersecting.WhiteCheck

namespace RyserNonIntersecting.WhiteSearch

def rowOf (n : Nat) : Row := [n%16,(n>>>4)%16,(n>>>8)%16,(n>>>12)%16]
def queryOf : Nat → Nat → Query
  | 0,_ => []
  | n+1,q => (⟨q%4,by omega⟩,(q>>>2)%16) :: queryOf n (q>>>6)

def labelAt (code p v : Nat) := (code >>> (4*(16*p+v))) % 16
def rowAt (code j : Nat) := (code >>> (5*j)) % 32
def lookup (B : Board) (j : Nat) := B[j]?.getD []

def embeds (A B : Board) (rows enc dec : Nat) :=
  (List.range B.length).all fun j =>
    rowAt rows j < A.length && (List.finRange 4).all fun p =>
      let a := val (lookup A (rowAt rows j)) p
      let b := val (lookup B j) p
      labelAt enc p.val a == b && labelAt dec p.val b == a

theorem useEmbedding (A B : Board) (rows enc dec : Nat)
    (ok : embeds A B rows enc dec = true) (closed : Model B → False) : Model A → False := by
  intro M
  simp only [embeds,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.mem_finRange,forall_const,beq_iff_eq] at ok
  have info (b : Row) (h : b ∈ B) := ok (B.idxOf b) (List.idxOf_lt_length_of_mem h)
  let source (b : Row) := lookup A (rowAt rows (B.idxOf b))
  have mem (b : Row) (h : b ∈ B) : source b ∈ A := by
    simp [source,lookup,(info b h).1,List.getElem_mem]
  let e (b : Row) (h : b ∈ B) := (M.present _ (mem b h)).choose
  have rel (b : Row) (h : b ∈ B) p : M.H.edge (e b h) p = M.label p (val (source b) p) :=
    (M.present _ (mem b h)).choose_spec p
  apply closed (fromPattern M.H M.matching M.noCover B e ?_)
  intro a ha b hb p
  rw [rel a ha p,rel b hb p]
  have l := (info a ha).2 p
  have r := (info b hb).2 p
  have idx (z : Row) (hz : z ∈ B) : lookup B (B.idxOf z) = z := by
    simp [lookup,List.idxOf_lt_length_of_mem hz,List.getElem_idxOf (List.idxOf_lt_length_of_mem hz)]
  rw [idx a ha] at l
  rw [idx b hb] at r
  constructor
  · intro eq
    exact l.1.symm.trans ((congrArg (labelAt enc p.val) (M.inj _ _ _ eq)).trans r.1)
  · intro eq
    exact congrArg (M.label p) (l.2.symm.trans ((congrArg (labelAt dec p.val) eq).trans r.2))

theorem noKids {B : Board} {pair : Bool} : ∀ k ∈ ([] : List Child), Model (childBoard B pair k) → False := by simp

theorem consKids {B : Board} {pair : Bool} {k : Child} {ks : List Child}
    (head : Model (childBoard B pair k) → False)
    (tail : ∀ z ∈ ks, Model (childBoard B pair z) → False) :
    ∀ z ∈ k::ks, Model (childBoard B pair z) → False := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|h
  · exact head
  · exact tail z h

end RyserNonIntersecting.WhiteSearch
