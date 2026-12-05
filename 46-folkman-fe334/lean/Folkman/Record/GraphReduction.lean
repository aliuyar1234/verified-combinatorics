import Folkman.Record.GraphEvidence
import Folkman.OrbitSymmetry
import Folkman.ClassRigidity

namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure GraphDataValid : Prop where
  savedSeeds : edgeReps.all seedTest = true
  edgeFacts : ∀ i<n, ∀ r : Rotation, candidate.adj (edgeAt i r).1 (edgeAt i r).2 ∧ pairIndex (edgeAt i r)=cls i
  triBounds : ∀ t<nt, connected (tri t) ∧ ∀ p : Fin 3, ((tri t).corner p).edge<n
  small : ∀ i<n, ∀ t∈rows i, t.target<n
  owner : ∀ i<n, ∀ a∈slots i, ((tri (slotTri a)).corner (slotPos a)).edge=i
  complete : ((List.range n).flatMap slots).Perm (slotOrder nt)
  sizes : ∀ i<n, (count (cls i) : Int) = total (List.range n) (fun j => if cls i=cls j then 13 else 0)
  clearance : ∀ i<n, 2*(13*n : Nat) < (98 : Int)*count (cls i)



private theorem rotating (i : Nat) (a b : Rotation) : residues i (OrbitMatrix.plus a b) =
    (rotate a (residues i b).1,rotate a (residues i b).2) := by
  simp only [residues,rotate_plus]; rfl

private theorem cover (savedSeeds : edgeReps.all seedTest = true) {u v : Vertex} (hu : u.val<top) (hv : v.val<top) (uv : candidate.adj u v)
    (ord : label u%5 < label v%5) : ∃ i<n, ∃ r, edgeAt i r=(u,v) := by
  let cell : Cell := ⟨residueOf u,residueOf v,residueOf u⟩
  obtain ⟨mem,rev,_⟩ := edge_expansion (ordered_of_graph hu hv uv ord)
  change representative cell ∈ edgeReps at mem
  change move (offset cell) (representative cell) = cell at rev
  let z := findSeed (representative cell)
  have facts : z.1<n ∧ residues z.1 z.2 = ((representative cell).a,(representative cell).b) :=
    of_decide_eq_true (List.all_eq_true.mp savedSeeds (representative cell) mem)
  refine ⟨z.1,facts.1,OrbitMatrix.plus (offset cell) z.2,?_⟩
  have e₁ := congrArg Cell.a rev; have e₂ := congrArg Cell.b rev
  change rotate (offset cell) (representative cell).a = residueOf u at e₁
  change rotate (offset cell) (representative cell).b = residueOf v at e₂
  unfold edgeAt; rw [rotating,facts.2]; simp only [e₁,e₂]
  exact Prod.ext (vertex_decode u hu).2.2 (vertex_decode v hv).2.2

private def coloring (col : Vertex → Vertex → Bool) (k : Nat) : Int :=
  let e := edgeAt (orbit k) (OrbitMatrix.phase k)
  Punctured.sign (col e.1 e.2)

private theorem no_energy (facts : GraphDataValid) (col : Vertex → Vertex → Bool) (no : ¬ HasMonoTriangle candidate col)
    (i : Nat) (hi : i<nt) (r : Shift) : triangleEnergy (coloring col) (tri i) r = 0 := by
  let t := tri i
  let e := fun k : Fin 3 => edgeAt (t.corner k).edge (OrbitMatrix.plus r (t.corner k).rot)
  let z := fun k : Fin 3 => col (e k).1 (e k).2
  obtain ⟨conn,small⟩ := facts.triBounds i hi
  let a := fun k : Fin 3 => residues (t.corner k).edge (t.corner k).rot
  change (a 0).2=(a 1).1 ∧ (a 0).1=(a 2).1 ∧ (a 1).2=(a 2).2 at conn
  have fst (k : Fin 3) : (e k).1 = vertexFor (rotate r (a k).1) := by simp only [e,edgeAt,rotating,a]
  have snd (k : Fin 3) : (e k).2 = vertexFor (rotate r (a k).2) := by simp only [e,edgeAt,rotating,a]
  have eq₀ : (e 0).2=(e 1).1 := by rw [snd,fst,conn.1]
  have eq₁ : (e 0).1=(e 2).1 := by rw [fst,fst,conn.2.1]
  have eq₂ : (e 1).2=(e 2).2 := by rw [snd,snd,conn.2.2]
  have edge (k : Fin 3) : candidate.adj (e k).1 (e k).2 := (facts.edgeFacts _ (small k) _).1
  have mixed (c : Bool) (h₁ : z 0=c) (h₂ : z 1=c) (h₃ : z 2=c) : False := by
    apply no; refine ⟨(e 0).1,(e 0).2,(e 1).2,c,edge 0,?_,?_,h₁,?_,?_⟩
    · rw [eq₀]; exact edge 1
    · rw [eq₁,eq₂]; exact edge 2
    · rw [eq₀]; exact h₂
    · rw [eq₁,eq₂]; exact h₃
  have point (k : Fin 3) : edgeValue (coloring col) (t.corner k) r = Punctured.sign (z k) := by
    simp only [edgeValue,coloring,orbit_index,phase_index,z,e]
  have three (f : Fin 3 → Int) : total corners f = f 0 + (f 1 + f 2) := by
    change f 0+(f 1+(f 2+0))=_; omega
  change triangleEnergy (coloring col) t r = 0; unfold triangleEnergy; simp only [three,point]
  cases x : z 0 <;> cases y : z 1 <;> cases v : z 2 <;> first | exact False.elim (mixed _ x y v) | simp [Punctured.sign]

theorem upper (facts : GraphDataValid) (pos : ∀ x, 0 ≤ form (List.range (13*n)) (matrix rows cls 49) x) : FolkmanUpper order := by
  apply upper_of_rigidCore
  intro col symm no
  let x := coloring col
  have agrees {i j : Nat} (hi : i<13*n) (hj : j<13*n) (hc : cls (orbit i)=cls (orbit j)) : x i=x j := by
    refine sign_agreement n nt tri slots cls (fun g => (count g : Int)) x ?_ facts.sizes facts.clearance (no_energy facts col no) facts.small facts.owner facts.complete (pos x) hi hj hc
    intro k _; dsimp [x,coloring,Punctured.sign]; split <;> simp
  have represent (e : Pair) (he : CorePair e) : ∃ i<13*n, cls (orbit i)=pairIndex e ∧ x i=Punctured.sign (col e.1 e.2) := by
    obtain ⟨u,v⟩ := e; obtain ⟨hu,hv,uv⟩ := he
    have forward (a b : Vertex) (ha : a.val<top) (hb : b.val<top) (ab : candidate.adj a b) (h : label a%5<label b%5) :
        ∃ i<13*n, cls (orbit i)=pairIndex (a,b) ∧ x i=Punctured.sign (col a b) := by
      obtain ⟨i,hi,r,eq⟩ := cover facts.savedSeeds ha hb ab h
      refine ⟨index i r,(by dsimp [index]; have := r.isLt; omega),?_⟩
      have et := (facts.edgeFacts i hi r).2; rw [eq] at et
      simp [x,coloring,eq,et]
    by_cases h : label u%5<label v%5
    · exact forward u v hu hv uv h
    · have ne : label u%5 ≠ label v%5 := (core_facts hu hv uv).2
      obtain ⟨i,hi,key,bit⟩ := forward v u hv hu (candidate.symm _ _ uv) (by omega)
      have eq : pairIndex (v,u)=pairIndex (u,v) := by simp only [pairIndex]; rw [Nat.min_comm,Nat.max_comm]
      exact ⟨i,hi,key.trans eq,bit.trans (congrArg Punctured.sign (symm _ _))⟩
  have same (e f : Pair) (he : CorePair e) (hf : CorePair f) (eq : pairIndex e=pairIndex f) : col e.1 e.2=col f.1 f.2 := by
    obtain ⟨i,hi,ik,ix⟩ := represent e he; obtain ⟨j,hj,jk,jx⟩ := represent f hf
    have z := agrees hi hj (ik.trans (eq.trans jk.symm)); rw [ix,jx] at z
    cases a : col e.1 e.2 <;> cases b : col f.1 f.2 <;> simp_all [Punctured.sign]
  classical
  let f : Nat → Bool := fun i => decide (∃ e, CorePair e ∧ pairIndex e=i ∧ col e.1 e.2=true)
  refine ⟨⟨Punctured.pack f 10%1024,Nat.mod_lt _ (by decide)⟩,?_⟩
  intro a b ha hb ab
  let e : Pair := (a,b)
  have he : CorePair e := ⟨ha,hb,ab⟩
  have bound := valid_index e he
  change col a b = (Punctured.pack f 10 % 2^10).testBit (pairIndex e)
  rw [Nat.testBit_mod_two_pow,Punctured.pack_bit]; simp only [decide_eq_true bound,Bool.true_and]
  cases bit : col a b with
  | true => exact (decide_eq_true (show ∃ d, CorePair d ∧ pairIndex d=pairIndex e ∧ col d.1 d.2=true from ⟨e,he,rfl,bit⟩)).symm
  | false => symm; apply decide_eq_false; rintro ⟨d,hd,eq,k⟩; exact Bool.noConfusion (bit.symm.trans ((same e d he hd eq.symm).trans k))

end Folkman.Solution.RoundTwo.Record
