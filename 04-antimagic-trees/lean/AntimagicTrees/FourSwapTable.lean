import AntimagicTrees.FourRootShape
import AntimagicTrees.PlaceCore

namespace AntimagicTrees

/-- Four degree-two vertices always split into two nonadjacent pairs. -/
theorem four_nonadjacent_pairs {n} (T : FinTree n) (count : T.deg2Count=4) :
    ∃ a b c d, [a,b,c,d].Nodup ∧ (∀ v, T.deg v=2 ↔ v∈[a,b,c,d]) ∧
      T.adj a b=false ∧ T.adj c d=false := by
  obtain ⟨a,b,c,d,nd,sites⟩ := four_names T count
  have star (u i j k : Fin n) (deg : T.deg u=2) (ne : [i,j,k].Nodup) :
      ¬(T.adj u i=true ∧ T.adj u j=true ∧ T.adj u k=true) := by
    intro ⟨hi,hj,hk⟩
    have h := length_bound (ys := (List.finRange n).filter (T.adj u)) ne (by
      intro v hv
      simp at hv
      apply List.mem_filter.mpr
      exact ⟨List.mem_finRange _,by rcases hv with rfl|rfl|rfl <;> assumption⟩)
    change 3≤T.deg u at h
    omega
  have distinct := nd
  simp at distinct
  have S1 := star a b c d ((sites a).2 (by simp)) (by simp; grind)
  have S2 := star b a c d ((sites b).2 (by simp)) (by simp; grind)
  have S3 := star c a b d ((sites c).2 (by simp)) (by simp; grind)
  have S4 := star d a b c ((sites d).2 (by simp)) (by simp; grind)
  rw [T.symm b a] at S2
  rw [T.symm c a,T.symm c b] at S3
  rw [T.symm d a,T.symm d b,T.symm d c] at S4
  have T1 := no_triangle T (a:=a) (b:=b) (c:=c) (by grind) (by grind) (by grind)
  have T2 := no_triangle T (a:=a) (b:=b) (c:=d) (by grind) (by grind) (by grind)
  have T3 := no_triangle T (a:=a) (b:=c) (c:=d) (by grind) (by grind) (by grind)
  have T4 := no_triangle T (a:=b) (b:=c) (c:=d) (by grind) (by grind) (by grind)
  have choice : (T.adj a b=false ∧ T.adj c d=false) ∨
      (T.adj a c=false ∧ T.adj b d=false) ∨ (T.adj a d=false ∧ T.adj b c=false) := by
    grind
  rcases choice with h|h|h
  · exact ⟨a,b,c,d,nd,fun v => by simp [sites],h⟩
  · exact ⟨a,c,b,d,by simp; grind,fun v => by simp [sites]; grind,h⟩
  · exact ⟨a,d,b,c,by simp; grind,fun v => by simp [sites]; grind,h⟩

/-- Install any marked block table whose sums permute the marked residues
and fix every other residue. Parents may themselves be marked. -/
theorem gracefulAt_of_marked_blocks {q k} (T : FinTree q) (r : Fin q)
    (site : Fin k → Fin q) (value : Fin k → Nat) (partner : Fin k → Fin k)
    (apart : ∀ i, site i≠r)
    (uniqueSite : ∀ i j, site i=site j → i=j)
    (uniqueValue : ∀ i j, value i=value j → i=j)
    (uniquePartner : ∀ i j, partner i=partner j → i=j)
    (blocks : Fin q → List Nat)
    (width : ∀ v, (children T r v).length=(blocks v).length)
    (all : ((List.finRange q).flatMap blocks).Perm ((List.range (q-1)).map (·+1)))
    (pinned : ∀ i, value i∈blocks (parent T r (site i)))
    (atSite : ∀ i, (value i+(blocks (site i)).sum)%q=value (partner i))
    (atRest : ∀ v, (∀ i, site i≠v) → (blocks v).sum%q=0) : GracefulAt T r := by
  let marks := (List.finRange k).map (fun i => (site i,value i))
  have vertices : (marks.map Prod.fst).Nodup := by
    change (((List.finRange k).map _).map _).Nodup
    rw [List.map_map]
    exact List.pairwise_map.mpr ((List.nodup_finRange k).imp fun ne eq => ne (uniqueSite _ _ eq))
  have labels : (marks.map Prod.snd).Nodup := by
    change (((List.finRange k).map _).map _).Nodup
    rw [List.map_map]
    exact List.pairwise_map.mpr ((List.nodup_finRange k).imp fun ne eq => ne (uniqueValue _ _ eq))
  obtain ⟨g,hg,fixed,assigned⟩ := realize_marked T r blocks width all marks vertices labels (by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨apart i,pinned i⟩)
  have val i : (g (site i)).val=value i := fixed (site i,value i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  have marked i : rootedSum T r g (site i)%q=(g (site (partner i))).val := by
    unfold rootedSum
    rw [(assigned _).sum_nat,val,val,atSite]
  have rest v (hv : ∀ i, site i≠v) : rootedSum T r g v%q=(g v).val := by
    unfold rootedSum
    rw [(assigned _).sum_nat,Nat.add_mod,atRest v hv]
    simp [Nat.mod_eq_of_lt (g v).isLt]
  apply gracefulAt_of_rooted T r g hg
  · intro u v eq
    by_cases hu : ∃ i, site i=u
    · obtain ⟨i,rfl⟩ := hu
      by_cases hv : ∃ j, site j=v
      · obtain ⟨j,rfl⟩ := hv
        rw [marked,marked] at eq
        exact congrArg site (uniquePartner _ _ (uniqueSite _ _ (hg.2.1 _ _ (Fin.ext eq))))
      · rw [marked,rest _ (by simpa using hv)] at eq
        exact False.elim (hv ⟨_,hg.2.1 _ _ (Fin.ext eq)⟩)
    · rw [rest _ (by simpa using hu)] at eq
      by_cases hv : ∃ j, site j=v
      · obtain ⟨j,rfl⟩ := hv
        rw [marked] at eq
        exact False.elim (hu ⟨_,hg.2.1 _ _ (Fin.ext eq.symm)⟩)
      · rw [rest _ (by simpa using hv)] at eq
        exact hg.2.1 _ _ (Fin.ext eq)
  · rw [rest r apart,hg.1]

/-- Symmetric prefixes plus a supply of disjoint triples suffice even when the
same block pins several sites, or when a pinned site is itself a parent. -/
theorem gracefulAt_of_marked_prefixes {q k} (T : FinTree q) (r : Fin q)
    (odd : q%2=1) (site : Fin k → Fin q) (value : Fin k → Nat) (partner : Fin k → Fin k)
    (apart : ∀ i, site i≠r) (uniqueSite : ∀ i j, site i=site j → i=j)
    (uniqueValue : ∀ i j, value i=value j → i=j)
    (uniquePartner : ∀ i j, partner i=partner j → i=j)
    (F : Fin q → List Nat) (used : List Nat) (ts : List IndexTriple)
    (nd : used.Nodup) (sym : ∀ x∈used, 0<x ∧ x<q ∧ q-x∈used) (even : used.length%2=0)
    (distinctTriples : (ts.flatMap tripleIndices).Nodup)
    (valid : ∀ p∈ts, admissible q p=true ∧ ∀ x∈tripleIndices p, x∉used ∧ q-x∉used)
    (part : ((List.finRange q).flatMap F).Perm used)
    (fit : ∀ v, (F v).length≤(children T r v).length)
    (room : ∀ v, (children T r v).length-(F v).length≠1)
    (count : (((List.finRange q).map fun v => ((children T r v).length-(F v).length)%2).sum)/2 ≤ ts.length)
    (pin : ∀ i, value i∈F (parent T r (site i)))
    (moved : ∀ i, (value i+(F (site i)).sum)%q=value (partner i))
    (regular : ∀ v, (∀ i, site i≠v) → (F v).sum%q=0) : GracefulAt T r := by
  obtain ⟨fill,zero,width,all⟩ := fill_prefixes T r odd used nd sym even ts distinctTriples valid F part fit room count
  apply gracefulAt_of_marked_blocks T r site value partner apart uniqueSite uniqueValue uniquePartner
    (fun v => F v++fill v) width all (fun i => List.mem_append_left _ (pin i))
  · intro i
    rw [List.sum_append_nat,←Nat.add_assoc,Nat.add_mod,zero,Nat.add_zero,Nat.mod_mod,moved]
  · intro v hv
    rw [List.sum_append_nat,Nat.add_mod,zero,regular v hv]
    simp

structure SignedBlock (k : Nat) where
  owner : Option (Fin k)
  pins : List (Fin k)
  width : Nat
  labels : List Int
  deriving DecidableEq

/-- With modulus zero the row equations are exact integer identities. -/
structure SignedCore (k : Nat) where
  modulus : Nat
  indices : List Nat
  incoming : Fin k → Int
  partner : Fin k → Fin k
  blocks : List (SignedBlock k)

def signedPairs (e : Nat) : List Int :=
  (List.range e).flatMap (fun i => [((i+1 : Nat) : Int),-((i+1 : Nat) : Int)])

def signedIndices (indices : List Nat) : List Int :=
  indices.flatMap fun (i : Nat) => [(i : Int),-(i : Int)]

def SignedCore.Valid {k} (C : SignedCore k) : Prop :=
  C.indices.length≤9 ∧ (signedIndices C.indices).Nodup ∧
  (C.blocks.flatMap SignedBlock.labels).Perm (signedIndices C.indices) ∧
  (C.blocks.filterMap SignedBlock.owner).Perm (List.finRange k) ∧
  (C.blocks.flatMap SignedBlock.pins).Perm (List.finRange k) ∧
  (∀ i j, C.incoming i=C.incoming j → i=j) ∧
  (∀ i j, C.partner i=C.partner j → i=j) ∧
  (∀ i, C.partner i≠i ∧ (k=4 → C.partner (C.partner i)=i)) ∧
  ∀ b∈C.blocks, b.width=b.labels.length ∧
    (∀ i∈b.pins, C.incoming i∈b.labels) ∧
    match b.owner with
    | none => b.labels.sum%(C.modulus : Int)=0
    | some i => b.width=1 ∧ (C.incoming i+b.labels.sum)%(C.modulus : Int)=C.incoming (C.partner i)%(C.modulus : Int)

instance {k} (C : SignedCore k) : Decidable C.Valid := by
  unfold SignedCore.Valid
  have dec (b : SignedBlock k) : Decidable (match b.owner with
    | none => b.labels.sum%(C.modulus : Int)=0
    | some i => b.width=1 ∧ (C.incoming i+b.labels.sum)%(C.modulus : Int)=C.incoming (C.partner i)%(C.modulus : Int)) := by
    cases b.owner <;> infer_instance
  infer_instance

def signedResidue (q : Nat) (x : Int) : Nat := (x%(q : Int)).toNat

private theorem cast_signedResidue {q : Nat} (pos : 0<q) (x : Int) :
    ((signedResidue q x : Nat) : Int)=x%(q : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem signedResidue_sum {q : Nat} (pos : 0<q) (x : Int) (xs : List Int) :
    (signedResidue q x+(xs.map (signedResidue q)).sum)%q=signedResidue q (x+xs.sum) := by
  induction xs generalizing x with
  | nil =>
    have h := cast_signedResidue pos x
    have lt := Int.emod_lt_of_pos x (by omega : (0:Int)<q)
    simp [Nat.mod_eq_of_lt (by omega : signedResidue q x<q)]
  | cons y ys ih =>
    have add : (signedResidue q x+signedResidue q y)%q=signedResidue q (x+y) := by
      have h1 := cast_signedResidue pos x
      have h2 := cast_signedResidue pos y
      have h3 := cast_signedResidue pos (x+y)
      apply Int.ofNat_inj.mp
      rw [Int.natCast_emod,Int.natCast_add,h1,h2,h3,←Int.add_emod]
    simp only [List.map_cons,List.sum_cons,←Nat.add_assoc,←Int.add_assoc]
    rw [←Nat.mod_add_mod _ q _,add,ih]

private theorem signedPairs_bounds {e : Nat} {x : Int} :
    x∈signedPairs e ↔ -((e : Nat) : Int)≤x ∧ x≤(e : Int) ∧ x≠0 := by
  simp only [signedPairs,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,hi,h|h⟩ <;> omega
  · intro h
    by_cases pos : 0<x
    · exact ⟨x.toNat-1,by omega,.inl (by omega)⟩
    · exact ⟨(-x).toNat-1,by omega,.inr (by omega)⟩

private theorem signedPairs_nodup (e : Nat) : (signedPairs e).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _; simp; omega
  · exact List.pairwise_lt_range.imp (by intro i j h x hx y hy eq; simp at hx hy; omega)

private theorem signed_residue_val {q e : Nat} (wide : 2*e<q) {x : Int} (hx : x∈signedPairs e) :
    ((signedResidue q x : Nat) : Int)=if 0<x then x else (q : Int)+x := by
  have bd := signedPairs_bounds.mp hx
  rw [cast_signedResidue (by omega)]
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · have eq : (x+(q:Int))%(q:Int)=x%(q:Int) := by simp
    rw [←eq,Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem signed_pair_residues {q e : Nat} (wide : 2*e<q) :
    let enc := signedResidue q
    let used := (signedPairs e).map enc
    (∀ x∈signedPairs e, ∀ y∈signedPairs e, enc x=enc y → x=y) ∧ used.Nodup ∧
    (∀ a∈used, 0<a ∧ a<q ∧ q-a∈used) ∧ used.length%2=0 := by
  let enc := signedResidue q
  let used := (signedPairs e).map enc
  have inject (x y : Int) (hx : x∈signedPairs e) (hy : y∈signedPairs e)
      (eq : enc x=enc y) : x=y := by
    have := signedPairs_bounds.mp hx; have := signedPairs_bounds.mp hy
    have h1 := signed_residue_val wide hx; have h2 := signed_residue_val wide hy
    change signedResidue q x=signedResidue q y at eq
    split at h1 <;> split at h2 <;> omega
  have sym (a) (ha : a∈used) : 0<a ∧ a<q ∧ q-a∈used := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have bd := signedPairs_bounds.mp hx
    have hn : -x∈signedPairs e := signedPairs_bounds.mpr (by omega)
    have hx' := signed_residue_val wide hx; have hn' := signed_residue_val wide hn
    change 0<signedResidue q x ∧ signedResidue q x<q ∧ _ ∈ _
    refine ⟨?_,?_,List.mem_map.mpr ⟨-x,hn,?_⟩⟩
    all_goals try dsimp only [enc]
    all_goals split at hx' <;> split at hn' <;> omega
  refine ⟨fun x hx y hy => inject x y hx hy,List.pairwise_map.mpr ((signedPairs_nodup e).imp_of_mem
    (fun {x y} hx hy ne eq => ne (inject x y hx hy eq))),sym,?_⟩
  simp [signedPairs,List.length_flatMap,List.map_const',List.sum_replicate_nat]

/-- Instantiate a checked signed row on a rooted tree. The installation
identifies each marked owner and each pinned parent. The remaining premises
describe child capacities and a packing on indices outside the core. -/
theorem gracefulAt_of_signed_core {k q} (T : FinTree q) (r : Fin q) (odd : q%2=1)
    (C : SignedCore k) (ok : C.Valid) (wide : ∀ i∈C.indices, 0<i ∧ 2*i<q)
    (modulus : C.modulus=0 ∨ C.modulus=q)
    (site : Fin k → Fin q) (apart : ∀ i, site i≠r) (uniqueSite : ∀ i j, site i=site j → i=j)
    (data : Fin q → List Int)
    (partition : ((List.finRange q).flatMap data).Perm (C.blocks.flatMap SignedBlock.labels))
    (parents : ∀ i, ∃ b∈C.blocks, i∈b.pins ∧ data (parent T r (site i))=b.labels)
    (sites : ∀ i, ∃ b∈C.blocks, b.owner=some i ∧ data (site i)=b.labels)
    (others : ∀ v, (∀ i, site i≠v) → data v=[] ∨ ∃ b∈C.blocks, b.owner=none ∧ data v=b.labels)
    (fit : ∀ v, (data v).length≤(children T r v).length)
    (room : ∀ v, (children T r v).length-(data v).length≠1)
    (ts : List IndexTriple) (nd : (ts.flatMap tripleIndices).Nodup)
    (supply : ∀ p∈ts, admissible q p=true ∧ ∀ x∈tripleIndices p, x∉C.indices ∧ q-x∉C.indices)
    (count : (((List.finRange q).map fun v => ((children T r v).length-(data v).length)%2).sum)/2≤ts.length) :
    GracefulAt T r := by
  obtain ⟨_,indicesND,all,_,_,vi,pi,_,valid⟩ := ok
  let enc := signedResidue q
  let used := (signedIndices C.indices).map enc
  let F v := (data v).map enc
  have valueMem i : C.incoming i∈signedIndices C.indices := by
    obtain ⟨b,hb,hpin,_⟩ := parents i
    exact all.mem_iff.mp (List.mem_flatMap.mpr ⟨b,hb,(valid b hb).2.1 _ hpin⟩)
  let bound := (q-1)/2
  have big : 2*bound<q := by dsimp [bound]; omega
  obtain ⟨inject,_,_,_⟩ := signed_pair_residues big
  have splitIndex {x : Int} (hx : x∈signedIndices C.indices) : ∃ i∈C.indices, x=(i:Int) ∨ x=-(i:Int) := by
    simpa [signedIndices,List.mem_flatMap] using hx
  have within {x} (hx : x∈signedIndices C.indices) : x∈signedPairs bound := by
    obtain ⟨i,hi,eq⟩ := splitIndex hx
    have := wide i hi
    apply signedPairs_bounds.mpr
    dsimp [bound]; omega
  have symmUsed {x} (hx : x∈signedIndices C.indices) : -x∈signedIndices C.indices := by
    obtain ⟨i,hi,eq⟩ := splitIndex hx
    exact List.mem_flatMap.mpr ⟨i,hi,by rcases eq with rfl|rfl <;> simp⟩
  have residue {x} (hx : x∈signedIndices C.indices) := signed_residue_val big (within hx)
  have sym a (ha : a∈used) : 0<a ∧ a<q ∧ q-a∈used := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have bd := signedPairs_bounds.mp (within hx)
    have h1 := residue hx; have hn := symmUsed hx; have h2 := residue hn
    refine ⟨?_,?_,List.mem_map.mpr ⟨-x,hn,?_⟩⟩
    all_goals dsimp only [enc]; split at h1 <;> split at h2 <;> omega
  have compatible (a b : Int) (eq : a%(C.modulus:Int)=b%(C.modulus:Int)) : enc a=enc b := by
    rcases modulus with m|m
    · simp [m] at eq; rw [eq]
    · simp only [m] at eq; simp [enc,signedResidue,eq]
  apply gracefulAt_of_marked_prefixes T r odd site (fun i => enc (C.incoming i)) C.partner apart uniqueSite
    (fun i j eq => vi _ _ (inject _ (within (valueMem i)) _ (within (valueMem j)) eq)) pi F used ts
  · exact List.pairwise_map.mpr (indicesND.imp_of_mem (fun {x y} hx hy ne eq => ne (inject x (within hx) y (within hy) eq)))
  · exact sym
  · simp [used,signedIndices,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  · exact nd
  · intro p hp
    obtain ⟨ad,avoid⟩ := supply p hp
    refine ⟨ad,?_⟩
    intro x hx
    have bound := avoid x hx
    constructor <;> intro bad
    all_goals obtain ⟨y,hy,eq⟩ := List.mem_map.mp bad
              obtain ⟨i,hi,sign⟩ := splitIndex hy
              have bd := wide i hi
              have hv := residue hy
              have nx : x≠i := fun e => bound.1 (e ▸ hi)
              have nn : q-x≠i := fun e => bound.2 (e ▸ hi)
              obtain ⟨u,v,w⟩ := p
              simp [admissible] at ad
              simp [tripleIndices] at hx
              dsimp only [enc] at eq
              split at hv <;> omega
  · simpa only [used,F,List.map_flatMap] using (partition.trans all).map enc
  · simpa [F] using fit
  · simpa [F] using room
  · simpa [F] using count
  · intro i; obtain ⟨b,hb,pin,atP⟩ := parents i
    exact List.mem_map.mpr ⟨_,atP ▸ (valid b hb).2.1 _ pin,rfl⟩
  · intro i; obtain ⟨b,hb,own,hdata⟩ := sites i
    have h := (valid b hb).2.2
    rw [own] at h
    rw [show F (site i)=b.labels.map enc by simp [F,hdata],signedResidue_sum (by omega)]
    exact compatible _ _ h.2
  · intro v hv
    rcases others v hv with e|⟨b,hb,own,e⟩
    · simp [F,e]
    · have h := (valid b hb).2.2
      rw [own] at h
      have eq := compatible b.labels.sum 0 (by simpa using h)
      have hsum := signedResidue_sum (q:=q) (by omega) 0 b.labels
      simpa [F,e,enc,signedResidue] using hsum.trans (by simpa [enc,signedResidue] using eq)

/-- A finite certificate uses a bijection to the row numbering, so arbitrary
vertex names and arbitrary child ordering are allowed. -/
theorem antimagic_of_numbered_children {n} (T : FinTree n) (r : Fin n)
    (index : Fin n → Fin n) (injective : ∀ i j, index i=index j → i=j)
    (onto : ∀ j, ∃ i, index i=j)
    (kids : Fin n → List (Fin n)) (incoming : Fin n → Fin n)
    (matchKids : ∀ v, ((children T r v).map index).Perm (kids (index v)))
    (bij : RootBijection (index r) incoming)
    (distinct : ∀ u v,
      (incoming u).val+((kids u).map fun i => (incoming i).val).sum =
      (incoming v).val+((kids v).map fun i => (incoming i).val).sum → u=v) : IsAntimagic T := by
  let g := incoming ∘ index
  have hg : RootBijection r g := by
    refine ⟨bij.1,fun u v eq => injective _ _ (bij.2.1 _ _ eq),?_⟩
    intro y; obtain ⟨j,hj⟩ := bij.2.2 y; obtain ⟨i,hi⟩ := onto j
    exact ⟨i,by simp [g,hi,hj]⟩
  let f := edgeLabels T r g
  have val v : vertexSum T f v=(incoming (index v)).val+
      ((kids (index v)).map fun i => (incoming i).val).sum := by
    rw [rootedSum_agrees T r v g f hg.1 (fun w hw => edgeLabels_parent T r w g hw)]
    have h := ((matchKids v).map (fun i => (incoming i).val)).sum_nat
    exact congrArg ((g v).val+·) (by simpa [List.map_map,g,Function.comp_def] using h)
  exact ⟨f,edgeLabels_valid T r hg,fun u v eq => injective u v (distinct _ _ (by rwa [←val,←val]))⟩

end AntimagicTrees
