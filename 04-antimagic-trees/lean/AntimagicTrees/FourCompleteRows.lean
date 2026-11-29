import AntimagicTrees.FourPhysicalSlots

namespace AntimagicTrees

def fourFixedCaps (gs : FourGroups) : List FourCapacity :=
  ((fourProfileCapacity gs 2).dropLast).dropLast

def fourFullCaps (gs : FourGroups) (pairs triples : Nat) : List FourCapacity :=
  fourFixedCaps gs ++ List.replicate pairs (none,[],2) ++ List.replicate triples (none,[],3)

def fourFixedSize (gs : FourGroups) := ((fourFixedCaps gs).map fun p => p.2.2).sum

structure FourCompleteRow where
  val : Fin 4 → Nat
  swap : Fin 4 → Fin 4
  data : List (List Nat)
  deriving Inhabited

def FourCompleteRow.Valid (q : Nat) (caps : List FourCapacity) (R : FourCompleteRow) : Prop :=
  R.data.flatten.Perm ((List.range (q-1)).map (·+1)) ∧
  (∀ i j, R.val i=R.val j → i=j) ∧ (∀ i j, R.swap i=R.swap j → i=j) ∧
  (∀ i : Fin 4, ∃ c∈caps, c.1=some i ∧ c.2.2=1) ∧
  (∀ i : Fin 4, ∃ c∈caps, i∈c.2.1) ∧ caps.length=R.data.length ∧ ∀ p∈caps.zip R.data, p.2.length=p.1.2.2 ∧
    (∀ i∈p.1.2.1, R.val i∈p.2) ∧
    match p.1.1 with
    | none => p.2.sum%q=0
    | some i => (R.val i+p.2.sum)%q=R.val (R.swap i)

instance (q caps R) : Decidable (FourCompleteRow.Valid q caps R) := by
  unfold FourCompleteRow.Valid
  have dec (p : FourCapacity × List Nat) : Decidable (match p.1.1 with
    | none => p.2.sum%q=0
    | some i => (R.val i+p.2.sum)%q=R.val (R.swap i)) := by cases p.1.1 <;> infer_instance
  infer_instance

structure FourRowFamily (q : Nat) where
  groups : FourGroups
  rows : List FourCompleteRow
  size : rows.length=(if fourFixedSize groups≤q-1 then (q-1-fourFixedSize groups)/6+1 else 0)
  checked : ∀ p∈rows.zipIdx, p.1.Valid q
    (fourFullCaps groups ((q-1-fourFixedSize groups-6*p.2)/2) (2*p.2))

theorem full_row_from_family {q gs pairs triples} (families : List (FourRowFamily q))
    (included : gs∈families.map FourRowFamily.groups)
    (even : triples%2=0) (account : fourFixedSize gs+2*pairs+3*triples=q-1) :
    ∃ row : FourCompleteRow, row.Valid q (fourFullCaps gs pairs triples) := by
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp included
  let i := triples/2
  have len := F.size
  rw [if_pos (by omega)] at len
  have lt : i<F.rows.length := by dsimp [i]; omega
  have h : (F.rows[i],i)∈F.rows.zipIdx := by
    apply List.mem_iff_getElem.mpr
    exact ⟨i,by simpa using lt,by simp⟩
  have ok := F.checked _ h
  refine ⟨F.rows[i],?_⟩
  change (F.rows[i]).Valid q (fourFullCaps _ ((q-1-fourFixedSize _-6*i)/2) (2*i)) at ok
  rwa [show (q-1-fourFixedSize F.groups-6*i)/2=pairs by dsimp [i]; omega,
    show 2*i=triples by dsimp [i]; omega] at ok

private theorem rowLoad {q} (xs : FourSlots q) (ds : List (List Nat))
    (len : xs.length=ds.length) (wd : ∀ p∈xs.zip ds,p.2.length=p.1.2.2.2) (v : Fin q) :
    (putBlocks ((xs.zip ds).map fun p => (p.1.1,p.2)) v).length=slotLoad xs v := by
  induction xs generalizing ds with
  | nil => simp [putBlocks,slotLoad]
  | cons x xs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have ht := ih ds (by simpa using len) (fun p hp => wd _ (by simp [hp]))
      have hd : d.length=x.2.2.2 := wd (x,d) (by simp)
      by_cases eq : x.1=v
      · simp [putBlocks,slotLoad,eq,hd] at ht ⊢; omega
      · simpa [putBlocks,slotLoad,eq,Ne.symm eq] using ht

theorem gracefulAt_of_complete_row {q} (T : FinTree q) (r : Fin q) (site : Fin 4 → Fin q)
    (apart : ∀ i, site i≠r) (si : ∀ i j, site i=site j → i=j)
    (unary : ∀ i, (children T r (site i)).length=1)
    (slots : FourSlots q) (owner : ∀ s∈slots, ∀ i, s.2.1=some i → s.1=site i)
    (pin : ∀ s∈slots, ∀ i∈s.2.2.1, s.1=parent T r (site i))
    (cap : ∀ v, slotLoad slots v=(children T r v).length)
    (R : FourCompleteRow) (valid : R.Valid q (slots.map Prod.snd)) : GracefulAt T r := by
  obtain ⟨all,vi,pi,owned,pinned,he,values⟩ := valid
  rw [List.length_map] at he
  let xs := slots.zip R.data
  let placed := xs.map fun p => (p.1.1,p.2)
  let B := putBlocks placed
  have proj : xs.map Prod.snd=R.data := List.map_snd_zip (by omega)
  have leftProj : xs.map Prod.fst=slots := List.map_fst_zip (by omega)
  have chk p (hp : p∈xs) := values (p.1.2,p.2) (by
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩)
  have width v : (B v).length=(children T r v).length :=
    (rowLoad slots R.data he (fun p hp => (chk p hp).1) v).trans (cap v)
  have mem p (hp : p∈xs) x (hx : x∈p.2) : x∈B p.1.1 :=
    List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,by simpa using hx⟩
  apply gracefulAt_of_marked_blocks T r site R.val R.swap apart si vi pi B (fun v => (width v).symm)
  · apply (putBlocks_perm placed).trans
    rw [←proj] at all
    simpa [placed,List.flatMap_map,Function.comp_def,List.flatMap] using all
  · intro i
    obtain ⟨_,hm,hi⟩ := pinned i
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (leftProj.symm ▸ hs)
    subst s
    rw [←pin _ hs i hi]
    exact mem _ hp _ ((chk _ hp).2.1 i hi)
  · intro i
    obtain ⟨_,hm,hi,one⟩ := owned i
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp (leftProj.symm ▸ hs)
    subst s
    obtain ⟨x,hx⟩ := singleton_of_length p.2 ((chk p hp).1.trans one)
    have inside := mem _ hp x (by simp [hx])
    rw [owner _ hs i hi] at inside
    obtain ⟨y,hy⟩ := singleton_of_length (B (site i)) ((width _).trans (unary i))
    have same : x=y := by simpa [hy] using inside
    have h := (chk p hp).2.2
    simpa [hi,hx,hy,same] using h
  · intro v outside
    have zero p (hp : p∈xs) (eq : p.1.1=v) : p.2.sum%q=0 := by
      have h := (chk p hp).2.2
      cases own : p.1.2.1 with
      | none => simpa [own] using h
      | some i => exact False.elim (outside i ((owner _ (List.of_mem_zip hp).1 i own).symm.trans eq))
    have sum (ys : List ((Fin q × FourCapacity) × List Nat)) (sub : ∀ p∈ys,p∈xs) :
        (putBlocks (ys.map fun p => (p.1.1,p.2)) v).sum%q=0 := by
      induction ys with
      | nil => simp [putBlocks]
      | cons p ps ih =>
        have ht := ih (fun p hp => sub _ (by simp [hp]))
        by_cases eq : p.1.1=v
        · simpa [putBlocks,eq,List.sum_append_nat,Nat.add_mod,zero _ (sub _ (by simp)) eq] using ht
        · simpa [putBlocks,Ne.symm eq] using ht
    exact sum xs (fun _ h => h)

end AntimagicTrees
