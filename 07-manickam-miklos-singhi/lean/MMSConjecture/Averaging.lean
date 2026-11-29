import MMSConjecture.Targets

namespace MMSConjecture

private def mass (l : List α) (f : α → Nat) : Nat := (l.map f).sum

private theorem mass_cons : mass (a :: l) f = f a + mass l f := rfl

private theorem mass_const (l : List α) (v : Nat) : mass l (fun _ => v) = l.length * v := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => simp [mass_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem mass_add (l : List α) (f g : α → Nat) :
    mass l (fun a => f a + g a) = mass l f + mass l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mass_cons, ih]; ac_rfl

private theorem mass_congr (l : List α) {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) :
    mass l f = mass l g := by simp [mass, List.map_congr_left h]

private theorem mass_le (l : List α) {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    mass l f ≤ mass l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h _ (by simp)) (ih fun b hb => h _ (by simp [hb]))

private def picks : List α → List (α × List α)
  | [] => []
  | a :: l => (a, l) :: (picks l).map (fun (b, r) => (b, a :: r))

private theorem picks_length (l : List α) : (picks l).length = l.length := by
  induction l <;> simp_all [picks]

private theorem picks_perm {z : α × List α} {l : List α} (h : z ∈ picks l) :
    (z.1 :: z.2).Perm l := by
  induction l generalizing z with
  | nil => simp [picks] at h
  | cons a l ih =>
    simp only [picks,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨⟨b,r⟩,hr,rfl⟩
    · exact .refl _
    · exact (List.Perm.swap _ _ _).trans ((ih hr).cons a)

private theorem mass_pick (l : List α) (f : α → Nat) :
    mass (picks l) (fun z => f z.1) = mass l f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [picks,mass_cons]
    congr 1
    simpa [mass,List.map_map,Function.comp_def] using ih

private def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

-- Sum a statistic over all assignments of the weights, retaining multiplicities.
private def avg (ws : List Int) (slots : List α) (f : List (α × Int) → Nat) : Nat :=
  match ws with
  | [] => f []
  | w :: rest => mass (picks slots) (fun (a,r) => avg rest r (fun s => f ((a,w)::s)))

private theorem avg_lower (ws : List Int) (slots : List α) (f : List (α × Int) → Nat)
    (d : Nat) (hlen : slots.length = ws.length)
    (h : ∀ s : List (α × Int), (s.map Prod.fst).Perm slots → s.map Prod.snd = ws → d ≤ f s) :
    fact ws.length * d ≤ avg ws slots f := by
  induction ws generalizing slots f with
  | nil =>
    have he : slots = [] := List.length_eq_zero_iff.mp hlen
    subst slots
    simpa [fact,avg] using h [] (.refl _) rfl
  | cons w ws ih =>
    simp only [avg,List.length_cons,fact,Nat.mul_assoc]
    have hp : (picks slots).length = ws.length + 1 := (picks_length _).trans hlen
    rw [← hp, ← mass_const]
    apply mass_le
    intro ⟨a,r⟩ hr
    have ha := picks_perm hr
    have hl := ha.length_eq
    apply ih r _ (by simpa using hl.trans hlen)
    intro s hs hw
    exact h ((a,w)::s) ((hs.cons a).trans ha) (by simp [hw])

private theorem avg_add (ws : List Int) (l : List α) (f g : List (α × Int) → Nat) :
    avg ws l (fun s => f s + g s) = avg ws l f + avg ws l g := by
  induction ws generalizing l f g with
  | nil => rfl
  | cons w ws ih =>
    simp only [avg]
    rw [← mass_add]
    apply mass_congr
    intro ⟨a,r⟩ _
    exact ih r _ _

private theorem avg_zero (ws : List Int) (l : List α) :
    avg ws l (fun _ => 0) = 0 := by
  induction ws generalizing l with
  | nil => rfl
  | cons w ws ih => simp [avg,ih,mass_const]

private theorem avg_mass (ws : List Int) (l : List α) (es : List β)
    (f : β → List (α × Int) → Nat) :
    avg ws l (fun s => mass es (fun e => f e s)) = mass es (fun e => avg ws l (f e)) := by
  induction es with
  | nil => exact avg_zero _ _
  | cons e es ih => simp only [mass_cons,avg_add,ih]

/-- Count k-subsets whose weight plus a given offset is nonnegative. -/
def countAt (k : Nat) (ws : List Int) (offset : Int) : Nat :=
  ((sublistsOfLen k ws).filter (fun s => decide (0 ≤ offset + s.sum))).length

theorem count_step (w : Int) (ws : List Int) (k : Nat) (t : Int) :
    countAt (k+1) (w::ws) t = countAt k ws (t+w) + countAt (k+1) ws t := by
  simp [countAt,sublistsOfLen,List.filter_map,Function.comp_def,
    List.sum_cons,Int.add_assoc,List.filter_append] <;> rfl

private def edgeSum (p : α → Bool) (s : List (α × Int)) : Int :=
  (s.map (fun (a,w) => if p a then w else 0)).sum

private theorem mass_if (l : List α) (p : α → Bool) (x y : Nat) :
    mass l (fun a => if p a then x else y) = l.countP p * x + l.countP (fun a => !p a) * y := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => cases h : p a <;> simp [mass_cons, ih, h, Nat.add_mul] <;> omega

private theorem count_both (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun a => !p a) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h] <;> omega


/-- Sum a function of the selected weight over all k-subsets, with a running offset. -/
def selectValue (F : Int → Nat) : Nat → List Int → Int → Nat
  | 0, _, t => F t
  | _+1, [], _ => 0
  | k+1, w::ws, t => selectValue F k ws (t+w) + selectValue F (k+1) ws t

private theorem select_step (F : Int → Nat) (w : Int) (ws : List Int) (k : Nat) (t : Int) :
    selectValue F (k+1) (w::ws) t = selectValue F k ws (t+w) + selectValue F (k+1) ws t := rfl

private theorem select_count (ws : List Int) (k : Nat) (t : Int) :
    selectValue (fun u => if 0 ≤ u then 1 else 0) k ws t = countAt k ws t := by
  induction ws generalizing k t with
  | nil => cases k with
    | zero => by_cases ht : 0 ≤ t <;> simp [selectValue,countAt,sublistsOfLen,ht]
    | succ k => rfl
  | cons w ws ih => cases k with
    | zero => by_cases ht : 0 ≤ t <;> simp [selectValue,countAt,sublistsOfLen,ht]
    | succ k => rw [select_step,count_step,ih,ih]

private theorem select_too_many (F : Int → Nat) (ws : List Int) (k : Nat) (h : ws.length < k) (t : Int) :
    selectValue F k ws t = 0 := by
  induction ws generalizing k t with
  | nil => cases k <;> simp_all [selectValue]
  | cons w ws ih =>
    cases k with
    | zero => omega
    | succ k => rw [select_step,ih k (by simpa using h),ih (k+1) (by simp at h; omega)]

private theorem marginal_step (F : Int → Nat) (j u : Nat) (ws : List Int) (w t : Int)
    (hl : j + u = ws.length + 1) :
    j * (fact (j-1) * fact u * selectValue F (j-1) ws (t+w)) +
      u * (fact j * fact (u-1) * selectValue F j ws t) =
    fact j * fact u * selectValue F j (w::ws) t := by
  cases j with
  | zero =>
    cases u with
    | zero => omega
    | succ u => simp [fact,selectValue,Nat.mul_assoc]
  | succ j =>
    cases u with
    | zero =>
      rw [select_step,select_too_many F ws (j+1) (by omega)]
      simp [fact,Nat.mul_assoc]
    | succ u =>
      rw [select_step]
      simp only [Nat.succ_sub_one,fact,Nat.mul_add]
      ac_rfl

private theorem avg_select (F : Int → Nat) (ws : List Int) (l : List α) (p : α → Bool) (t : Int)
    (hl : l.length = ws.length) :
    avg ws l (fun s => F (t + edgeSum p s)) =
    fact (l.countP p) * fact (l.countP (fun a => !p a)) * selectValue F (l.countP p) ws t := by
  induction ws generalizing l t with
  | nil =>
    have he : l = [] := List.length_eq_zero_iff.mp hl
    subst l
    simp [avg,edgeSum,fact,selectValue]
  | cons w ws ih =>
    let j := l.countP p
    let u := l.countP (fun a => !p a)
    let pos := fact (j-1) * fact u * selectValue F (j-1) ws (t+w)
    let neg := fact j * fact (u-1) * selectValue F j ws t
    change mass (picks l) _ = fact j * fact u * selectValue F j (w::ws) t
    calc
      _ = mass (picks l) (fun z => if p z.1 then pos else neg) := by
        apply mass_congr
        intro ⟨a,r⟩ hr
        have hp := picks_perm hr
        have hlen : r.length = ws.length := by simpa using hp.length_eq.trans hl
        have hj := hp.countP_eq (p := p)
        have hu := hp.countP_eq (p := fun a => !p a)
        cases ha : p a
        · have h1 : r.countP p = j := by simpa [ha,j] using hj
          have h2 : r.countP (fun a => !p a) = u-1 := by simp [ha,u] at hu ⊢; omega
          have h := ih r t hlen
          simp [ha,edgeSum,h1,h2,neg] at h ⊢
          exact h
        · have h1 : r.countP p = j-1 := by simp [ha,j] at hj ⊢; omega
          have h2 : r.countP (fun a => !p a) = u := by simpa [ha,u] using hu
          simpa [ha,edgeSum,h1,h2,pos,Int.add_assoc] using ih r (t+w) hlen
      _ = j * pos + u * neg := by
        rw [mass_pick l (fun a => if p a then pos else neg),mass_if]
      _ = _ := marginal_step F j u ws w t ((count_both l p).trans hl)


private theorem avg_edge (ws : List Int) (l : List α) (p : α → Bool) (t : Int)
    (hl : l.length = ws.length) :
    avg ws l (fun s => if 0 ≤ t + edgeSum p s then 1 else 0) =
    fact (l.countP p) * fact (l.countP (fun a => !p a)) * countAt (l.countP p) ws t := by
  rw [← select_count]
  exact avg_select (fun u => if 0 ≤ u then 1 else 0) ws l p t hl

theorem binom_gt (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binom]
  | succ n ih => cases k with
    | zero => omega
    | succ k => simp [binom,ih k (by omega),ih (k+1) (by omega)]

private theorem binom_diag (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom,ih,binom_gt n (n+1) (by omega)]

private theorem fact_binom (j u : Nat) :
    fact j * fact u * binom (j+u) j = fact (j+u) := by
  induction j generalizing u with
  | zero => simp [fact,binom]
  | succ j ihj =>
    induction u with
    | zero => simp [fact,binom_diag]
    | succ u ihu =>
      have h₁ := ihj (u+1)
      have h₂ := ihu
      have hn : j+1+u = j+(u+1) := by omega
      rw [hn] at h₂
      rw [show j+1+(u+1) = j+(u+1)+1 by omega]
      change fact (j+1) * fact (u+1) *
        (binom (j+(u+1)) j + binom (j+(u+1)) (j+1)) =
        (j+(u+1)+1) * fact (j+(u+1))
      calc
        _ = (j+1) * (fact j * fact (u+1) * binom (j+(u+1)) j) +
            (u+1) * (fact (j+1) * fact u * binom (j+(u+1)) (j+1)) := by
              simp only [fact,Nat.mul_add]; ac_rfl
        _ = _ := by rw [h₁,h₂,← Nat.add_mul]; congr 1; omega

private theorem sublists_map (f : α → β) (l : List α) (k : Nat) :
    sublistsOfLen k (l.map f) = (sublistsOfLen k l).map (List.map f) := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => simp [sublistsOfLen,ih,List.map_map,Function.comp_def]

theorem count_weights (x : Fin n → Int) (k : Nat) :
    countAt k ((List.finRange n).map x) 0 = nonnegKSubsetCount k x := by
  simp [countAt,nonnegKSubsetCount,sublists_map,List.filter_map,Function.comp_def,subsetSum] <;> rfl

private theorem mass_filter (l : List α) (p : α → Prop) [DecidablePred p] :
    mass l (fun a => if p a then 1 else 0) = (l.filter fun a => decide (p a)).length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [mass_cons,h,ih,Nat.add_comm]

/-- A finite incidence certificate. Slots are vertices, and each Boolean predicate selects
    one edge. The local hypothesis counts good edges after weighting the slots in any order.
    A positive degree and the numerical incidence identity suffice for averaging. -/
theorem mms_of_uniform_incidence {α : Type} (slots : List α) (edges : List (α → Bool))
    (n k d : Nat) (hn : slots.length = n) (hk : 0 < k) (hkn : k ≤ n)
    (hd : 0 < d) (hunif : ∀ e ∈ edges, slots.countP e = k)
    (hinc : edges.length * k = n * d)
    (hlocal : ∀ s : List (α × Int), (s.map Prod.fst).Perm slots →
      0 ≤ (s.map Prod.snd).sum →
      d ≤ ((edges.filter (fun e => decide (0 ≤ (s.map (fun z => if e z.1 then z.2 else 0)).sum))).length)) :
    MMSHolds n k := by
  intro x hx
  let ws := (List.finRange n).map x
  have hw : ws.length = n := by simp [ws]
  let f := fun (e : α → Bool) (s : List (α × Int)) => if 0 ≤ edgeSum e s then 1 else 0
  have bound := avg_lower ws slots (fun s => mass edges (fun e => f e s)) d (hn.trans hw.symm)
    (fun s hp hs => by
      have h := hlocal s hp (by rw [hs]; exact hx)
      change d ≤ mass edges (fun e => if 0 ≤ edgeSum e s then 1 else 0)
      rw [mass_filter]
      exact h)
  rw [avg_mass,hw] at bound
  have heq : mass edges (fun e => avg ws slots (f e)) =
      edges.length * (fact k * fact (n-k) * nonnegKSubsetCount k x) := by
    rw [← mass_const]
    apply mass_congr
    intro e he
    have hj := hunif e he
    have hu := count_both slots e
    rw [hj,hn] at hu
    have hneg : slots.countP (fun a => !e a) = n-k := by omega
    simpa [f,hj,hneg,ws,count_weights] using avg_edge ws slots e 0 (hn.trans hw.symm)
  rw [heq] at bound
  cases k with
  | zero => omega
  | succ j =>
    cases n with
    | zero => omega
    | succ m =>
      have hjm : j + (m-j) = m := by omega
      have hfac := fact_binom j (m-j)
      rw [hjm] at hfac
      simp only [Nat.succ_sub_succ_eq_sub] at bound ⊢
      change (m+1) * fact m * d ≤ edges.length * ((j+1) * fact j * fact (m-j) * _) at bound
      rw [← hfac] at bound
      let factor := (m+1) * d * fact j * fact (m-j)
      have hb : factor * binom m j ≤ factor * nonnegKSubsetCount (j+1) x := by
        calc
          _ = (m+1) * (fact j * fact (m-j) * binom m j) * d := by dsimp [factor]; ac_rfl
          _ ≤ _ := bound
          _ = edges.length * (j+1) * fact j * fact (m-j) * nonnegKSubsetCount (j+1) x := by ac_rfl
          _ = _ := by rw [hinc]
      exact Nat.le_of_mul_le_mul_left hb (by
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ _) hd) (fact_pos _)) (fact_pos _))

theorem int_sum_perm {a b : List Int} (hp : a.Perm b) : a.sum = b.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b l => simp; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂


private theorem mass_comm (l : List α) (e : List β) (f : α → β → Nat) :
    mass l (fun a => mass e (f a)) = mass e (fun b => mass l (fun a => f a b)) := by
  induction l with
  | nil => simp [mass,List.map_const']
  | cons a l ih => simp only [mass_cons,mass_add,ih]

private def assigned [DecidableEq α] : List (α × Int) → α → Int
  | [], _ => 0
  | (a,w)::s, b => if b = a then w else assigned s b

private theorem assigned_mem [DecidableEq α] {s : List (α × Int)} (h : (s.map Prod.fst).Nodup)
    {z : α × Int} (hz : z ∈ s) : assigned s z.1 = z.2 := by
  induction s with
  | nil => simp at hz
  | cons v s ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hz with rfl | hm
    · simp [assigned]
    · have hn : z.1 ≠ v.1 := by
        intro he; apply h.1
        exact List.mem_map.mpr ⟨z,hm,he⟩
      simp [assigned,hn,ih h.2 hm]

/-- Pokrovskiy's averaging lemma for any positive-degree regular uniform hypergraph. -/
theorem mms_of_regular_hypergraph {α : Type} [DecidableEq α] (slots : List α)
    (edges : List (α → Bool)) (k d : Nat) (hslots : slots.Nodup)
    (hk : 0 < k) (hkn : k ≤ slots.length) (hd : 0 < d)
    (hunif : ∀ e ∈ edges, slots.countP e = k)
    (hreg : ∀ a ∈ slots, edges.countP (fun e => e a) = d)
    (hlocal : ∀ w : α → Int, 0 ≤ (slots.map w).sum →
      d ≤ (edges.filter (fun e => decide (0 ≤ (slots.map (fun a => if e a then w a else 0)).sum))).length) :
    MMSHolds slots.length k := by
  apply mms_of_uniform_incidence slots edges _ _ _ rfl hk hkn hd hunif
  · calc
      edges.length * k = mass edges (fun e => mass slots (fun a => if e a then 1 else 0)) := by
        rw [← mass_const]; apply mass_congr
        intro e he
        simp [mass_if,hunif e he]
      _ = mass slots (fun a => mass edges (fun e => if e a then 1 else 0)) := mass_comm _ _ _
      _ = slots.length * d := by
        rw [← mass_const]; apply mass_congr
        intro a ha
        simpa only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,hreg a ha] using
          mass_if edges (fun e => e a) 1 0
  · intro s hp hs
    let w := assigned s
    have hw (z : α × Int) (hz : z ∈ s) : w z.1 = z.2 := assigned_mem (hp.nodup_iff.mpr hslots) hz
    have hmap (f : α → Int → Int) : (s.map (fun z => f z.1 z.2)).sum =
        (slots.map (fun a => f a (w a))).sum := by
      calc
        _ = (s.map (fun z => f z.1 (w z.1))).sum := by
          congr 1
          apply List.map_congr_left
          intro z hz; rw [hw z hz]
        _ = _ := by simpa [List.map_map,Function.comp_def] using
                      int_sum_perm (hp.map (fun a => f a (w a)))
    have ht := hmap (fun _ w => w)
    have h := hlocal w (by rw [← ht]; exact hs)
    have he (e : α → Bool) := hmap (fun a w => if e a then w else 0)
    simpa only [he] using h


private theorem mass_scale (l : List α) (c : Nat) (f : α → Nat) :
    mass l (fun a => c*f a) = c*mass l f := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => simp only [mass_cons,ih,Nat.mul_add]

private theorem avg_scale (ws : List Int) (l : List α) (c : Nat) (f : List (α × Int) → Nat) :
    avg ws l (fun s => c*f s) = c*avg ws l f := by
  induction ws generalizing l f with
  | nil => rfl
  | cons w ws ih => simp only [avg,ih,mass_scale]

private theorem avg_congr (ws : List Int) (l : List α) {f g : List (α × Int) → Nat}
    (hl : l.length = ws.length)
    (h : ∀ s : List (α × Int), (s.map Prod.fst).Perm l → s.map Prod.snd = ws → f s = g s) :
    avg ws l f = avg ws l g := by
  induction ws generalizing l f g with
  | nil =>
    have he : l = [] := List.length_eq_zero_iff.mp hl
    subst l; exact h [] (.refl _) rfl
  | cons w ws ih =>
    apply mass_congr
    intro ⟨a,r⟩ hr
    have hp := picks_perm hr
    apply ih r (by simpa using hp.length_eq.trans hl)
    intro s hs hw
    exact h ((a,w)::s) ((hs.cons _).trans hp) (by simp [hw])

/-- Two independent vertex pools, with p edges meeting the first pool in s vertices
    and the second in t. A local guarantee of s good edges transfers to the layer. -/
theorem layer_of_incidence (xs ys : List Int) (P : List α) (N : List β)
    (edges : List ((α → Bool) × (β → Bool))) (s t : Nat)
    (hp : P.length = xs.length) (hn : N.length = ys.length)
    (he : edges.length = xs.length) (hs : 0 < s) (hsp : s ≤ xs.length) (htn : t ≤ ys.length)
    (hunif : ∀ e ∈ edges, P.countP e.1 = s ∧ N.countP e.2 = t)
    (hlocal : ∀ (u : List (α × Int)) (v : List (β × Int)), (u.map Prod.fst).Perm P →
      u.map Prod.snd = xs → (v.map Prod.fst).Perm N → v.map Prod.snd = ys →
      s ≤ (edges.filter (fun e => decide (0 ≤
        (u.map (fun z => if e.1 z.1 then z.2 else 0)).sum +
        (v.map (fun z => if e.2 z.1 then z.2 else 0)).sum))).length) :
    binom (xs.length-1) (s-1) * binom ys.length t ≤ selectValue (countAt t ys) s xs 0 := by
  let f := fun (e : (α → Bool) × (β → Bool)) (u : List (α × Int)) (v : List (β × Int)) =>
    if 0 ≤ edgeSum e.1 u + edgeSum e.2 v then 1 else 0
  have h := avg_lower xs P (fun u => avg ys N (fun v => mass edges (fun e => f e u v)))
    (fact ys.length*s) hp (by
      intro u hu hwu
      apply avg_lower ys N _ s hn
      intro v hv hwv
      change s ≤ mass edges (fun e => if 0 ≤ edgeSum e.1 u + edgeSum e.2 v then 1 else 0)
      rw [mass_filter]
      exact hlocal u v hu hwu hv hwv)
  let A := fact s * fact (xs.length-s)
  let B := fact t * fact (ys.length-t)
  have hv (e) (he' : e ∈ edges) (u : List (α × Int)) :
      avg ys N (f e u) = B * countAt t ys (edgeSum e.1 u) := by
    have hj := (hunif e he').2
    have hh := count_both N e.2
    rw [hj,hn] at hh
    simpa only [B,hj,show N.countP (fun a => !e.2 a) = ys.length-t by omega] using
      avg_edge ys N e.2 (edgeSum e.1 u) hn
  have hu (e) (he' : e ∈ edges) :
      avg xs P (fun u => avg ys N (f e u)) = B*A*selectValue (countAt t ys) s xs 0 := by
    rw [avg_congr xs P hp (fun u _ _ => hv e he' u),avg_scale]
    have hj := (hunif e he').1
    have hh := count_both P e.1
    rw [hj,hp] at hh
    have hv' := avg_select (countAt t ys) xs P e.1 0 hp
    simp only [Int.zero_add,hj,show P.countP (fun a => !e.1 a) = xs.length-s by omega] at hv'
    rw [hv']; dsimp [A]; ac_rfl
  have houter : avg xs P (fun u => avg ys N (fun v => mass edges (fun e => f e u v))) =
      xs.length * (B*A*selectValue (countAt t ys) s xs 0) := by
    simp only [avg_mass]
    rw [← he,← mass_const]
    apply mass_congr
    exact hu
  rw [houter] at h
  have hB : B * binom ys.length t = fact ys.length := by
    simpa only [B,show t+(ys.length-t)=ys.length by omega] using fact_binom t (ys.length-t)
  have hA : A * binom (xs.length-1) (s-1) * xs.length = fact xs.length * s := by
    obtain ⟨j,hj⟩ : ∃ j, s = j+1 := ⟨s-1,by omega⟩
    obtain ⟨m,hm⟩ : ∃ m, xs.length = m+1 := ⟨xs.length-1,by omega⟩
    have hfac := fact_binom j (m-j)
    rw [show j+(m-j)=m by omega] at hfac
    simp only [A,hj,hm,Nat.succ_sub_succ_eq_sub,fact]
    rw [← hfac]; ac_rfl
  let c := xs.length * (B*A)
  have hc : c*(binom (xs.length-1) (s-1)*binom ys.length t) ≤ c*selectValue (countAt t ys) s xs 0 := by
    calc
      _ = (A*binom (xs.length-1) (s-1)*xs.length)*(B*binom ys.length t) := by dsimp [c]; ac_rfl
      _ = fact xs.length*(fact ys.length*s) := by rw [hA,hB]; ac_rfl
      _ ≤ _ := h
      _ = _ := by dsimp [c]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hc (Nat.mul_pos (by omega)
    (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (Nat.mul_pos (fact_pos _) (fact_pos _))))

end MMSConjecture
namespace MMSConjecture

structure PoolEvent (α β : Type) where
  keepPositive : α → Bool
  keepNegative : β → Bool
  charge : Nat

def poolDiagonal : Nat → (Nat → Nat → Nat) → Nat
  | 0, f => f 0 0
  | k+1, f => f 0 (k+1) + poolDiagonal k (fun i j => f (i+1) j)

private theorem poolDiagonal_add (k : Nat) (f g : Nat → Nat → Nat) :
    poolDiagonal k (fun i j => f i j + g i j) = poolDiagonal k f + poolDiagonal k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [poolDiagonal,ih]; ac_rfl

private theorem poolDiagonal_le (k : Nat) (f g : Nat → Nat → Nat)
    (h : ∀ i j, i+j=k → f i j ≤ g i j) : poolDiagonal k f ≤ poolDiagonal k g := by
  induction k generalizing f g with
  | zero => exact h 0 0 rfl
  | succ k ih => exact Nat.add_le_add (h 0 (k+1) (by omega)) (ih _ _ (fun i j he => h (i+1) j (by omega)))

private theorem poolDiagonal_zero (k : Nat) : poolDiagonal k (fun _ _ => 0) = 0 := by
  induction k <;> simp_all [poolDiagonal]

private theorem poolDiagonal_count (xs ys : List Int) (k : Nat) (w : Int) :
    poolDiagonal k (fun i j => selectValue (countAt j ys) i xs w) = countAt k (xs++ys) w := by
  induction xs generalizing k w with
  | nil => cases k <;> simp [poolDiagonal,selectValue,poolDiagonal_zero]
  | cons x xs ih => cases k with
    | zero => simp [poolDiagonal,selectValue,countAt,sublistsOfLen]
    | succ k =>
      have h := ih (k+1) w
      simp only [poolDiagonal,selectValue] at h
      rw [List.cons_append,count_step]
      change countAt (k+1) ys w + poolDiagonal k (fun i j =>
        selectValue (countAt j ys) i xs (w+x) + selectValue (countAt j ys) (i+1) xs w) = _
      rw [poolDiagonal_add,ih]; omega

private theorem poolDiagonal_scale (k c : Nat) (f : Nat → Nat → Nat) :
    poolDiagonal k (fun i j => c*f i j) = c*poolDiagonal k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [poolDiagonal,ih,Nat.mul_add]

private theorem avg_diagonal (xs : List Int) (slots : List α) (k : Nat)
    (f : Nat → Nat → List (α × Int) → Nat) :
    avg xs slots (fun a => poolDiagonal k (fun i j => f i j a)) = poolDiagonal k (fun i j => avg xs slots (f i j)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [poolDiagonal,avg_add,ih]

def poolEventScore (es : List (PoolEvent α β)) (u : List (α × Int)) (v : List (β × Int)) : Nat :=
  (es.map fun e => e.charge*(decide (0 ≤ (u.map (fun z => if e.keepPositive z.1 then z.2 else 0)).sum +
    (v.map (fun z => if e.keepNegative z.1 then z.2 else 0)).sum)).toNat).sum

private theorem indicator_eq (P : Prop) [Decidable P] : (decide P).toNat = (if P then 1 else 0) := by
  by_cases h : P <;> simp [h]

private theorem pool_layer_average (xs ys : List Int) (P : List α) (N : List β)
    (hp : P.length=xs.length) (hn : N.length=ys.length)
    (es : List (PoolEvent α β)) (s t scale : Nat)
    (uniform : ∀ e∈es, P.countP e.keepPositive=s ∧ N.countP e.keepNegative=t)
    (capacity : (es.map PoolEvent.charge).sum ≤ scale*(binom xs.length s * binom ys.length t)) :
    avg xs P (fun u => avg ys N (fun v => poolEventScore es u v)) ≤
      fact xs.length*fact ys.length*scale*selectValue (countAt t ys) s xs 0 := by
  let A := fact s * fact (xs.length-s)
  let B := fact t * fact (ys.length-t)
  let f := fun (e : PoolEvent α β) (u : List (α × Int)) (v : List (β × Int)) =>
    (decide (0 ≤ edgeSum e.keepPositive u + edgeSum e.keepNegative v)).toNat
  have he (e) (mem : e∈es) (u : List (α × Int)) :
      avg ys N (f e u)=B*countAt t ys (edgeSum e.keepPositive u) := by
    have hj := (uniform e mem).2
    have hh := count_both N e.keepNegative
    rw [hj,hn] at hh
    simpa only [f,B,hj,show N.countP (fun z => !e.keepNegative z)=ys.length-t by omega,
      indicator_eq] using avg_edge ys N e.keepNegative (edgeSum e.keepPositive u) hn
  have hu (e) (mem : e∈es) :
      avg xs P (fun u => avg ys N (f e u))=B*A*selectValue (countAt t ys) s xs 0 := by
    rw [avg_congr xs P hp (fun u _ _ => he e mem u),avg_scale]
    have hj := (uniform e mem).1
    have hh := count_both P e.keepPositive
    rw [hj,hp] at hh
    have h := avg_select (countAt t ys) xs P e.keepPositive 0 hp
    simp only [Int.zero_add,hj,show P.countP (fun z => !e.keepPositive z)=xs.length-s by omega] at h
    rw [h]; dsimp [A]; ac_rfl
  have eq : avg xs P (fun u => avg ys N (fun v => poolEventScore es u v)) =
      (es.map PoolEvent.charge).sum*(B*A*selectValue (countAt t ys) s xs 0) := by
    change avg xs P (fun u => avg ys N (fun v => mass es (fun e => e.charge*f e u v))) = _
    simp only [avg_mass,avg_scale]
    calc
      _ = mass es (fun e => e.charge*(B*A*selectValue (countAt t ys) s xs 0)) :=
        mass_congr es (fun e mem => by rw [hu e mem])
      _ = _ := by
        clear uniform capacity he hu
        induction es with
        | nil => simp [mass]
        | cons e es ih => simp only [mass_cons,List.map_cons,List.sum_cons,Nat.add_mul]; exact congrArg _ ih
  rw [eq]
  cases es with
  | nil => simp
  | cons e es =>
    obtain ⟨hs,ht⟩ := uniform e (by simp)
    have hp' : s≤xs.length := by rw [←hp,←hs]; exact List.countP_le_length
    have hn' : t≤ys.length := by rw [←hn,←ht]; exact List.countP_le_length
    have hA : A*binom xs.length s=fact xs.length := by
      simpa only [A,show s+(xs.length-s)=xs.length by omega] using fact_binom s (xs.length-s)
    have hB : B*binom ys.length t=fact ys.length := by
      simpa only [B,show t+(ys.length-t)=ys.length by omega] using fact_binom t (ys.length-t)
    calc
      _ ≤ (scale*(binom xs.length s*binom ys.length t))*(B*A*selectValue (countAt t ys) s xs 0) :=
        Nat.mul_le_mul_right _ capacity
      _ = _ := by rw [←hA,←hB]; ac_rfl

/-- Average independently over two pools. A weighted family can mix physical
layers, as long as its total charge in each layer respects that layer's size. -/
theorem count_of_pool_events (xs ys : List Int) (P : List α) (N : List β)
    (k scale target : Nat) (hs : 0<scale) (hp : P.length=xs.length) (hn : N.length=ys.length)
    (events : Nat → Nat → List (PoolEvent α β))
    (uniform : ∀ i j, i+j=k → ∀ e∈events i j, P.countP e.keepPositive=i ∧ N.countP e.keepNegative=j)
    (capacity : ∀ i j, i+j=k → ((events i j).map PoolEvent.charge).sum ≤ scale*(binom xs.length i*binom ys.length j))
    (localCount : ∀ (u : List (α × Int)) (v : List (β × Int)), (u.map Prod.fst).Perm P →
      u.map Prod.snd=xs → (v.map Prod.fst).Perm N → v.map Prod.snd=ys →
      scale*target ≤ poolDiagonal k (fun i j => poolEventScore (events i j) u v)) :
    target ≤ countAt k (xs++ys) 0 := by
  let f := fun (i j : Nat) (u : List (α × Int)) (v : List (β × Int)) => poolEventScore (events i j) u v
  have low := avg_lower xs P (fun u => avg ys N (fun v => poolDiagonal k (fun i j => f i j u v)))
    (fact ys.length*(scale*target)) hp (fun u hu hx => avg_lower ys N _ _ hn (fun v hv hy => localCount u v hu hx hv hy))
  simp only [avg_diagonal] at low
  let c := fact xs.length*fact ys.length*scale
  have hcmp : c*target ≤ c*countAt k (xs++ys) 0 :=
    calc
      c*target = fact xs.length*(fact ys.length*(scale*target)) := by dsimp [c]; ac_rfl
      _ ≤ _ := low
      _ ≤ poolDiagonal k (fun i j => c*selectValue (countAt j ys) i xs 0) :=
        poolDiagonal_le k _ _ (fun i j hij => pool_layer_average xs ys P N hp hn (events i j) i j scale
          (uniform i j hij) (capacity i j hij))
      _ = _ := by rw [poolDiagonal_scale,poolDiagonal_count]
  exact Nat.le_of_mul_le_mul_left hcmp (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) hs)

end MMSConjecture
namespace MMSConjecture

theorem lower_pool_layer (xs ys : List Int) (P : List α) (N : List β)
    (s t scale target : Nat) (hp : P.length=xs.length) (hn : N.length=ys.length)
    (es : List (PoolEvent α β))
    (uniform : ∀ e∈es, P.countP e.keepPositive=s ∧ N.countP e.keepNegative=t)
    (capacity : (es.map PoolEvent.charge).sum≤scale*(binom xs.length s*binom ys.length t))
    (localCount : ∀ (u : List (α × Int)) (v : List (β × Int)), (u.map Prod.fst).Perm P →
      u.map Prod.snd=xs → (v.map Prod.fst).Perm N → v.map Prod.snd=ys → target≤poolEventScore es u v) :
    target≤scale*selectValue (countAt t ys) s xs 0 := by
  have lo := avg_lower xs P (fun u => avg ys N (fun v => poolEventScore es u v))
    (fact ys.length*target) hp (fun u hu hxu => avg_lower ys N _ target hn (fun v hv hyv => localCount u v hu hxu hv hyv))
  have gt := pool_layer_average xs ys P N hp hn es s t scale uniform capacity
  have factor : (fact xs.length*fact ys.length)*target≤(fact xs.length*fact ys.length)*(scale*selectValue (countAt t ys) s xs 0) := by
    simpa only [Nat.mul_assoc] using Nat.le_trans lo gt
  exact Nat.le_of_mul_le_mul_left factor (Nat.mul_pos (fact_pos _) (fact_pos _))

/-- Reserve a fraction of each layer for an independent lower bound. Weighted
events account for the rest of the layer under separate pool permutations. -/
theorem count_from_layer_floors (xs ys : List Int) (P : List α) (N : List β)
    (k scale target localTarget : Nat) (hscale : 0<scale) (hp : P.length=xs.length) (hn : N.length=ys.length)
    (events : Nat→Nat→List (PoolEvent α β)) (reserved floor : Nat→Nat→Nat)
    (hr : ∀ i j, i+j=k → reserved i j≤scale)
    (hf : ∀ i j, i+j=k → floor i j≤selectValue (countAt j ys) i xs 0)
    (budget : scale*target≤localTarget+poolDiagonal k (fun i j => reserved i j*floor i j))
    (uniform : ∀ i j, i+j=k → ∀ e∈events i j, P.countP e.keepPositive=i ∧ N.countP e.keepNegative=j)
    (cap : ∀ i j, i+j=k → ((events i j).map PoolEvent.charge).sum≤
      (scale-reserved i j)*(binom xs.length i*binom ys.length j))
    (localCount : ∀ (u : List (α × Int)) (v : List (β × Int)), (u.map Prod.fst).Perm P →
      u.map Prod.snd=xs → (v.map Prod.fst).Perm N → v.map Prod.snd=ys →
      localTarget≤poolDiagonal k (fun i j => poolEventScore (events i j) u v)) :
    target≤countAt k (xs++ys) 0 := by
  let f := fun (i j : Nat) (u : List (α × Int)) (v : List (β × Int)) => poolEventScore (events i j) u v
  let layer := fun i j => selectValue (countAt j ys) i xs 0
  let c := fact xs.length*fact ys.length
  have lo := avg_lower xs P (fun u => avg ys N (fun v => poolDiagonal k (fun i j => f i j u v)))
    (fact ys.length*localTarget) hp (fun u hu hxu => avg_lower ys N _ _ hn (fun v hv hyv => localCount u v hu hxu hv hyv))
  simp only [avg_diagonal] at lo
  have upper : c*localTarget≤c*poolDiagonal k (fun i j => (scale-reserved i j)*layer i j) := by
    rw [←poolDiagonal_scale]
    calc
      _ = fact xs.length*(fact ys.length*localTarget) := by dsimp [c]; ac_rfl
      _ ≤ _ := lo
      _ ≤ _ := poolDiagonal_le k _ _ (fun i j he => by
        have one := pool_layer_average xs ys P N hp hn (events i j) i j (scale-reserved i j) (uniform i j he) (cap i j he)
        simpa only [c,layer,f,Nat.mul_assoc] using one)
  have bound := Nat.le_of_mul_le_mul_left upper (Nat.mul_pos (fact_pos _) (fact_pos _))
  apply Nat.le_of_mul_le_mul_left _ hscale
  calc
    scale*target ≤ _ := budget
    _ ≤ _ := Nat.add_le_add_right bound _
    _ = poolDiagonal k (fun i j => (scale-reserved i j)*layer i j+reserved i j*floor i j) := (poolDiagonal_add _ _ _).symm
    _ ≤ poolDiagonal k (fun i j => scale*layer i j) := poolDiagonal_le k _ _ (fun i j he => by
      have nd := hr i j he
      have lower := Nat.mul_le_mul_left (reserved i j) (hf i j he)
      have eq : (scale-reserved i j)*layer i j+reserved i j*layer i j=scale*layer i j := by
        rw [←Nat.add_mul,Nat.sub_add_cancel nd]
      rw [←eq]; exact Nat.add_le_add_left lower _)
    _ = _ := by rw [poolDiagonal_scale]; exact congrArg (Nat.mul scale) (poolDiagonal_count xs ys k 0)

end MMSConjecture

namespace MMSConjecture

structure PoolClaim where
  covered : Nat
  capacity : List Nat
  deriving DecidableEq

def PoolClaim.weight (c : PoolClaim) (i : Nat) := c.capacity[i]?.getD 0
def PoolClaim.bound (c : PoolClaim) (xs ys : List Int) :=
  c.covered ≤ poolDiagonal 8 (fun i j => c.weight i * selectValue (countAt j ys) i xs 0)

theorem PoolClaim.of_events (c : PoolClaim) (xs ys : List Int) (P : List α) (N : List β)
    (hp : P.length=xs.length) (hn : N.length=ys.length)
    (events : Nat → Nat → List (PoolEvent α β))
    (uniform : ∀ i j, i+j=8 → ∀ e∈events i j, P.countP e.keepPositive=i ∧ N.countP e.keepNegative=j)
    (capacity : ∀ i j, i+j=8 → ((events i j).map PoolEvent.charge).sum≤c.weight i*(binom xs.length i*binom ys.length j))
    (localCount : ∀ (u : List (α × Int)) (v : List (β × Int)), (u.map Prod.fst).Perm P →
      u.map Prod.snd=xs → (v.map Prod.fst).Perm N → v.map Prod.snd=ys →
      c.covered≤poolDiagonal 8 (fun i j => poolEventScore (events i j) u v)) : c.bound xs ys := by
  let f := fun (i j : Nat) (u : List (α × Int)) (v : List (β × Int)) => poolEventScore (events i j) u v
  have lo := avg_lower xs P (fun u => avg ys N (fun v => poolDiagonal 8 (fun i j => f i j u v)))
    (fact ys.length*c.covered) hp (fun u hu hx => avg_lower ys N _ _ hn (fun v hv hy => localCount u v hu hx hv hy))
  simp only [avg_diagonal] at lo
  let m := fact xs.length*fact ys.length
  have cmp : m*c.covered≤m*poolDiagonal 8 (fun i j => c.weight i*selectValue (countAt j ys) i xs 0) := by
    rw [←poolDiagonal_scale]
    calc
      m*c.covered = fact xs.length*(fact ys.length*c.covered) := by dsimp [m]; ac_rfl
      _ ≤ _ := lo
      _ ≤ _ := poolDiagonal_le 8 _ _ (fun i j h => by
        simpa only [m,f,Nat.mul_assoc] using pool_layer_average xs ys P N hp hn (events i j) i j (c.weight i)
          (uniform i j h) (capacity i j h))
  exact Nat.le_of_mul_le_mul_left cmp (Nat.mul_pos (fact_pos _) (fact_pos _))

theorem PoolClaim.combine (cs : List PoolClaim) (xs ys : List Int) (scale target : Nat)
    (pos : 0<scale) (bounds : ∀ c∈cs,c.bound xs ys) (sum : scale*target≤(cs.map PoolClaim.covered).sum)
    (budget : ∀ i j,i+j=8 → (cs.map (fun c => c.weight i)).sum≤scale) : target≤countAt 8 (xs++ys) 0 := by
  let layer := fun i j => selectValue (countAt j ys) i xs 0
  have pooled (ls : List PoolClaim) (hh : ∀ c∈ls,c.bound xs ys) :
      (ls.map PoolClaim.covered).sum≤poolDiagonal 8 (fun i j => (ls.map (fun c => c.weight i)).sum*layer i j) := by
    induction ls with
    | nil => simp
    | cons c ls ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul,poolDiagonal_add]
      exact Nat.add_le_add (hh c (by simp)) (ih (fun z hz => hh z (by simp [hz])))
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    scale*target ≤ _ := Nat.le_trans sum (pooled cs bounds)
    _ ≤ poolDiagonal 8 (fun i j => scale*layer i j) :=
      poolDiagonal_le 8 _ _ (fun i j h => Nat.mul_le_mul_right _ (budget i j h))
    _ = _ := by rw [poolDiagonal_scale]; exact congrArg _ (poolDiagonal_count xs ys 8 0)

theorem PoolClaim.of_floors (c : PoolClaim) (f : Nat→Nat) (xs ys : List Int)
    (lower : ∀ i j, i+j=8 → f i≤selectValue (countAt j ys) i xs 0)
    (budget : c.covered≤poolDiagonal 8 (fun i _ => c.weight i*f i)) : c.bound xs ys :=
  Nat.le_trans budget (poolDiagonal_le 8 _ _ (fun i j h => Nat.mul_le_mul_left _ (lower i j h)))

theorem mixed_diagonal_single {n s t : Nat} (h : s+t=n) (x : Nat) :
    poolDiagonal n (fun a b => if s=a ∧ t=b then x else 0)=x := by
  induction n generalizing s t with
  | zero =>
    obtain rfl : s=0 := by omega
    obtain rfl : t=0 := by omega
    simp [poolDiagonal]
  | succ n ih =>
    cases s with
    | zero =>
      obtain rfl : t=n+1 := by omega
      simp [poolDiagonal,poolDiagonal_zero]
    | succ s => simpa only [poolDiagonal,Nat.succ_ne_zero,false_and,ite_false,Nat.zero_add,Nat.add_right_cancel_iff] using ih (s:=s) (t:=t) (by omega)

theorem mixed_diagonal_add (k : Nat) (f g : Nat→Nat→Nat) :
    poolDiagonal k (fun i j => f i j+g i j)=poolDiagonal k f+poolDiagonal k g := poolDiagonal_add k f g

end MMSConjecture
