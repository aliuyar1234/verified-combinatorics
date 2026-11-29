import MMSConjecture.PoolCone

namespace MMSConjecture.PoolProfile

def slots : Nat → List Nat
  | 0 => []
  | n+1 => 1 :: (slots n).map (·+1)

theorem slot_bounds {n j : Nat} (h : j∈slots n) : 0<j ∧ j≤n := by
  induction n generalizing j with
  | zero => simp [slots] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm; have := ih hr; omega

def isum (l : List α) (f : α→Int) : Int := (l.map f).sum

theorem isum_congr (l : List α) {f g : α→Int} (h : ∀ a∈l,f a=g a) : isum l f=isum l g := by
  unfold isum; rw [List.map_congr_left h]

theorem isum_add (l : List α) (f g : α→Int) :
    isum l (fun a => f a+g a) = isum l f+isum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [isum,List.map_cons,List.sum_cons] at *; omega

theorem isum_scale (l : List α) (s : Int) (f : α→Int) :
    isum l (fun a => s*f a)=s*isum l f := by
  induction l with
  | nil => simp [isum]
  | cons a l ih => simp only [isum,List.map_cons,List.sum_cons,Int.mul_add] at *; rw [ih]

theorem isum_sub (l : List α) (f g : α→Int) :
    isum l (fun a => f a-g a) = isum l f-isum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [isum,List.map_cons,List.sum_cons] at *; omega

def atIndex (l : List Int) (i : Nat) := l[i]?.getD 0

def delta (l : List Int) (j : Nat) := atIndex l (j-1) - atIndex l j

theorem delta_cons (a : Int) (l : List Int) {j : Nat} (hj : 0<j) :
    delta (a::l) (j+1)=delta l j := by
  obtain ⟨j,rfl⟩ : ∃ q,j=q+1 := ⟨j-1,by omega⟩
  simp [delta,atIndex]

theorem delta_nonneg (l : List Int) (nn : ∀ a∈l,0≤a) (order : l.Pairwise (·≥·)) (j : Nat) (hj : j∈slots l.length) :
    0≤delta l j := by
  induction l generalizing j with
  | nil => simp [slots] at hj
  | cons a l ih =>
    rcases List.mem_cons.mp hj with rfl|mem
    · cases l with
      | nil => simpa [delta,atIndex] using nn a (by simp)
      | cons b l =>
        have hab := (List.pairwise_cons.mp order).1 b (by simp)
        simp only [delta,atIndex] ; simpa using Int.sub_nonneg_of_le hab
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      rw [delta_cons a l (slot_bounds hr).1]
      exact ih (fun z hz => nn z (by simp [hz])) (List.pairwise_cons.mp order).2 r hr

theorem recover (l : List Int) (i : Nat) :
    isum (slots l.length) (fun j => if i<j then delta l j else 0) = atIndex l i := by
  induction l generalizing i with
  | nil => simp [isum,slots,atIndex]
  | cons a l ih =>
    simp only [List.length_cons,slots,isum,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
    change (if i<1 then delta (a::l) 1 else 0) +
      isum (slots l.length) (fun j => if i<j+1 then delta (a::l) (j+1) else 0)=_
    cases i with
    | zero =>
      have h : isum (slots l.length) (fun j => if 0<j+1 then delta (a::l) (j+1) else 0) =
          isum (slots l.length) (fun j => if 0<j then delta l j else 0) :=
        isum_congr _ (fun j hj => by simp [delta_cons a l (slot_bounds hj).1,(slot_bounds hj).1])
      rw [h,ih]; simp [delta,atIndex]
    | succ i =>
      have h : isum (slots l.length) (fun j => if i+1<j+1 then delta (a::l) (j+1) else 0) =
          isum (slots l.length) (fun j => if i<j then delta l j else 0) :=
        isum_congr _ (fun j hj => by simp [delta_cons a l (slot_bounds hj).1])
      rw [h,ih]; simp [atIndex]

def below (s : List Nat) (j : Nat) := s.countP fun i => decide (i<j)

def selected (l : List Int) (s : List Nat) : Int := isum s (atIndex l)

theorem selected_eq (l : List Int) (s : List Nat) :
    isum (slots l.length) (fun j => (below s j:Int)*delta l j) = selected l s := by
  induction s with
  | nil => simp [isum,selected,below,List.map_const']
  | cons a s ih =>
    calc
      _ = isum (slots l.length) (fun j => (if a<j then delta l j else 0) + (below s j:Int)*delta l j) := by
        apply isum_congr; intro j _
        by_cases h : a<j <;> simp [below,h,Int.add_mul] <;> omega
      _ = _ := by rw [isum_add,recover,ih]; rfl

theorem range_below (n j : Nat) (h : j≤n) : below (List.range n) j=j := by
  induction n generalizing j with
  | zero =>
    have eq : j=0 := by omega
    subst j; rfl
  | succ n ih =>
    unfold below at *
    rw [List.range_succ,List.countP_append]
    by_cases eq : j=n+1
    · subst j
      have hall : (List.range n).countP (fun i => decide (i<n+1))=n := by
        rw [List.countP_eq_length_filter, List.filter_eq_self.mpr] <;> simp
        intro i hi; omega
      simp [hall]
    · have := ih j (by omega); simp [this,show ¬n<j by omega]

theorem range_selected (l : List Int) : selected l (List.range l.length) = l.sum := by
  unfold selected isum
  have e : (List.range l.length).map (atIndex l)=l := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp [atIndex,hj]
  rw [e]

theorem total_eq (l : List Int) : isum (slots l.length) (fun j => (j:Int)*delta l j)=l.sum := by
  rw [←range_selected l,←selected_eq]; apply isum_congr
  intro j hj; rw [range_below _ j (slot_bounds hj).2]

end MMSConjecture.PoolProfile
