import TuranK4Minus.FlagBound

namespace TuranK4Minus.Variations
open FlagBound (s s_add s_mul s_mul_right s_comm s_neg)

abbrev Weights (n : Nat) := Fin n → Int

def tri (H : Hypergraph3 n) (x y z : Weights n) : Int :=
  s (List.finRange n) fun a => s (List.finRange n) fun b => s (List.finRange n) fun c =>
    x a * y b * z c * (if H.edge a b c then 1 else 0)

private theorem swap12 (H : Hypergraph3 n) (x y z : Weights n) :
    tri H x y z = tri H y x z := by
  unfold tri
  rw [s_comm]
  congr 1; funext b; congr 1; funext a; congr 1; funext c
  rw [H.symm12]; ac_rfl

private theorem swap23 (H : Hypergraph3 n) (x y z : Weights n) :
    tri H x y z = tri H x z y := by
  unfold tri
  congr 1; funext a
  rw [s_comm]
  congr 1; funext c; congr 1; funext b
  rw [H.symm23]; ac_rfl

private theorem add1 (H : Hypergraph3 n) (x y u v : Weights n) :
    tri H (fun i => x i + y i) u v = tri H x u v + tri H y u v := by
  simp only [tri, Int.add_mul, s_add]

private theorem add2 (H : Hypergraph3 n) (x y u v : Weights n) :
    tri H u (fun i => x i + y i) v = tri H u x v + tri H u y v := by
  rw [swap12, add1, swap12 H x, swap12 H y]

private theorem add3 (H : Hypergraph3 n) (x y u v : Weights n) :
    tri H u v (fun i => x i + y i) = tri H u v x + tri H u v y := by
  rw [swap23, add2, swap23 H u x, swap23 H u y]

private theorem neg1 (H : Hypergraph3 n) (x u v : Weights n) :
    tri H (fun i => -x i) u v = -tri H x u v := by simp only [tri, Int.neg_mul, s_neg]

private theorem neg2 (H : Hypergraph3 n) (x u v : Weights n) :
    tri H u (fun i => -x i) v = -tri H u x v := by rw [swap12, neg1, swap12]

private theorem neg3 (H : Hypergraph3 n) (x u v : Weights n) :
    tri H u v (fun i => -x i) = -tri H u v x := by rw [swap23, neg2, swap23]

def cubic (H : Hypergraph3 n) (w : Weights n) := tri H w w w

/-- A finite polynomial identity. In particular the step size may be an integer. -/
theorem expansion (H : Hypergraph3 n) (w d : Weights n) :
    cubic H (fun i => w i + d i) =
      cubic H w + 3 * tri H d w w + 3 * tri H d d w + cubic H d := by
  simp only [cubic, add1, add2, add3]
  have h₁ := swap12 H w d w
  have h₂ := swap23 H w w d
  have h₃ := swap12 H w d d
  have h₄ := swap23 H d w d
  omega

theorem second_difference (H : Hypergraph3 n) (w d : Weights n) :
    cubic H (fun i => w i + d i) + cubic H (fun i => w i - d i) - 2*cubic H w =
      6*tri H d d w := by
  simp only [Int.sub_eq_add_neg]
  rw [expansion, expansion]
  simp only [cubic, neg1, neg2, neg3, Int.neg_neg]
  omega

theorem curvature_at_maximum (H : Hypergraph3 n) (w d : Weights n)
    (plus : cubic H (fun i => w i + d i) ≤ cubic H w)
    (minus : cubic H (fun i => w i - d i) ≤ cubic H w) : tri H d d w ≤ 0 := by
  have h := second_difference H w d
  omega


def point (u : Fin n) : Weights n := fun v => if v = u then 1 else 0

theorem select {α : Type} [DecidableEq α] (l : List α) (u : α) (f : α → Int)
    (hn : l.Nodup) :
    s l (fun v => if v = u then f v else 0) = (if u ∈ l then f u else 0) := by
  induction l with
  | nil => simp [s]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    change (if a=u then f a else 0) + s l _ = _
    rw [ih hl]
    by_cases eq : a = u <;> simp_all [eq_comm]

theorem tri_point (H : Hypergraph3 n) (u : Fin n) (y z : Weights n) :
    tri H (point u) y z =
      s (List.finRange n) (fun b => s (List.finRange n) (fun c =>
        y b * z c * (if H.edge u b c then 1 else 0))) := by
  let l := List.finRange n
  let F (a : Fin n) := s l fun b => s l fun c =>
    y b * z c * (if H.edge a b c then 1 else 0)
  have term (a : Fin n) : s l (fun b => s l (fun c =>
      point u a*y b*z c*(if H.edge a b c then 1 else 0))) = if a=u then F a else 0 := by
    by_cases eq : a=u <;> simp [point,eq,F,FlagBound.s_const]
  change s l _ = F u
  rw [congrArg (s l) (funext term)]
  rw [select l u F (List.nodup_finRange _)]
  simp [l,List.mem_finRange]

theorem pair_value (H : Hypergraph3 n) (u v : Fin n) (w : Weights n) :
    tri H (point u) (point v) w =
      s (List.finRange n) (fun c => w c * (if H.edge u v c then 1 else 0)) := by
  rw [tri_point]
  let l := List.finRange n
  let F (b : Fin n) := s l fun c => w c * (if H.edge u b c then 1 else 0)
  have term (b : Fin n) : s l (fun c => point v b*w c*(if H.edge u b c then 1 else 0)) =
      if b=v then F b else 0 := by by_cases eq : b=v <;> simp [point,eq,F,FlagBound.s_const]
  change s l _ = F v
  rw [congrArg (s l) (funext term)]
  rw [select l v F (List.nodup_finRange _)]
  simp [l,List.mem_finRange]

private theorem diagonal (H : Hypergraph3 n) (u : Fin n) (w : Weights n) :
    tri H (point u) (point u) w = 0 := by
  rw [pair_value]
  simp [H.irrefl u u _ (Or.inl rfl),FlagBound.s_const]

theorem unit_transfer (H : Hypergraph3 n) (w : Weights n) (u v : Fin n) :
    cubic H (fun i => w i + (point v i - point u i)) - cubic H w =
      3*(tri H (point v) w w - tri H (point u) w w) -
        6*tri H (point u) (point v) w := by
  simp only [Int.sub_eq_add_neg]
  rw [expansion]
  simp only [cubic,add1,add2,add3,neg1,neg2,neg3,diagonal]
  have emp (a b : Fin n) : tri H (point a) (point b) (point b) = 0 := by
    rw [swap12,swap23,diagonal]
  have emp' (a b : Fin n) : tri H (point a) (point b) (point a) = 0 := by
    rw [swap23,diagonal]
  simp only [emp,emp',swap12 H (point v) (point u) w]
  omega

theorem stationarity_at_maximum (H : Hypergraph3 n) (w : Weights n) (u v : Fin n)
    (optimal : cubic H (fun i => w i + (point v i - point u i)) ≤ cubic H w) :
    tri H (point v) w w - tri H (point u) w w ≤ 2*tri H (point u) (point v) w := by
  have h := unit_transfer H w u v
  omega

end TuranK4Minus.Variations
