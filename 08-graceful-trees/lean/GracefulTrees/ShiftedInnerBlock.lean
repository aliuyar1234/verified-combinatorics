import GracefulTrees.InnerBlock
import GracefulTrees.ShortMiddle

namespace GracefulTrees
open PathArithmetic

/-- Distance from a label to the nearer boundary of its own band. -/
def bandDistance (t x : Nat) := if x ≤ t then t-x else x-t-1

/-- A path on c+s+1 vertices with zero at c and prescribed band distance at the far end. -/
def EndpointBlock (c s r : Nat) := ∃ f t, Good (c+s+1) f ∧ Alpha (c+s+1) f t ∧
  t<c+s+1 ∧ f c=0 ∧ bandDistance t (f (c+s))=r

private theorem appendBlock {p n f t r} (F : Good p f) (C : Alpha p f t) (bound : t<p)
    (he : bandDistance t (f (p-1))=r) (hn : 2≤n) (low : r≤(n-1)/2)
    (ok : r=0 ∨ n≠4*r+1) :
    ∃ h u, Good (p+n) h ∧ Alpha (p+n) h u ∧ u<p+n ∧
    (∀ i, i<p → h i=lift t n (f i)) ∧
    bandDistance u (h (p+n-1))=r ∧
    (∀ i, p≤i → i<p+n → bandDistance u (h i)≤(n-1)/2) := by
  obtain ⟨g,G,B,start,last⟩ := alphaStartEnds n r (by omega) low ok
  have tail : p+n-1-p=n-1 := by omega
  by_cases side : f (p-1)≤t
  · let h := graft p n t f (comp n g)
    let u := t+1+(n-2-(n-1)/2)
    have endVal : t-f (p-1)=r := by simpa [bandDistance,side] using he
    refine ⟨h,u,graftGood F (compGood G) C bound (by omega) ?_,
      graftAlpha C (compAlpha G B) (by omega) (Or.inl ⟨side,?_⟩),by dsimp [u]; omega,
      fun i hi => by simp [h,graft,hi],?_,?_⟩
    · simp [Link,lift,side,comp,start,absDiff]; (repeat' split) <;> omega
    · simp [comp,start]; omega
    · simp only [h,graft,ite_eq_right (show ¬p+n-1<p by omega),tail,comp,last,u]
      unfold bandDistance lastLabel; (repeat' split) <;> omega
    · intro i hi lim
      have := G.bound (i-p) (by omega)
      simp only [h,graft,ite_eq_right (by omega : ¬i<p),u,comp,bandDistance]
      split <;> omega
  · let h := graft p n t f g
    let u := t+1+(n-1)/2
    have endVal : f (p-1)-t-1=r := by simpa [bandDistance,side] using he
    refine ⟨h,u,graftGood F G C bound (by omega) ?_,
      graftAlpha C B (by omega) (Or.inr ⟨by omega,by rw [start]; omega⟩),by dsimp [u]; omega,
      fun i hi => by simp [h,graft,hi],?_,?_⟩
    · simp [Link,lift,side,start,absDiff]; (repeat' split) <;> omega
    · simp only [h,graft,ite_eq_right (show ¬p+n-1<p by omega),tail,last,u]
      unfold bandDistance lastLabel; (repeat' split) <;> omega
    · intro i hi lim
      have := G.bound (i-p) (by omega)
      simp only [h,graft,ite_eq_right (by omega : ¬i<p),u,bandDistance]
      split <;> omega

theorem endpointBlock_zero (c : Nat) : EndpointBlock c 0 (c/2) := by
  let f := rev (c+1) (zig (c+1))
  refine ⟨f,c/2,revGood (zigGood _),by simpa using revAlpha (zigAlpha (c+1)),by omega,?_,?_⟩
  · simp [f,rev,zig]
  · simp [f,rev,zig,bandDistance]

theorem endpointBlock_one (c : Nat) : EndpointBlock c 1 ((c+1)/2) := by
  let f := comp (c+2) (rev (c+2) (zig (c+2)))
  have C := compAlpha (revGood (zigGood (c+2))) (revAlpha (zigAlpha (c+2)))
  refine ⟨f,c-(c+1)/2,compGood (revGood (zigGood _)),by simpa [f] using C,by omega,?_,?_⟩
  · simp [f,comp,rev,zig]
  · simp [f,comp,rev,zig,bandDistance]; (repeat' split) <;> omega

theorem EndpointBlock.extend {c s r : Nat} (B : EndpointBlock c s r) (n : Nat)
    (hn : 2≤n) (low : r≤(n-1)/2) (ok : r=0 ∨ n≠4*r+1) : EndpointBlock c (s+n) r := by
  obtain ⟨f,t,F,C,ht,z,e⟩ := B
  obtain ⟨h,u,H,D,hu,outer,last,_⟩ := appendBlock F C ht (by simpa using e) hn low ok
  have eq : c+(s+n)+1=c+s+1+n := by omega
  refine ⟨h,u,eq.symm ▸ H,eq.symm ▸ D,by omega,?_,?_⟩
  · simp [outer c (by omega),z,lift]
  · simpa only [show c+s+1+n-1=c+(s+n) by omega] using last

theorem endpointBlock_short {c s : Nat} (hc : 2≤c) (low : s/2≤(c-1)/2)
    (ok : s/2=0 ∨ c≠4*(s/2)+1) :
    EndpointBlock c s (if s%2=0 then c/2 else (c+1)/2) := by
  obtain ⟨g,G,B,start⟩ := alphaStart c (s/2) (by omega) low ok
  let f := rev (s+1) (zig (s+1))
  let h := graft (s+1) c (s/2) f (comp c g)
  have C : Alpha (s+1) f (s/2) := by simpa [f] using revAlpha (zigAlpha (s+1))
  have z : f s=0 := by simp [f,rev,zig]
  have eq : c+s+1=s+1+c := by omega
  have H : Good (c+s+1) h := by
    rw [eq]; apply graftGood (revGood (zigGood _)) (compGood G) C (by omega) (by omega)
    change absDiff (lift (s/2) c (f s)) (s/2+1+comp c g 0)=c
    simp [z,lift,comp,start,absDiff]; (repeat' split) <;> omega
  have D : Alpha (c+s+1) h (s/2+c/2) := by
    rw [eq,show s/2+c/2=s/2+1+(c-2-(c-1)/2) by omega]
    apply graftAlpha C (compAlpha G B) (by omega)
    left; simp [z,comp,start]; omega
  refine ⟨rev (c+s+1) h,_,revGood H,revAlpha D,by omega,?_,?_⟩
  · simp [rev,h,graft,z,lift]
  · simp [rev,h,graft,f,zig,lift,bandDistance]; (repeat' split) <;> omega

/-- The endpoint conditions used in the integer case calculation. -/
def startFits (n r : Nat) := 2*r+1 ≤ n ∧ (r=0 ∨ n≠4*r+1)

def endpointFits (c s r : Nat) :=
  (s=0 ∧ r=c/2) ∨ (s=1 ∧ r=(c+1)/2) ∨
  (startFits c (s/2) ∧ r=(if s%2=0 then c/2 else (c+1)/2)) ∨
  (r=c/2 ∧ startFits s r) ∨ (r=(c+1)/2 ∧ startFits (s-1) r)

theorem endpointBlock_of_fits {c s r : Nat} (hc : 2≤c) (fits : endpointFits c s r) :
    EndpointBlock c s r := by
  rcases fits with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨⟨bound,ok⟩,rfl⟩ |
    ⟨rfl,⟨bound,ok⟩⟩ | ⟨rfl,⟨bound,ok⟩⟩
  · exact endpointBlock_zero _
  · exact endpointBlock_one _
  · exact endpointBlock_short hc (by omega) ok
  · simpa using (endpointBlock_zero c).extend s (by omega) (by omega) ok
  · simpa only [show 1+(s-1)=s by omega] using
      (endpointBlock_one c).extend (s-1) (by omega) (by omega) ok

/-- When the hub lies in the outer zigzag its actual label gives a sharper
attachment condition than a bound on all vertices of the path. -/
theorem exterior_prefix_spider {a m c p : Nat} (hc : 2≤c)
    (low : (a+m)/2≤(c-1)/2) (ok : (a+m)/2=0 ∨ c≠4*((a+m)/2)+1)
    (room : bandDistance ((a+m)/2+c/2)
      (lift ((a+m)/2) c (zig (a+m+1) m)) ≤ p) :
    Nonempty (RootedLabeling ((junctionPath (a+m) c).bridge (junctionPath p 0)
      ⟨a,by change a<a+m+c+1; omega⟩ 0)) := by
  let d := a+m
  obtain ⟨g,G,B,start⟩ := alphaStart c (d/2) (by omega) low ok
  let f := rev (d+1) (zig (d+1))
  let h := graft (d+1) c (d/2) f (comp c g)
  have C : Alpha (d+1) f (d/2) := by simpa [f] using revAlpha (zigAlpha (d+1))
  have z : f d=0 := by simp [f,rev,zig]
  have eq : d+c+1=d+1+c := by omega
  have H : Good (d+c+1) h := by
    rw [eq]; apply graftGood (revGood (zigGood _)) (compGood G) C (by omega) (by omega)
    change absDiff (lift (d/2) c (f d)) (d/2+1+comp c g 0)=c
    simp [z,lift,comp,start,absDiff]; omega
  have D : Alpha (d+c+1) h (d/2+c/2) := by
    rw [eq,show d/2+c/2=d/2+1+(c-2-(c-1)/2) by omega]
    apply graftAlpha C (compAlpha G B) (by omega)
    left; simp [z,comp,start]; omega
  let F := rootedPathOfSequence (d:=d) (e:=c) H (by simp [h,graft,z,lift])
  let t : Fin (d+c+1) := ⟨d/2+c/2,by omega⟩
  have cut : CrossesCut F t.val := fun i => D i.val (by have hi : i.val<d+c := i.isLt; omega)
  have atHub : h a=lift (d/2) c (zig (d+1) m) := by
    simp [h,graft,f,rev,d,show a<a+m+1 by omega]
  apply alpha_attach_long_arm F t cut _ p <;>
    dsimp only [F,t,rootedPathOfSequence] <;> rw [atHub] <;>
    unfold bandDistance at room <;> dsimp only [d] <;> split at room <;> omega

theorem shifted_inner_block_spider {a m c s r p : Nat} (B : EndpointBlock c s r)
    (hs : s<m) (hn : 2≤a+m-s) (low : r≤(a+m-s-1)/2) (ok : r=0 ∨ a+m-s≠4*r+1)
    (room : (a+m-s-1)/2≤p) :
    Nonempty (RootedLabeling ((junctionPath c (a+m)).bridge (junctionPath p 0)
      ⟨c+m,by change c+m<c+(a+m)+1; omega⟩ 0)) := by
  obtain ⟨f,t,F,C,ht,z,e⟩ := B
  obtain ⟨h,u,H,D,hu,outer,_,inner⟩ := appendBlock F C ht (by simpa using e) hn low ok
  have eq : c+(a+m)+1=c+s+1+(a+m-s) := by omega
  let L := rootedPathOfSequence (d:=c) (e:=a+m) (f:=h) (eq.symm ▸ H)
    (by simp [outer c (by omega),z,lift])
  let k : Fin (c+(a+m)+1) := ⟨u,by omega⟩
  have cross : CrossesCut L k.val := fun i => D i.val (by have hi : i.val<c+(a+m) := i.isLt; omega)
  have limit := inner (c+m) (by omega) (by omega)
  apply alpha_attach_long_arm L k cross _ p <;> change _ ≤ _ <;>
    dsimp only [L,k,rootedPathOfSequence] <;> unfold bandDistance at limit <;> split at limit <;> omega

theorem endpoint_block_join {P : RootedPattern} (v : Fin (P.size+1)) {c d r : Nat}
    (B : EndpointBlock c d r) (V : PrescribedVertex P v r) :
    Nonempty (RootedLabeling ((junctionPath c d).bridge P (Fin.last (c+d)) v)) := by
  obtain ⟨f,t,H,C,ht,z,e⟩ := B
  let F := rootedPathOfSequence H z
  let k : Fin (c+d+1) := ⟨t,ht⟩
  have cross : CrossesCut F k.val := fun i => C i.val (by have hi : i.val<c+d := i.isLt; omega)
  have VC := V.complement
  obtain ⟨_,Q,q⟩ := V
  have lim : r≤P.size := by have lim : (Q.label v).val<P.size+1 := (Q.label v).isLt; omega
  by_cases low : f (c+d)≤t
  · obtain ⟨_,G,g⟩ := VC
    refine ⟨F.bridge G k cross _ v ?_⟩
    change absDiff (if f (c+d)≤t then f (c+d) else f (c+d)+P.size+1) (t+1+(G.label v).val)=P.size+1
    simp [g,low,absDiff]; simp [bandDistance,low] at e; (repeat' split) <;> omega
  · refine ⟨F.bridge Q k cross _ v ?_⟩
    change absDiff (if f (c+d)≤t then f (c+d) else f (c+d)+P.size+1) (t+1+(Q.label v).val)=P.size+1
    simp [q,low,absDiff]; simp [bandDistance,low] at e; (repeat' split) <;> omega

end GracefulTrees
