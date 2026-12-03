import InducibilityP4.Flags

namespace InducibilityP4.SmallUpper

open Flags

-- The arm consists of two ordered roots u,v and one additional vertex x.
private def sign (b : Bool) : Int := if b then -1 else 1

private def arm (D : Diagram) : Int :=
  match D with
  | [[_, _, ux], _, _] => 3 * sign ux
  | _ => 0

private def restrictedArm (D : Diagram) : Int :=
  match D with
  | [[_, uv, ux], [_, _, vx], _] => if uv != vx then 6 * sign ux else 0
  | _ => 0

private def block : GramBlock := ⟨2, 1, [arm, restrictedArm]⟩

/-- At step k, insert the new final position in any of the k+1 slots. -/
private def orders : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (orders k).flatMap fun w =>
      (List.range (k+1)).map fun j => w ++ (List.range k).reverse.take j

private def pair (ab ac ad bc bd cd : Bool) : Nat → Nat → Bool
  | 0, 1 => ab
  | 0, 2 => ac
  | 0, 3 => ad
  | 1, 2 => bc
  | 1, 3 => bd
  | 2, 3 => cd
  | _, _ => false

def host (ab ac ad bc bd cd : Bool) : FinGraph 4 where
  adj x y := pair ab ac ad bc bd cd (min x.val y.val) (max x.val y.val)
  irrefl := by
    intro x
    have h : ∀ x : Fin 4, pair ab ac ad bc bd cd x.val x.val = false := by
      simp only [Fin.forall_fin_succ]
      decide +revert
    simpa using h x
  symm x y := by rw [Nat.min_comm, Nat.max_comm]

theorem as_host (G : FinGraph 4) : G = host (G.adj 0 1) (G.adj 0 2)
    (G.adj 0 3) (G.adj 1 2) (G.adj 1 3) (G.adj 2 3) := by
  have h : ∀ x y : Fin 4, G.adj x y = (host (G.adj 0 1) (G.adj 0 2) (G.adj 0 3)
      (G.adj 1 2) (G.adj 1 3) (G.adj 2 3)).adj x y := by
    simp only [Fin.forall_fin_succ]
    repeat' first | constructor | exact G.irrefl _ | exact G.symm _ _ | rfl | exact fun i => Fin.elim0 i
  cases G
  congr
  exact funext (fun x => funext (h x))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check : ∀ ab ac ad bc bd cd : Bool,
    symmetrize (orders 4) (score (host ab ac ad bc bd cd) 24 [block]) (List.finRange 4)
      ≤ ((orders 4).length : Int) * 9 := by decide +kernel

/-- A four-vertex flag certificate gives the all-orders upper bound 3/8. -/
theorem three_eighths : Target_InducibilityP4_AllOrders 3 8 := by
  have h := upper_of_host_checks 0 9 24 (by decide) [block] (orders 4) (by decide)
    (by simp [block, GramBlock.order]) (by
      intro G
      exact as_host G ▸ check _ _ _ _ _ _)
  refine ⟨by decide, fun n G => ?_⟩
  have hc := h.2 n G
  omega

namespace Five

private def triple (a b c : Bool) : Nat := a.toNat + 2*b.toNat + 4*c.toNat

private def oneRoot (v : Array Int) : Diagram → Int
  | [[_, a, b], [_, _, c], _] => v[triple a b c]!
  | _ => 0

private def threeRoots (root : Nat) (v : Array Int) : Diagram → Int
  | [[_, a, b, x], [_, _, c, y], [_, _, _, z], _] =>
    if triple a b c == root then v[triple x y z]! else 0
  | _ => 0

-- Integer factors, grouped by the root type and using lexicographic edge order.
private def factors1 : List (Diagram → Int) := [
  oneRoot #[63611, 20865, 20865, -21870, 21870, -20865, -20865, -63611],
  oneRoot #[-207589, -19681, -19681, 246952, 246952, -19681, -19681, -207589],
  oneRoot #[-4797, -204398, -204398, -403974, 403974, 204398, 204398, 4797],
  oneRoot #[0, 61, -61, 0, 0, -569478, 569478, 0],
  oneRoot #[0, 569478, -569478, 0, 0, 61, -61, 0],
  oneRoot #[-367188, 312981, 312981, -258773, -258773, 312981, 312981, -367188]]

private def factors3 : List (Diagram → Int) := [
  threeRoots 0 #[-191121, -49394, -49394, 21259, -49394, 21259, 21259, 212969],
  threeRoots 0 #[0, 145157, -567968, -422812, 422811, 567969, -145157, 0],
  threeRoots 0 #[0, 572026, -160303, 411724, -411723, 160304, -572028, 0],
  threeRoots 0 #[-8136, 323384, 323384, -965529, 323384, -965529, -965529, 506844],
  threeRoots 1 #[144062, 34209, 34209, -90278, -20894, -27020, -27020, 13965],
  threeRoots 1 #[195835, -117534, -117534, 353197, -509325, -30230, -30230, -40113],
  threeRoots 1 #[0, -598826, 598826, 0, 0, -74985, 74985, 0],
  threeRoots 1 #[0, -252625, 252625, 0, 0, 2017455, -2017455, 0],
  threeRoots 1 #[-213431, 1431209, 1431209, 1097222, 270762, -1096157, -1096157, -1553736],
  threeRoots 1 #[-1274154, 1334115, 1334115, 82034, -1239628, -531883, -531883, 3225232],
  threeRoots 3 #[-13965, 90278, 27020, -34209, 27020, -34209, 20894, -144062],
  threeRoots 3 #[40113, -353197, 30230, 117534, 30230, 117534, 509325, -195835],
  threeRoots 3 #[0, 0, -74985, -598826, 74985, 598826, 0, 0],
  threeRoots 3 #[0, 0, 2017455, -252625, -2017455, 252625, 0, 0],
  threeRoots 3 #[1553736, -1097222, 1096157, -1431209, 1096157, -1431209, -270762, 213431],
  threeRoots 3 #[-3225232, -82034, 531883, -1334115, 531883, -1334115, 1239628, 1274154],
  threeRoots 7 #[212969, 21259, 21259, -49394, 21259, -49394, -49394, -191121],
  threeRoots 7 #[0, 427689, -566019, -138329, 138330, 566017, -427688, 0],
  threeRoots 7 #[0, 406656, 167062, 573715, -573717, -167061, -406654, 0],
  threeRoots 7 #[-506844, 965529, 965529, -323384, 965529, -323384, -323384, 8136]]

private def blocks : List GramBlock := [⟨1, 2, factors1⟩, ⟨3, 1, factors3⟩]

private def slot : Nat → Nat → Nat
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 0, 4 => 3
  | 1, 2 => 4
  | 1, 3 => 5
  | 1, 4 => 6
  | 2, 3 => 7
  | 2, 4 => 8
  | 3, 4 => 9
  | _, _ => 10

private def model (m : Fin 1024) : FinGraph 5 where
  adj x y := if x = y then false else m.val.testBit (slot (min x.val y.val) (max x.val y.val))
  irrefl x := by simp
  symm x y := by
    by_cases h : x = y
    · subst y; rfl
    · simp [h, Ne.symm h, Nat.min_comm, Nat.max_comm]

private def pack (a b c d e f g h i j : Bool) : Fin 1024 :=
  Fin.ofNat 1024 (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat +
    32*f.toNat + 64*g.toNat + 128*h.toNat + 256*i.toNat + 512*j.toNat)

private def code (G : FinGraph 5) : Fin 1024 :=
  pack (G.adj 0 1) (G.adj 0 2) (G.adj 0 3) (G.adj 0 4) (G.adj 1 2)
    (G.adj 1 3) (G.adj 1 4) (G.adj 2 3) (G.adj 2 4) (G.adj 3 4)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem read_bits : ∀ a b c d e f g h i j : Bool,
  let G := model (pack a b c d e f g h i j)
  G.adj 0 1 = a ∧ G.adj 0 2 = b ∧ G.adj 0 3 = c ∧ G.adj 0 4 = d ∧ G.adj 1 2 = e ∧
  G.adj 1 3 = f ∧ G.adj 1 4 = g ∧ G.adj 2 3 = h ∧ G.adj 2 4 = i ∧ G.adj 3 4 = j := by decide +kernel

private theorem decode (G : FinGraph 5) : model (code G) = G := by
  obtain ⟨h01,h02,h03,h04,h12,h13,h14,h23,h24,h34⟩ := read_bits
    (G.adj 0 1) (G.adj 0 2) (G.adj 0 3) (G.adj 0 4) (G.adj 1 2)
    (G.adj 1 3) (G.adj 1 4) (G.adj 2 3) (G.adj 2 4) (G.adj 3 4)
  let M := model (code G)
  have eq : ∀ x y, M.adj x y = G.adj x y := by
    simp only [Fin.forall_fin_succ]
    repeat' first
      | constructor
      | assumption
      | exact (M.irrefl _).trans (G.irrefl _).symm
      | (apply (M.symm _ _).trans; apply Eq.trans _ (G.symm _ _); assumption)
      | exact fun i => Fin.elim0 i
  have ext {A B : FinGraph 5} (h : A.adj = B.adj) : A = B := by
    cases A; cases B; cases h; rfl
  exact ext (funext (fun x => funext (eq x)))

private abbrev q : Nat := 1000000000000
private abbrev p : Nat := 218583052253
private abbrev V := List.finRange 5

private def value (G : FinGraph 5) : Int :=
  symmetrize (orders 5) (score G q blocks) V

private abbrev SourceBound (m : Fin 1024) := value (model m) ≤ ((orders 5).length : Int)*p

-- For the host enumeration each dot product is looked up in its Gram matrix.
-- The following two finite checks recover the matrix entries from the factor rows.
private def gramRow : Nat → Nat → Array Int
  | 0, 0 => #[36593431137, 6809178450, 6809178450, 3792502605, 6809178450, 3792502605, 3792502605, -44826531033]
  | 0, 1 => #[6809178450, 455301278017, -67125036162, -139143985842, -67125305779, -139143965145, -661572140559, 153385849310]
  | 0, 2 => #[6809178450, -67125036162, 455301679525, -139143603538, -67125707287, -661572126286, -139144361722, 153385849310]
  | 0, 3 => #[3792502605, -139143985842, -139143603538, 1280984834442, -661572502166, 758555090190, 758554660134, -484845072505]
  | 0, 4 => #[6809178450, -67125305779, -67125707287, -661572502166, 455301949142, -139144000115, -139143589265, 153385849310]
  | 0, 5 => #[3792502605, -139143965145, -661572126286, 758555090190, -139144000115, 1280984352299, 758555142277, -484845072505]
  | 0, 6 => #[3792502605, -661572140559, -139144361722, 758554660134, -139143589265, 758555142277, 1280984782355, -484845072505]
  | 0, 7 => #[-44826531033, 153385849310, 153385849310, -484845072505, 153385849310, -484845072505, -484845072505, 302246635297]
  | 1, 0 => #[1728126414546, -2023421385721, -2023421385721, -282542432659, 1418934277487, 901842089359, 901842089359, -3783670529037]
  | 1, 1 => #[-2023421385721, 4265618500644, 3420794562842, 1635195815008, -1207141056258, -2740550728483, -1811037524953, 2084301812883]
  | 1, 2 => #[-2023421385721, 3420794562842, 4265618500644, 1635195815008, -1207141056258, -1811037524953, -2740550728483, 2084301812883]
  | 1, 3 => #[-282542432659, 1635195815008, 1635195815008, 1343523932533, 17388586319, -1254597899626, -1254597899626, -1455643163035]
  | 1, 4 => #[1418934277487, -1207141056258, -1207141056258, 17388586319, 1869838153889, 378500848520, 378500848520, -4398641791513]
  | 1, 5 => #[901842089359, -2740550728483, -1811037524953, -1254597899626, 378500848520, 5561851054888, -2589643799612, -11472197614]
  | 1, 6 => #[901842089359, -1811037524953, -2740550728483, -1254597899626, 378500848520, -2589643799612, 5561851054888, -11472197614]
  | 1, 7 => #[-3783670529037, 2084301812883, 2084301812883, -1455643163035, -4398641791513, -11472197614, -11472197614, 12818021085514]
  | 3, 0 => #[12818021085514, -1455643163035, -11472197614, 2084301812883, -11472197614, 2084301812883, -4398641791513, -3783670529037]
  | 3, 1 => #[-1455643163035, 1343523932533, -1254597899626, 1635195815008, -1254597899626, 1635195815008, 17388586319, -282542432659]
  | 3, 2 => #[-11472197614, -1254597899626, 5561851054888, -2740550728483, -2589643799612, -1811037524953, 378500848520, 901842089359]
  | 3, 3 => #[2084301812883, 1635195815008, -2740550728483, 4265618500644, -1811037524953, 3420794562842, -1207141056258, -2023421385721]
  | 3, 4 => #[-11472197614, -1254597899626, -2589643799612, -1811037524953, 5561851054888, -2740550728483, 378500848520, 901842089359]
  | 3, 5 => #[2084301812883, 1635195815008, -1811037524953, 3420794562842, -2740550728483, 4265618500644, -1207141056258, -2023421385721]
  | 3, 6 => #[-4398641791513, 17388586319, 378500848520, -1207141056258, 378500848520, -1207141056258, 1869838153889, 1418934277487]
  | 3, 7 => #[-3783670529037, -282542432659, 901842089359, -2023421385721, 901842089359, -2023421385721, 1418934277487, 1728126414546]
  | 7, 0 => #[302246635297, -484845072505, -484845072505, 153385849310, -484845072505, 153385849310, 153385849310, -44826531033]
  | 7, 1 => #[-484845072505, 1280985177979, 758554859503, -139143841823, 758554953940, -139143810485, -661572439238, 3792502605]
  | 7, 2 => #[-484845072505, 758554859503, 1280985415127, -139143879601, 758554477198, -661572618287, -139143593658, 3792502605]
  | 7, 3 => #[153385849310, -139143841823, -139143879601, 455300792158, -661571796407, -67124988516, -67124867566, 6809178450]
  | 7, 4 => #[-484845072505, 758554953940, 758554477198, -661571796407, 1280984579911, -139143829835, -139144465304, 3792502605]
  | 7, 5 => #[153385849310, -139143810485, -661572618287, -67124988516, -139143829835, 455301600702, -67125676110, 6809178450]
  | 7, 6 => #[153385849310, -661572439238, -139143593658, -67124867566, -139144465304, -67125676110, 455301479752, 6809178450]
  | 7, 7 => #[-44826531033, 3792502605, 3792502605, 6809178450, 3792502605, 6809178450, 6809178450, 36593431137]
  | 8, 0 => #[181989590795, -108529567598, -108529567598, 44300512304, 43207130888, -113145049040, -113145049040, 173850849735]
  | 8, 1 => #[-108529567598, 464863534956, -183746857454, -3736134523, -167966454727, 56130557493, 56130557493, -113145049040]
  | 8, 2 => #[-108529567598, -183746857454, 464863534956, -3736134523, -167966454727, 56130557493, 56130557493, -113145049040]
  | 8, 3 => #[44300512304, -3736134523, -3736134523, 291622045409, -35724533743, -167966454727, -167966454727, 43207130888]
  | 8, 4 => #[43207130888, -167966454727, -167966454727, -35724533743, 291622045409, -3736134523, -3736134523, 44300512304]
  | 8, 5 => #[-113145049040, 56130557493, 56130557493, -167966454727, -3736134523, 464863534956, -183746857454, -108529567598]
  | 8, 6 => #[-113145049040, 56130557493, 56130557493, -167966454727, -3736134523, -183746857454, 464863534956, -108529567598]
  | 8, 7 => #[173850849735, -113145049040, -113145049040, 43207130888, 44300512304, -108529567598, -108529567598, 181989590795]
  | _, _ => #[0, 0, 0, 0, 0, 0, 0, 0]

private def gram (r a b : Nat) : Int := (gramRow r a)[b]!

private def diagram1 (a b c : Bool) : Diagram :=
  [[false, a, b], [false, false, c], []]

private def diagram3 (a b c x y z : Bool) : Diagram :=
  [[false, a, b, x], [false, false, c, y], [false, false, false, z], []]

private theorem gram1 : ∀ a b c d e f : Bool,
    gram 8 (triple a b c) (triple d e f) = total factors1 (fun row =>
       row (diagram1 a b c) * row (diagram1 d e f)) := by decide +kernel

private theorem gram3 : ∀ a b c x y z u v w : Bool,
    gram (triple a b c) (triple x y z) (triple u v w) = total factors3 (fun row =>
       row (diagram3 a b c x y z) * row (diagram3 a b c u v w)) := by decide +kernel

private def fastScore (G : FinGraph 5) : List (Fin 5) → Int
  | [a,b,c,d,e] =>
    let root := triple (G.adj a b) (G.adj a c) (G.adj b c)
    let second := triple (G.adj a d) (G.adj a e) (G.adj d e)
    let left := triple (G.adj a d) (G.adj b d) (G.adj c d)
    let right := triple (G.adj a e) (G.adj b e) (G.adj c e)
    (q : Int)*12*directedPath G [a,b,c,d,e] + (gram 8 root second + (gram root left right + 0))
  | xs => score G q blocks xs

private theorem fast_score_eq (G : FinGraph 5) : fastScore G = score G q blocks := by
  funext xs
  match xs with
  | [a,b,c,d,e] =>
    simp only [fastScore, gram1, gram3]
    rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => rfl

private abbrev FastBound (m : Fin 1024) :=
  symmetrize (orders 5) (fastScore (model m)) V ≤ ((orders 5).length : Int)*p

private theorem of_fast {m : Fin 1024} (h : FastBound m) : SourceBound m := by
  simpa only [FastBound, SourceBound, value, fast_score_eq] using h

private def swap (i : Fin 4) (x : Fin 5) : Fin 5 :=
  if x = i.castSucc then i.succ else if x = i.succ then i.castSucc else x

private def arrangements (xs : List (Fin 5)) := (orders 5).map (fun w => reorder w xs)

private theorem swap_perms : ∀ i : Fin 4,
    (arrangements (V.map (swap i))).Perm (arrangements V) := by decide +kernel

private theorem swap_value (G : FinGraph 5) (i : Fin 4) :
    value (G.pullback (swap i)) = value G := by
  unfold value
  rw [← symmetrize_score_map]
  have permSum {l r : List Int} (h : l.Perm r) : l.sum = r.sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Int.add_left_comm]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h := permSum ((swap_perms i).map (score G q blocks))
  simpa [arrangements, symmetrize, total, List.map_map, Function.comp_def] using h

-- Each table entry stores four times the distance to a representative plus an adjacent
-- swap. The descent and the terminal representatives are independently checked below.
-- Each six-bit entry is packed little-endian in a 64-entry page.
private def page : Nat → Nat
  | 0 => 0x1860003cf00028e10810c18a28e18628a18a18e10428e0050001cb1c700500000910800d2921cf2cf00918a005000
  | 1 => 0x38e2cb3d310428e10811028a28a3cf49628a3921043961c72cb1c73d310428a2cf2d32cf3922cf2d32cb38e2cb3d3
  | 2 => 0x918a00500001139421030c28d29628d29629138e21549414914915315314d15124931024d35124d24d24939124d251
  | 3 => 0x29210f11c10c39020c31018e49a10459e28e39a20c41400b0003d74db10839021731001949a3d73e110439a217310
  | 4 => 0x1451c52cf4d72513143104d415559e2cb4de25125d3104d42cf2cf2d32d724d24d3cf4d73d14d53cf4d73d13d13d33d7
  | 5 => 0x1c73d62d34d72c82d83d34d42d259e3d34de2cb6a23d35d81cf2cf1d74db1cb1c73d74d33d33da3d74d33d33da3db5db
  | 6 => 0x14d1552494e025141431041425545d25926135145d3144181511513d33d724d25124931434d34d4d54d9351355251259
  | 7 => 0x91203d74dc21031821441001d69a3dc6242185202144102d32d93d75db30c31c4d75d83d95614d75e13dd3254db5dc
  | 8 => 0x28a39228a59a39549449859839239639239a39149239159a29138e4db5db39549439959849549259959a49549649549a
  | 9 => 0x28a39649359a38e49639459829229a39259e28e49a28a5963cf4964db5db38e4965df69c49649a4d759649649e4d769e
  | 10 => 0x29138e2995a439549451851829549629549a39138e39549835139535939d45549855951c45159945159d45539545939d
  | 11 => 0x18e49a29c5a039439841451439649a39d69e49259a49869c1994a05d772039c39841c51449d59a65d6a54a159e4a16a0
  | 12 => 0x2555a44e04dc45161c51861859969e59d6a25597a155d7a44d54d95db5df4554d96dd6e055569d5d94d95556a15dd4e1
  | 13 => 0x2d359e4db4dc3d869c5d861849a59e5d769e4a17a25dc7a03d74d34db5db3dd6a06df6dc3d959a4d74d33d959e4db5dc
  | 14 => 0x25545d35962445161c51841845565d45d6a155955d55d5203513595595dd45545945941c34d55d45956135545d359359
  | 15 => 0x195a04dc61c31851841441049d69a6e58a452072041c6203d95e15d77e041d52061c51c5597a16dd6e15617a56e1624
  | _ => 0

private def descent (m : Fin 1024) : Nat :=
  (page (m.val / 64) >>> (6 * (m.val % 64))) &&& 63

private def rank (m : Fin 1024) := descent m / 4
private def move (m : Fin 1024) : Fin 4 := Fin.ofNat 4 (descent m)
private def next (m : Fin 1024) := code ((model m).pullback (swap (move m)))

private theorem decreases : ∀ m : Fin 1024, rank m = 0 ∨ rank (next m) < rank m := by decide +kernel

private def representatives : List (Fin 1024) := [
  0, 1, 3, 7, 15, 19, 20, 21, 23, 28, 29, 31, 54, 55, 58, 59, 62, 63, 126, 127, 183, 184, 185, 187, 191, 207, 220, 221, 223, 254, 255, 495, 511, 1023]

private theorem terminal : ∀ m : Fin 1024, rank m = 0 → m ∈ representatives := by decide +kernel

private theorem bound0 : SourceBound 0 := of_fast (m := 0) (by decide +kernel)
private theorem bound1 : SourceBound 1 := of_fast (m := 1) (by decide +kernel)
private theorem bound3 : SourceBound 3 := of_fast (m := 3) (by decide +kernel)
private theorem bound7 : SourceBound 7 := of_fast (m := 7) (by decide +kernel)
private theorem bound15 : SourceBound 15 := of_fast (m := 15) (by decide +kernel)
private theorem bound19 : SourceBound 19 := of_fast (m := 19) (by decide +kernel)
private theorem bound20 : SourceBound 20 := of_fast (m := 20) (by decide +kernel)
private theorem bound21 : SourceBound 21 := of_fast (m := 21) (by decide +kernel)
private theorem bound23 : SourceBound 23 := of_fast (m := 23) (by decide +kernel)
private theorem bound28 : SourceBound 28 := of_fast (m := 28) (by decide +kernel)
private theorem bound29 : SourceBound 29 := of_fast (m := 29) (by decide +kernel)
private theorem bound31 : SourceBound 31 := of_fast (m := 31) (by decide +kernel)
private theorem bound54 : SourceBound 54 := of_fast (m := 54) (by decide +kernel)
private theorem bound55 : SourceBound 55 := of_fast (m := 55) (by decide +kernel)
private theorem bound58 : SourceBound 58 := of_fast (m := 58) (by decide +kernel)
private theorem bound59 : SourceBound 59 := of_fast (m := 59) (by decide +kernel)
private theorem bound62 : SourceBound 62 := of_fast (m := 62) (by decide +kernel)
private theorem bound63 : SourceBound 63 := of_fast (m := 63) (by decide +kernel)
private theorem bound126 : SourceBound 126 := of_fast (m := 126) (by decide +kernel)
private theorem bound127 : SourceBound 127 := of_fast (m := 127) (by decide +kernel)
private theorem bound183 : SourceBound 183 := of_fast (m := 183) (by decide +kernel)
private theorem bound184 : SourceBound 184 := of_fast (m := 184) (by decide +kernel)
private theorem bound185 : SourceBound 185 := of_fast (m := 185) (by decide +kernel)
private theorem bound187 : SourceBound 187 := of_fast (m := 187) (by decide +kernel)
private theorem bound191 : SourceBound 191 := of_fast (m := 191) (by decide +kernel)
private theorem bound207 : SourceBound 207 := of_fast (m := 207) (by decide +kernel)
private theorem bound220 : SourceBound 220 := of_fast (m := 220) (by decide +kernel)
private theorem bound221 : SourceBound 221 := of_fast (m := 221) (by decide +kernel)
private theorem bound223 : SourceBound 223 := of_fast (m := 223) (by decide +kernel)
private theorem bound254 : SourceBound 254 := of_fast (m := 254) (by decide +kernel)
private theorem bound255 : SourceBound 255 := of_fast (m := 255) (by decide +kernel)
private theorem bound495 : SourceBound 495 := of_fast (m := 495) (by decide +kernel)
private theorem bound511 : SourceBound 511 := of_fast (m := 511) (by decide +kernel)
private theorem bound1023 : SourceBound 1023 := of_fast (m := 1023) (by decide +kernel)

private theorem checked (m : Fin 1024) (h : m ∈ representatives) : SourceBound m := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound0
  · exact bound1
  · exact bound3
  · exact bound7
  · exact bound15
  · exact bound19
  · exact bound20
  · exact bound21
  · exact bound23
  · exact bound28
  · exact bound29
  · exact bound31
  · exact bound54
  · exact bound55
  · exact bound58
  · exact bound59
  · exact bound62
  · exact bound63
  · exact bound126
  · exact bound127
  · exact bound183
  · exact bound184
  · exact bound185
  · exact bound187
  · exact bound191
  · exact bound207
  · exact bound220
  · exact bound221
  · exact bound223
  · exact bound254
  · exact bound255
  · exact bound495
  · exact bound511
  · exact bound1023

private theorem every_host (m : Fin 1024) : SourceBound m := by
  by_cases h : rank m = 0
  · exact checked m (terminal m h)
  · have hh := every_host (next m)
    change value (model (code ((model m).pullback (swap (move m))))) ≤ _ at hh
    rw [decode, swap_value] at hh
    exact hh
termination_by rank m
decreasing_by exact (decreases m).resolve_left h

/-- A five-vertex certificate with integer factors, checked on every graph order. -/
theorem upper : Target_InducibilityP4_AllOrders 218583052253 1000000000000 := by
  apply upper_of_host_checks 1 p q (by decide) blocks (orders 5) (by decide)
  · simp [blocks, GramBlock.order]
  · intro G
    have h := every_host (code G)
    change value (model (code G)) ≤ _ at h
    rw [decode] at h
    exact h

end Five

end InducibilityP4.SmallUpper
