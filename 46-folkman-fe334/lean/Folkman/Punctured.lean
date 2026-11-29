import Folkman.Defs
import Std

namespace Folkman.Solution.Punctured

def steps : Nat :=
  166234395036685620340683182715784879764943305234429916643047434633711640906212786483169870682538714849321486054783988932441550230179507908195873148411006925757297976593244453838783940202673992648292003501700569065623032219874858230679830

def apexNeighbors : Nat :=
  164252317742814674546100382074356679386903192304412267422658136887079520844362615304040334281181688937731032701745078113899174292716543111641197047797020932022263293197194177145831045464188630747

def diff (a b : Nat) : Nat := (b + 785 - a) % 785
def near (a b : Nat) : Bool := steps.testBit (diff a b)

-- Surviving base labels in increasing order.
def coordinates : Array Nat := #[0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 85, 86, 89, 90, 91, 92, 94, 95, 97, 98, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 124, 125, 126, 127, 128, 129, 131, 132, 134, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 159, 160, 161, 162, 164, 165, 166, 167, 168, 169, 170, 172, 174, 175, 176, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 197, 198, 199, 200, 201, 202, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 225, 226, 227, 228, 229, 230, 231, 233, 235, 236, 237, 238, 239, 240, 242, 243, 246, 247, 248, 249, 251, 252, 254, 255, 257, 259, 260, 261, 262, 263, 264, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 277, 278, 279, 281, 282, 283, 284, 285, 286, 288, 289, 291, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 311, 312, 313, 314, 316, 317, 318, 319, 321, 322, 323, 324, 325, 326, 327, 329, 331, 332, 333, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 354, 355, 356, 357, 358, 359, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 382, 383, 384, 385, 386, 387, 388, 390, 392, 393, 394, 395, 396, 397, 399, 400, 403, 404, 405, 406, 408, 409, 411, 412, 414, 416, 417, 418, 419, 420, 421, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 434, 435, 436, 438, 439, 440, 441, 442, 443, 445, 446, 448, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 468, 469, 470, 471, 473, 474, 475, 476, 478, 479, 480, 481, 482, 483, 484, 486, 488, 489, 490, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 511, 512, 513, 514, 515, 516, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 539, 540, 541, 542, 543, 544, 545, 547, 549, 550, 551, 552, 553, 554, 556, 557, 560, 561, 562, 563, 565, 566, 568, 569, 571, 573, 574, 575, 576, 577, 578, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 591, 592, 593, 595, 596, 597, 598, 599, 600, 602, 603, 605, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 625, 626, 627, 628, 630, 631, 632, 633, 635, 636, 637, 638, 639, 640, 641, 643, 645, 646, 647, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 668, 669, 670, 671, 672, 673, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 696, 697, 698, 699, 700, 701, 702, 704, 706, 707, 708, 709, 710, 711, 713, 714, 717, 718, 719, 720, 722, 723, 725, 726, 728, 730, 731, 732, 733, 734, 735, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 748, 749, 750, 752, 753, 754, 755, 756, 757, 759, 760, 762, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 782, 783, 784]

def label (v : Fin 656) : Nat :=
  if v.val = 655 then 786 else coordinates[v.val]!

def join (a b : Nat) : Prop :=
  if a = 786 then b < 785 ∧ apexNeighbors.testBit b = true
  else if b = 786 then a < 785 ∧ apexNeighbors.testBit a = true
  else a < 785 ∧ b < 785 ∧ near a b = true

def labeledGraph {n : Nat} (label : Fin n → Nat) : SimpleGraph n where
  adj a b := a ≠ b ∧ join (label a) (label b) ∧ join (label b) (label a)
  symm _ _ h := ⟨Ne.symm h.1, h.2.2, h.2.1⟩
  loopless _ h := h.1 rfl

abbrev candidate := labeledGraph label

private def neighbors (s : Nat) := (List.range 785).filter s.testBit
private def triangleCheck (s : Nat) : Bool := (neighbors s).all fun a =>
  let nb := (neighbors s).filter (near a)
  nb.all fun b => nb.all fun c => !(near b c)

private theorem sound {s a b c : Nat} (h : triangleCheck s = true)
    (ha : a < 785) (hb : b < 785) (hc : c < 785)
    (ma : s.testBit a = true) (mb : s.testBit b = true) (mc : s.testBit c = true)
    (ab : near a b = true) (ac : near a c = true) : near b c ≠ true := by
  have mem {z} (hz : z < 785) (mz : s.testBit z = true) : z ∈ neighbors s :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hz, mz⟩
  have h₁ := List.all_eq_true.mp h a (mem ha ma)
  have h₂ := List.all_eq_true.mp h₁ b (List.mem_filter.mpr ⟨mem hb mb, ab⟩)
  have h₃ := List.all_eq_true.mp h₂ c (List.mem_filter.mpr ⟨mem hc mc, ac⟩)
  simpa using h₃

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem baseCheck : triangleCheck steps = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem apexCheck : triangleCheck apexNeighbors = true := by decide +kernel

private theorem diff_translate {a b c : Nat} (ha : a < 785) (hb : b < 785)
    (hc : c < 785) : diff (diff a b) (diff a c) = diff b c := by
  unfold diff
  omega

private theorem core {a b c d : Nat} (ha : a < 785) (hb : b < 785)
    (hc : c < 785) (hd : d < 785) (ab : near a b) (ac : near a c)
    (ad : near a d) (bc : near b c) (bd : near b d) (cd : near c d) : False := by
  apply sound baseCheck (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) ab ac ad
  · exact (congrArg steps.testBit (diff_translate ha hb hc)).trans bc
  · exact (congrArg steps.testBit (diff_translate ha hb hd)).trans bd
  · exact (congrArg steps.testBit (diff_translate ha hc hd)).trans cd

theorem labeledGraph_k4Free {n : Nat} (label : Fin n → Nat) : K4Free (labeledGraph label) := by
  intro a b c d ab ac ad bc bd cd
  have A := ab.2; have B := ac.2; have C := ad.2
  have D := bc.2; have E := bd.2; have F := cd.2
  by_cases aa : label a = 786 <;> by_cases bb : label b = 786 <;>
    by_cases cc : label c = 786 <;> by_cases dd : label d = 786 <;>
    simp [join, aa, bb, cc, dd] at A B C D E F
  all_goals first
    | exact core A.1.1 A.1.2.1 B.1.2.1 C.1.2.1 A.1.2.2 B.1.2.2 C.1.2.2 D.1.2.2 E.1.2.2 F.1.2.2
    | apply sound apexCheck (a := label a) (b := label b) (c := label c) <;> grind
    | apply sound apexCheck (a := label a) (b := label b) (c := label d) <;> grind
    | apply sound apexCheck (a := label a) (b := label c) (c := label d) <;> grind
    | apply sound apexCheck (a := label b) (b := label c) (c := label d) <;> grind

theorem candidate_k4Free : K4Free candidate := labeledGraph_k4Free label

end Folkman.Solution.Punctured
