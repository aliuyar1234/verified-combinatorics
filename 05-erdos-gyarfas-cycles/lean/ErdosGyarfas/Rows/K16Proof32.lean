import ErdosGyarfas.Rows.K16Data32
import ErdosGyarfas.Rows.K16Proof31

namespace ErdosGyarfas.Rows.K16
open PackedForcing
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f11599 : PackedForcing.Closed 16 s11599 :=
  checked [⟨s11598,f11598⟩] seg11599 valid11599

theorem f11600 : PackedForcing.Closed 16 s11600 :=
  checked [⟨s11597,f11597⟩,⟨s11599,f11599⟩] seg11600 valid11600

theorem f11601 : PackedForcing.Closed 16 s11601 :=
  checked [⟨s11594,f11594⟩,⟨s11600,f11600⟩] seg11601 valid11601

theorem f11602 : PackedForcing.Closed 16 s11602 :=
  checked [⟨s11594,f11594⟩,⟨s11601,f11601⟩] seg11602 valid11602

theorem f11603 : PackedForcing.Closed 16 s11603 :=
  checked [⟨s11590,f11590⟩,⟨s11594,f11594⟩,⟨s11602,f11602⟩] seg11603 valid11603

theorem f11604 : PackedForcing.Closed 16 s11604 :=
  checked [⟨s11590,f11590⟩,⟨s11603,f11603⟩] seg11604 valid11604

theorem f11605 : PackedForcing.Closed 16 s11605 :=
  checked [⟨s11576,f11576⟩,⟨s11604,f11604⟩] seg11605 valid11605

theorem f11606 : PackedForcing.Closed 16 s11606 :=
  checked [⟨s11525,f11525⟩,⟨s11572,f11572⟩,⟨s11539,f11539⟩,⟨s11605,f11605⟩] seg11606 valid11606

theorem f11607 : PackedForcing.Closed 16 s11607 :=
  checked [⟨s11525,f11525⟩,⟨s11539,f11539⟩,⟨s11572,f11572⟩,⟨s11606,f11606⟩] seg11607 valid11607

theorem f11608 : PackedForcing.Closed 16 s11608 :=
  checked [⟨s11525,f11525⟩,⟨s11539,f11539⟩,⟨s11607,f11607⟩] seg11608 valid11608

theorem f11609 : PackedForcing.Closed 16 s11609 :=
  checked [⟨s11490,f11490⟩,⟨s11525,f11525⟩,⟨s11608,f11608⟩] seg11609 valid11609

theorem f11610 : PackedForcing.Closed 16 s11610 :=
  checked [⟨s11525,f11525⟩,⟨s11609,f11609⟩] seg11610 valid11610

theorem f11611 : PackedForcing.Closed 16 s11611 :=
  checked [⟨s11490,f11490⟩,⟨s11610,f11610⟩] seg11611 valid11611

theorem f11612 : PackedForcing.Closed 16 s11612 :=
  checked [⟨s11611,f11611⟩] seg11612 valid11612

theorem f11613 : PackedForcing.Closed 16 s11613 :=
  checked [⟨s11612,f11612⟩] seg11613 valid11613

theorem f11614 : PackedForcing.Closed 16 s11614 :=
  checked [⟨s11455,f11455⟩,⟨s11613,f11613⟩] seg11614 valid11614

theorem f11615 : PackedForcing.Closed 16 s11615 :=
  checked [⟨s11614,f11614⟩] seg11615 valid11615

theorem f11616 : PackedForcing.Closed 16 s11616 :=
  checked [⟨s11615,f11615⟩] seg11616 valid11616

theorem f11617 : PackedForcing.Closed 16 s11617 :=
  checked [] seg11617 valid11617

theorem f11618 : PackedForcing.Closed 16 s11618 :=
  checked [⟨s11617,f11617⟩] seg11618 valid11618

theorem f11619 : PackedForcing.Closed 16 s11619 :=
  checked [⟨s11618,f11618⟩] seg11619 valid11619

theorem f11620 : PackedForcing.Closed 16 s11620 :=
  checked [⟨s11619,f11619⟩] seg11620 valid11620

theorem f11621 : PackedForcing.Closed 16 s11621 :=
  checked [] seg11621 valid11621

theorem f11622 : PackedForcing.Closed 16 s11622 :=
  checked [⟨s11621,f11621⟩] seg11622 valid11622

theorem f11623 : PackedForcing.Closed 16 s11623 :=
  checked [⟨s11622,f11622⟩] seg11623 valid11623

theorem f11624 : PackedForcing.Closed 16 s11624 :=
  checked [⟨s11623,f11623⟩] seg11624 valid11624

theorem f11625 : PackedForcing.Closed 16 s11625 :=
  checked [] seg11625 valid11625

theorem f11626 : PackedForcing.Closed 16 s11626 :=
  checked [⟨s11625,f11625⟩] seg11626 valid11626

theorem f11627 : PackedForcing.Closed 16 s11627 :=
  checked [⟨s11626,f11626⟩] seg11627 valid11627

theorem f11628 : PackedForcing.Closed 16 s11628 :=
  checked [] seg11628 valid11628

theorem f11629 : PackedForcing.Closed 16 s11629 :=
  checked [⟨s11628,f11628⟩] seg11629 valid11629

theorem f11630 : PackedForcing.Closed 16 s11630 :=
  checked [⟨s11627,f11627⟩,⟨s11629,f11629⟩] seg11630 valid11630

theorem f11631 : PackedForcing.Closed 16 s11631 :=
  checked [⟨s11624,f11624⟩,⟨s11630,f11630⟩] seg11631 valid11631

theorem f11632 : PackedForcing.Closed 16 s11632 :=
  checked [⟨s11624,f11624⟩,⟨s11631,f11631⟩] seg11632 valid11632

theorem f11633 : PackedForcing.Closed 16 s11633 :=
  checked [⟨s11632,f11632⟩] seg11633 valid11633

theorem f11634 : PackedForcing.Closed 16 s11634 :=
  checked [⟨s11633,f11633⟩] seg11634 valid11634

theorem f11635 : PackedForcing.Closed 16 s11635 :=
  checked [] seg11635 valid11635

theorem f11636 : PackedForcing.Closed 16 s11636 :=
  checked [⟨s11635,f11635⟩] seg11636 valid11636

theorem f11637 : PackedForcing.Closed 16 s11637 :=
  checked [⟨s11636,f11636⟩] seg11637 valid11637

theorem f11638 : PackedForcing.Closed 16 s11638 :=
  checked [⟨s11637,f11637⟩] seg11638 valid11638

theorem f11639 : PackedForcing.Closed 16 s11639 :=
  checked [] seg11639 valid11639

theorem f11640 : PackedForcing.Closed 16 s11640 :=
  checked [⟨s11639,f11639⟩] seg11640 valid11640

theorem f11641 : PackedForcing.Closed 16 s11641 :=
  checked [⟨s11640,f11640⟩] seg11641 valid11641

theorem f11642 : PackedForcing.Closed 16 s11642 :=
  checked [] seg11642 valid11642

theorem f11643 : PackedForcing.Closed 16 s11643 :=
  checked [⟨s11642,f11642⟩] seg11643 valid11643

theorem f11644 : PackedForcing.Closed 16 s11644 :=
  checked [⟨s11641,f11641⟩,⟨s11643,f11643⟩] seg11644 valid11644

theorem f11645 : PackedForcing.Closed 16 s11645 :=
  checked [⟨s11638,f11638⟩,⟨s11644,f11644⟩] seg11645 valid11645

theorem f11646 : PackedForcing.Closed 16 s11646 :=
  checked [⟨s11638,f11638⟩,⟨s11645,f11645⟩] seg11646 valid11646

theorem f11647 : PackedForcing.Closed 16 s11647 :=
  checked [⟨s11634,f11634⟩,⟨s11638,f11638⟩,⟨s11646,f11646⟩] seg11647 valid11647

theorem f11648 : PackedForcing.Closed 16 s11648 :=
  checked [⟨s11634,f11634⟩,⟨s11647,f11647⟩] seg11648 valid11648

theorem f11649 : PackedForcing.Closed 16 s11649 :=
  checked [⟨s11620,f11620⟩,⟨s11648,f11648⟩] seg11649 valid11649

theorem f11650 : PackedForcing.Closed 16 s11650 :=
  checked [⟨s11649,f11649⟩] seg11650 valid11650

theorem f11651 : PackedForcing.Closed 16 s11651 :=
  checked [⟨s11650,f11650⟩] seg11651 valid11651

theorem f11652 : PackedForcing.Closed 16 s11652 :=
  checked [] seg11652 valid11652

theorem f11653 : PackedForcing.Closed 16 s11653 :=
  checked [⟨s11652,f11652⟩] seg11653 valid11653

theorem f11654 : PackedForcing.Closed 16 s11654 :=
  checked [⟨s11653,f11653⟩] seg11654 valid11654

theorem f11655 : PackedForcing.Closed 16 s11655 :=
  checked [⟨s11654,f11654⟩] seg11655 valid11655

theorem f11656 : PackedForcing.Closed 16 s11656 :=
  checked [] seg11656 valid11656

theorem f11657 : PackedForcing.Closed 16 s11657 :=
  checked [⟨s11656,f11656⟩] seg11657 valid11657

theorem f11658 : PackedForcing.Closed 16 s11658 :=
  checked [⟨s11657,f11657⟩] seg11658 valid11658

theorem f11659 : PackedForcing.Closed 16 s11659 :=
  checked [⟨s11658,f11658⟩] seg11659 valid11659

theorem f11660 : PackedForcing.Closed 16 s11660 :=
  checked [] seg11660 valid11660

theorem f11661 : PackedForcing.Closed 16 s11661 :=
  checked [⟨s11660,f11660⟩] seg11661 valid11661

theorem f11662 : PackedForcing.Closed 16 s11662 :=
  checked [⟨s11661,f11661⟩] seg11662 valid11662

theorem f11663 : PackedForcing.Closed 16 s11663 :=
  checked [] seg11663 valid11663

theorem f11664 : PackedForcing.Closed 16 s11664 :=
  checked [⟨s11663,f11663⟩] seg11664 valid11664

theorem f11665 : PackedForcing.Closed 16 s11665 :=
  checked [⟨s11662,f11662⟩,⟨s11664,f11664⟩] seg11665 valid11665

theorem f11666 : PackedForcing.Closed 16 s11666 :=
  checked [⟨s11659,f11659⟩,⟨s11665,f11665⟩] seg11666 valid11666

theorem f11667 : PackedForcing.Closed 16 s11667 :=
  checked [⟨s11659,f11659⟩,⟨s11666,f11666⟩] seg11667 valid11667

theorem f11668 : PackedForcing.Closed 16 s11668 :=
  checked [⟨s11667,f11667⟩] seg11668 valid11668

theorem f11669 : PackedForcing.Closed 16 s11669 :=
  checked [⟨s11668,f11668⟩] seg11669 valid11669

theorem f11670 : PackedForcing.Closed 16 s11670 :=
  checked [] seg11670 valid11670

theorem f11671 : PackedForcing.Closed 16 s11671 :=
  checked [⟨s11670,f11670⟩] seg11671 valid11671

theorem f11672 : PackedForcing.Closed 16 s11672 :=
  checked [⟨s11671,f11671⟩] seg11672 valid11672

theorem f11673 : PackedForcing.Closed 16 s11673 :=
  checked [⟨s11672,f11672⟩] seg11673 valid11673

theorem f11674 : PackedForcing.Closed 16 s11674 :=
  checked [] seg11674 valid11674

theorem f11675 : PackedForcing.Closed 16 s11675 :=
  checked [⟨s11674,f11674⟩] seg11675 valid11675

theorem f11676 : PackedForcing.Closed 16 s11676 :=
  checked [⟨s11675,f11675⟩] seg11676 valid11676

theorem f11677 : PackedForcing.Closed 16 s11677 :=
  checked [] seg11677 valid11677

theorem f11678 : PackedForcing.Closed 16 s11678 :=
  checked [⟨s11677,f11677⟩] seg11678 valid11678

theorem f11679 : PackedForcing.Closed 16 s11679 :=
  checked [⟨s11676,f11676⟩,⟨s11678,f11678⟩] seg11679 valid11679

theorem f11680 : PackedForcing.Closed 16 s11680 :=
  checked [⟨s11673,f11673⟩,⟨s11679,f11679⟩] seg11680 valid11680

theorem f11681 : PackedForcing.Closed 16 s11681 :=
  checked [⟨s11673,f11673⟩,⟨s11680,f11680⟩] seg11681 valid11681

theorem f11682 : PackedForcing.Closed 16 s11682 :=
  checked [⟨s11669,f11669⟩,⟨s11673,f11673⟩,⟨s11681,f11681⟩] seg11682 valid11682

theorem f11683 : PackedForcing.Closed 16 s11683 :=
  checked [⟨s11669,f11669⟩,⟨s11682,f11682⟩] seg11683 valid11683

theorem f11684 : PackedForcing.Closed 16 s11684 :=
  checked [⟨s11655,f11655⟩,⟨s11683,f11683⟩] seg11684 valid11684

theorem f11685 : PackedForcing.Closed 16 s11685 :=
  checked [⟨s11684,f11684⟩] seg11685 valid11685

theorem f11686 : PackedForcing.Closed 16 s11686 :=
  checked [⟨s11685,f11685⟩] seg11686 valid11686

theorem f11687 : PackedForcing.Closed 16 s11687 :=
  checked [] seg11687 valid11687

theorem f11688 : PackedForcing.Closed 16 s11688 :=
  checked [⟨s11687,f11687⟩] seg11688 valid11688

theorem f11689 : PackedForcing.Closed 16 s11689 :=
  checked [⟨s11686,f11686⟩,⟨s11688,f11688⟩] seg11689 valid11689

theorem f11690 : PackedForcing.Closed 16 s11690 :=
  checked [] seg11690 valid11690

theorem f11691 : PackedForcing.Closed 16 s11691 :=
  checked [⟨s11690,f11690⟩] seg11691 valid11691

theorem f11692 : PackedForcing.Closed 16 s11692 :=
  checked [⟨s11691,f11691⟩] seg11692 valid11692

theorem f11693 : PackedForcing.Closed 16 s11693 :=
  checked [⟨s11692,f11692⟩] seg11693 valid11693

theorem f11694 : PackedForcing.Closed 16 s11694 :=
  checked [] seg11694 valid11694

theorem f11695 : PackedForcing.Closed 16 s11695 :=
  checked [⟨s11694,f11694⟩] seg11695 valid11695

theorem f11696 : PackedForcing.Closed 16 s11696 :=
  checked [⟨s11695,f11695⟩] seg11696 valid11696

theorem f11697 : PackedForcing.Closed 16 s11697 :=
  checked [⟨s11696,f11696⟩] seg11697 valid11697

theorem f11698 : PackedForcing.Closed 16 s11698 :=
  checked [] seg11698 valid11698

theorem f11699 : PackedForcing.Closed 16 s11699 :=
  checked [⟨s11698,f11698⟩] seg11699 valid11699

theorem f11700 : PackedForcing.Closed 16 s11700 :=
  checked [⟨s11699,f11699⟩] seg11700 valid11700

theorem f11701 : PackedForcing.Closed 16 s11701 :=
  checked [] seg11701 valid11701

theorem f11702 : PackedForcing.Closed 16 s11702 :=
  checked [⟨s11701,f11701⟩] seg11702 valid11702

theorem f11703 : PackedForcing.Closed 16 s11703 :=
  checked [⟨s11700,f11700⟩,⟨s11702,f11702⟩] seg11703 valid11703

theorem f11704 : PackedForcing.Closed 16 s11704 :=
  checked [⟨s11697,f11697⟩,⟨s11703,f11703⟩] seg11704 valid11704

theorem f11705 : PackedForcing.Closed 16 s11705 :=
  checked [⟨s11697,f11697⟩,⟨s11704,f11704⟩] seg11705 valid11705

theorem f11706 : PackedForcing.Closed 16 s11706 :=
  checked [⟨s11705,f11705⟩] seg11706 valid11706

theorem f11707 : PackedForcing.Closed 16 s11707 :=
  checked [⟨s11706,f11706⟩] seg11707 valid11707

theorem f11708 : PackedForcing.Closed 16 s11708 :=
  checked [] seg11708 valid11708

theorem f11709 : PackedForcing.Closed 16 s11709 :=
  checked [⟨s11708,f11708⟩] seg11709 valid11709

theorem f11710 : PackedForcing.Closed 16 s11710 :=
  checked [⟨s11709,f11709⟩] seg11710 valid11710

theorem f11711 : PackedForcing.Closed 16 s11711 :=
  checked [⟨s11710,f11710⟩] seg11711 valid11711

theorem f11712 : PackedForcing.Closed 16 s11712 :=
  checked [] seg11712 valid11712

theorem f11713 : PackedForcing.Closed 16 s11713 :=
  checked [⟨s11712,f11712⟩] seg11713 valid11713

theorem f11714 : PackedForcing.Closed 16 s11714 :=
  checked [⟨s11713,f11713⟩] seg11714 valid11714

theorem f11715 : PackedForcing.Closed 16 s11715 :=
  checked [] seg11715 valid11715

theorem f11716 : PackedForcing.Closed 16 s11716 :=
  checked [⟨s11715,f11715⟩] seg11716 valid11716

theorem f11717 : PackedForcing.Closed 16 s11717 :=
  checked [⟨s11714,f11714⟩,⟨s11716,f11716⟩] seg11717 valid11717

theorem f11718 : PackedForcing.Closed 16 s11718 :=
  checked [⟨s11711,f11711⟩,⟨s11717,f11717⟩] seg11718 valid11718

theorem f11719 : PackedForcing.Closed 16 s11719 :=
  checked [⟨s11711,f11711⟩,⟨s11718,f11718⟩] seg11719 valid11719

theorem f11720 : PackedForcing.Closed 16 s11720 :=
  checked [⟨s11707,f11707⟩,⟨s11711,f11711⟩,⟨s11719,f11719⟩] seg11720 valid11720

theorem f11721 : PackedForcing.Closed 16 s11721 :=
  checked [⟨s11707,f11707⟩,⟨s11720,f11720⟩] seg11721 valid11721

theorem f11722 : PackedForcing.Closed 16 s11722 :=
  checked [⟨s11693,f11693⟩,⟨s11721,f11721⟩] seg11722 valid11722

theorem f11723 : PackedForcing.Closed 16 s11723 :=
  checked [] seg11723 valid11723

theorem f11724 : PackedForcing.Closed 16 s11724 :=
  checked [⟨s11723,f11723⟩] seg11724 valid11724

theorem f11725 : PackedForcing.Closed 16 s11725 :=
  checked [⟨s11724,f11724⟩] seg11725 valid11725

theorem f11726 : PackedForcing.Closed 16 s11726 :=
  checked [⟨s11725,f11725⟩] seg11726 valid11726

theorem f11727 : PackedForcing.Closed 16 s11727 :=
  checked [] seg11727 valid11727

theorem f11728 : PackedForcing.Closed 16 s11728 :=
  checked [⟨s11727,f11727⟩] seg11728 valid11728

theorem f11729 : PackedForcing.Closed 16 s11729 :=
  checked [⟨s11728,f11728⟩] seg11729 valid11729

theorem f11730 : PackedForcing.Closed 16 s11730 :=
  checked [⟨s11729,f11729⟩] seg11730 valid11730

theorem f11731 : PackedForcing.Closed 16 s11731 :=
  checked [] seg11731 valid11731

theorem f11732 : PackedForcing.Closed 16 s11732 :=
  checked [⟨s11731,f11731⟩] seg11732 valid11732

theorem f11733 : PackedForcing.Closed 16 s11733 :=
  checked [⟨s11732,f11732⟩] seg11733 valid11733

theorem f11734 : PackedForcing.Closed 16 s11734 :=
  checked [] seg11734 valid11734

theorem f11735 : PackedForcing.Closed 16 s11735 :=
  checked [⟨s11734,f11734⟩] seg11735 valid11735

theorem f11736 : PackedForcing.Closed 16 s11736 :=
  checked [⟨s11733,f11733⟩,⟨s11735,f11735⟩] seg11736 valid11736

theorem f11737 : PackedForcing.Closed 16 s11737 :=
  checked [⟨s11730,f11730⟩,⟨s11736,f11736⟩] seg11737 valid11737

theorem f11738 : PackedForcing.Closed 16 s11738 :=
  checked [⟨s11730,f11730⟩,⟨s11737,f11737⟩] seg11738 valid11738

theorem f11739 : PackedForcing.Closed 16 s11739 :=
  checked [⟨s11738,f11738⟩] seg11739 valid11739

theorem f11740 : PackedForcing.Closed 16 s11740 :=
  checked [⟨s11739,f11739⟩] seg11740 valid11740

theorem f11741 : PackedForcing.Closed 16 s11741 :=
  checked [] seg11741 valid11741

theorem f11742 : PackedForcing.Closed 16 s11742 :=
  checked [⟨s11741,f11741⟩] seg11742 valid11742

theorem f11743 : PackedForcing.Closed 16 s11743 :=
  checked [⟨s11742,f11742⟩] seg11743 valid11743

theorem f11744 : PackedForcing.Closed 16 s11744 :=
  checked [⟨s11743,f11743⟩] seg11744 valid11744

theorem f11745 : PackedForcing.Closed 16 s11745 :=
  checked [] seg11745 valid11745

theorem f11746 : PackedForcing.Closed 16 s11746 :=
  checked [⟨s11745,f11745⟩] seg11746 valid11746

theorem f11747 : PackedForcing.Closed 16 s11747 :=
  checked [⟨s11746,f11746⟩] seg11747 valid11747

theorem f11748 : PackedForcing.Closed 16 s11748 :=
  checked [] seg11748 valid11748

theorem f11749 : PackedForcing.Closed 16 s11749 :=
  checked [⟨s11748,f11748⟩] seg11749 valid11749

theorem f11750 : PackedForcing.Closed 16 s11750 :=
  checked [⟨s11747,f11747⟩,⟨s11749,f11749⟩] seg11750 valid11750

theorem f11751 : PackedForcing.Closed 16 s11751 :=
  checked [⟨s11744,f11744⟩,⟨s11750,f11750⟩] seg11751 valid11751

theorem f11752 : PackedForcing.Closed 16 s11752 :=
  checked [⟨s11744,f11744⟩,⟨s11751,f11751⟩] seg11752 valid11752

theorem f11753 : PackedForcing.Closed 16 s11753 :=
  checked [⟨s11740,f11740⟩,⟨s11744,f11744⟩,⟨s11752,f11752⟩] seg11753 valid11753

theorem f11754 : PackedForcing.Closed 16 s11754 :=
  checked [⟨s11740,f11740⟩,⟨s11753,f11753⟩] seg11754 valid11754

theorem f11755 : PackedForcing.Closed 16 s11755 :=
  checked [⟨s11726,f11726⟩,⟨s11754,f11754⟩] seg11755 valid11755

theorem f11756 : PackedForcing.Closed 16 s11756 :=
  checked [⟨s11686,f11686⟩,⟨s11722,f11722⟩,⟨s11689,f11689⟩,⟨s11755,f11755⟩] seg11756 valid11756

theorem f11757 : PackedForcing.Closed 16 s11757 :=
  checked [⟨s11686,f11686⟩,⟨s11689,f11689⟩,⟨s11722,f11722⟩,⟨s11756,f11756⟩] seg11757 valid11757

theorem f11758 : PackedForcing.Closed 16 s11758 :=
  checked [⟨s11686,f11686⟩,⟨s11689,f11689⟩,⟨s11757,f11757⟩] seg11758 valid11758

theorem f11759 : PackedForcing.Closed 16 s11759 :=
  checked [⟨s11651,f11651⟩,⟨s11686,f11686⟩,⟨s11758,f11758⟩] seg11759 valid11759

theorem f11760 : PackedForcing.Closed 16 s11760 :=
  checked [⟨s11686,f11686⟩,⟨s11759,f11759⟩] seg11760 valid11760

theorem f11761 : PackedForcing.Closed 16 s11761 :=
  checked [⟨s11651,f11651⟩,⟨s11760,f11760⟩] seg11761 valid11761

theorem f11762 : PackedForcing.Closed 16 s11762 :=
  checked [⟨s11761,f11761⟩] seg11762 valid11762

theorem f11763 : PackedForcing.Closed 16 s11763 :=
  checked [⟨s11762,f11762⟩] seg11763 valid11763

theorem f11764 : PackedForcing.Closed 16 s11764 :=
  checked [⟨s11763,f11763⟩] seg11764 valid11764

theorem f11765 : PackedForcing.Closed 16 s11765 :=
  checked [⟨s11764,f11764⟩] seg11765 valid11765

theorem f11766 : PackedForcing.Closed 16 s11766 :=
  checked [⟨s11765,f11765⟩] seg11766 valid11766

theorem f11767 : PackedForcing.Closed 16 s11767 :=
  checked [] seg11767 valid11767

theorem f11768 : PackedForcing.Closed 16 s11768 :=
  checked [⟨s11767,f11767⟩] seg11768 valid11768

theorem f11769 : PackedForcing.Closed 16 s11769 :=
  checked [⟨s11768,f11768⟩] seg11769 valid11769

theorem f11770 : PackedForcing.Closed 16 s11770 :=
  checked [⟨s11769,f11769⟩] seg11770 valid11770

theorem f11771 : PackedForcing.Closed 16 s11771 :=
  checked [] seg11771 valid11771

theorem f11772 : PackedForcing.Closed 16 s11772 :=
  checked [⟨s11771,f11771⟩] seg11772 valid11772

theorem f11773 : PackedForcing.Closed 16 s11773 :=
  checked [⟨s11772,f11772⟩] seg11773 valid11773

theorem f11774 : PackedForcing.Closed 16 s11774 :=
  checked [⟨s11773,f11773⟩] seg11774 valid11774

theorem f11775 : PackedForcing.Closed 16 s11775 :=
  checked [] seg11775 valid11775

theorem f11776 : PackedForcing.Closed 16 s11776 :=
  checked [⟨s11775,f11775⟩] seg11776 valid11776

theorem f11777 : PackedForcing.Closed 16 s11777 :=
  checked [⟨s11776,f11776⟩] seg11777 valid11777

theorem f11778 : PackedForcing.Closed 16 s11778 :=
  checked [] seg11778 valid11778

theorem f11779 : PackedForcing.Closed 16 s11779 :=
  checked [⟨s11778,f11778⟩] seg11779 valid11779

theorem f11780 : PackedForcing.Closed 16 s11780 :=
  checked [⟨s11777,f11777⟩,⟨s11779,f11779⟩] seg11780 valid11780

theorem f11781 : PackedForcing.Closed 16 s11781 :=
  checked [⟨s11774,f11774⟩,⟨s11780,f11780⟩] seg11781 valid11781

theorem f11782 : PackedForcing.Closed 16 s11782 :=
  checked [⟨s11774,f11774⟩,⟨s11781,f11781⟩] seg11782 valid11782

theorem f11783 : PackedForcing.Closed 16 s11783 :=
  checked [⟨s11782,f11782⟩] seg11783 valid11783

theorem f11784 : PackedForcing.Closed 16 s11784 :=
  checked [⟨s11783,f11783⟩] seg11784 valid11784

theorem f11785 : PackedForcing.Closed 16 s11785 :=
  checked [] seg11785 valid11785

theorem f11786 : PackedForcing.Closed 16 s11786 :=
  checked [⟨s11785,f11785⟩] seg11786 valid11786

theorem f11787 : PackedForcing.Closed 16 s11787 :=
  checked [⟨s11786,f11786⟩] seg11787 valid11787

theorem f11788 : PackedForcing.Closed 16 s11788 :=
  checked [⟨s11787,f11787⟩] seg11788 valid11788

theorem f11789 : PackedForcing.Closed 16 s11789 :=
  checked [] seg11789 valid11789

theorem f11790 : PackedForcing.Closed 16 s11790 :=
  checked [⟨s11789,f11789⟩] seg11790 valid11790

theorem f11791 : PackedForcing.Closed 16 s11791 :=
  checked [⟨s11790,f11790⟩] seg11791 valid11791

theorem f11792 : PackedForcing.Closed 16 s11792 :=
  checked [] seg11792 valid11792

theorem f11793 : PackedForcing.Closed 16 s11793 :=
  checked [⟨s11792,f11792⟩] seg11793 valid11793

theorem f11794 : PackedForcing.Closed 16 s11794 :=
  checked [⟨s11791,f11791⟩,⟨s11793,f11793⟩] seg11794 valid11794

theorem f11795 : PackedForcing.Closed 16 s11795 :=
  checked [⟨s11788,f11788⟩,⟨s11794,f11794⟩] seg11795 valid11795

theorem f11796 : PackedForcing.Closed 16 s11796 :=
  checked [⟨s11788,f11788⟩,⟨s11795,f11795⟩] seg11796 valid11796

theorem f11797 : PackedForcing.Closed 16 s11797 :=
  checked [⟨s11784,f11784⟩,⟨s11788,f11788⟩,⟨s11796,f11796⟩] seg11797 valid11797

theorem f11798 : PackedForcing.Closed 16 s11798 :=
  checked [⟨s11784,f11784⟩,⟨s11797,f11797⟩] seg11798 valid11798

theorem f11799 : PackedForcing.Closed 16 s11799 :=
  checked [⟨s11770,f11770⟩,⟨s11798,f11798⟩] seg11799 valid11799

theorem f11800 : PackedForcing.Closed 16 s11800 :=
  checked [] seg11800 valid11800

theorem f11801 : PackedForcing.Closed 16 s11801 :=
  checked [⟨s11800,f11800⟩] seg11801 valid11801

theorem f11802 : PackedForcing.Closed 16 s11802 :=
  checked [⟨s11801,f11801⟩] seg11802 valid11802

theorem f11803 : PackedForcing.Closed 16 s11803 :=
  checked [⟨s11802,f11802⟩] seg11803 valid11803

theorem f11804 : PackedForcing.Closed 16 s11804 :=
  checked [] seg11804 valid11804

theorem f11805 : PackedForcing.Closed 16 s11805 :=
  checked [⟨s11804,f11804⟩] seg11805 valid11805

theorem f11806 : PackedForcing.Closed 16 s11806 :=
  checked [⟨s11805,f11805⟩] seg11806 valid11806

theorem f11807 : PackedForcing.Closed 16 s11807 :=
  checked [⟨s11806,f11806⟩] seg11807 valid11807

theorem f11808 : PackedForcing.Closed 16 s11808 :=
  checked [] seg11808 valid11808

theorem f11809 : PackedForcing.Closed 16 s11809 :=
  checked [⟨s11808,f11808⟩] seg11809 valid11809

theorem f11810 : PackedForcing.Closed 16 s11810 :=
  checked [⟨s11809,f11809⟩] seg11810 valid11810

theorem f11811 : PackedForcing.Closed 16 s11811 :=
  checked [] seg11811 valid11811

theorem f11812 : PackedForcing.Closed 16 s11812 :=
  checked [⟨s11811,f11811⟩] seg11812 valid11812

theorem f11813 : PackedForcing.Closed 16 s11813 :=
  checked [⟨s11810,f11810⟩,⟨s11812,f11812⟩] seg11813 valid11813

theorem f11814 : PackedForcing.Closed 16 s11814 :=
  checked [⟨s11807,f11807⟩,⟨s11813,f11813⟩] seg11814 valid11814

theorem f11815 : PackedForcing.Closed 16 s11815 :=
  checked [⟨s11807,f11807⟩,⟨s11814,f11814⟩] seg11815 valid11815

theorem f11816 : PackedForcing.Closed 16 s11816 :=
  checked [⟨s11815,f11815⟩] seg11816 valid11816

theorem f11817 : PackedForcing.Closed 16 s11817 :=
  checked [⟨s11816,f11816⟩] seg11817 valid11817

theorem f11818 : PackedForcing.Closed 16 s11818 :=
  checked [] seg11818 valid11818

theorem f11819 : PackedForcing.Closed 16 s11819 :=
  checked [⟨s11818,f11818⟩] seg11819 valid11819

theorem f11820 : PackedForcing.Closed 16 s11820 :=
  checked [⟨s11819,f11819⟩] seg11820 valid11820

theorem f11821 : PackedForcing.Closed 16 s11821 :=
  checked [⟨s11820,f11820⟩] seg11821 valid11821

theorem f11822 : PackedForcing.Closed 16 s11822 :=
  checked [] seg11822 valid11822

theorem f11823 : PackedForcing.Closed 16 s11823 :=
  checked [⟨s11822,f11822⟩] seg11823 valid11823

theorem f11824 : PackedForcing.Closed 16 s11824 :=
  checked [⟨s11823,f11823⟩] seg11824 valid11824

theorem f11825 : PackedForcing.Closed 16 s11825 :=
  checked [] seg11825 valid11825

theorem f11826 : PackedForcing.Closed 16 s11826 :=
  checked [⟨s11825,f11825⟩] seg11826 valid11826

theorem f11827 : PackedForcing.Closed 16 s11827 :=
  checked [⟨s11824,f11824⟩,⟨s11826,f11826⟩] seg11827 valid11827

theorem f11828 : PackedForcing.Closed 16 s11828 :=
  checked [⟨s11821,f11821⟩,⟨s11827,f11827⟩] seg11828 valid11828

theorem f11829 : PackedForcing.Closed 16 s11829 :=
  checked [⟨s11821,f11821⟩,⟨s11828,f11828⟩] seg11829 valid11829

theorem f11830 : PackedForcing.Closed 16 s11830 :=
  checked [⟨s11817,f11817⟩,⟨s11821,f11821⟩,⟨s11829,f11829⟩] seg11830 valid11830

theorem f11831 : PackedForcing.Closed 16 s11831 :=
  checked [⟨s11817,f11817⟩,⟨s11830,f11830⟩] seg11831 valid11831

theorem f11832 : PackedForcing.Closed 16 s11832 :=
  checked [⟨s11803,f11803⟩,⟨s11831,f11831⟩] seg11832 valid11832

theorem f11833 : PackedForcing.Closed 16 s11833 :=
  checked [⟨s11766,f11766⟩,⟨s11799,f11799⟩,⟨s11832,f11832⟩] seg11833 valid11833

theorem f11834 : PackedForcing.Closed 16 s11834 :=
  checked [⟨s11833,f11833⟩] seg11834 valid11834

theorem f11835 : PackedForcing.Closed 16 s11835 :=
  checked [⟨s11834,f11834⟩] seg11835 valid11835

theorem f11836 : PackedForcing.Closed 16 s11836 :=
  checked [] seg11836 valid11836

theorem f11837 : PackedForcing.Closed 16 s11837 :=
  checked [⟨s11836,f11836⟩] seg11837 valid11837

theorem f11838 : PackedForcing.Closed 16 s11838 :=
  checked [⟨s11837,f11837⟩] seg11838 valid11838

theorem f11839 : PackedForcing.Closed 16 s11839 :=
  checked [⟨s11838,f11838⟩] seg11839 valid11839

theorem f11840 : PackedForcing.Closed 16 s11840 :=
  checked [] seg11840 valid11840

theorem f11841 : PackedForcing.Closed 16 s11841 :=
  checked [⟨s11840,f11840⟩] seg11841 valid11841

theorem f11842 : PackedForcing.Closed 16 s11842 :=
  checked [⟨s11841,f11841⟩] seg11842 valid11842

theorem f11843 : PackedForcing.Closed 16 s11843 :=
  checked [⟨s11842,f11842⟩] seg11843 valid11843

theorem f11844 : PackedForcing.Closed 16 s11844 :=
  checked [] seg11844 valid11844

theorem f11845 : PackedForcing.Closed 16 s11845 :=
  checked [⟨s11844,f11844⟩] seg11845 valid11845

theorem f11846 : PackedForcing.Closed 16 s11846 :=
  checked [⟨s11845,f11845⟩] seg11846 valid11846

theorem f11847 : PackedForcing.Closed 16 s11847 :=
  checked [] seg11847 valid11847

theorem f11848 : PackedForcing.Closed 16 s11848 :=
  checked [⟨s11847,f11847⟩] seg11848 valid11848

theorem f11849 : PackedForcing.Closed 16 s11849 :=
  checked [⟨s11846,f11846⟩,⟨s11848,f11848⟩] seg11849 valid11849

theorem f11850 : PackedForcing.Closed 16 s11850 :=
  checked [⟨s11843,f11843⟩,⟨s11849,f11849⟩] seg11850 valid11850

theorem f11851 : PackedForcing.Closed 16 s11851 :=
  checked [⟨s11843,f11843⟩,⟨s11850,f11850⟩] seg11851 valid11851

theorem f11852 : PackedForcing.Closed 16 s11852 :=
  checked [⟨s11851,f11851⟩] seg11852 valid11852

theorem f11853 : PackedForcing.Closed 16 s11853 :=
  checked [⟨s11852,f11852⟩] seg11853 valid11853

theorem f11854 : PackedForcing.Closed 16 s11854 :=
  checked [] seg11854 valid11854

theorem f11855 : PackedForcing.Closed 16 s11855 :=
  checked [⟨s11854,f11854⟩] seg11855 valid11855

theorem f11856 : PackedForcing.Closed 16 s11856 :=
  checked [⟨s11855,f11855⟩] seg11856 valid11856

theorem f11857 : PackedForcing.Closed 16 s11857 :=
  checked [⟨s11856,f11856⟩] seg11857 valid11857

theorem f11858 : PackedForcing.Closed 16 s11858 :=
  checked [] seg11858 valid11858

theorem f11859 : PackedForcing.Closed 16 s11859 :=
  checked [⟨s11858,f11858⟩] seg11859 valid11859

theorem f11860 : PackedForcing.Closed 16 s11860 :=
  checked [⟨s11859,f11859⟩] seg11860 valid11860

theorem f11861 : PackedForcing.Closed 16 s11861 :=
  checked [] seg11861 valid11861

theorem f11862 : PackedForcing.Closed 16 s11862 :=
  checked [⟨s11861,f11861⟩] seg11862 valid11862

theorem f11863 : PackedForcing.Closed 16 s11863 :=
  checked [⟨s11860,f11860⟩,⟨s11862,f11862⟩] seg11863 valid11863

theorem f11864 : PackedForcing.Closed 16 s11864 :=
  checked [⟨s11857,f11857⟩,⟨s11863,f11863⟩] seg11864 valid11864

theorem f11865 : PackedForcing.Closed 16 s11865 :=
  checked [⟨s11857,f11857⟩,⟨s11864,f11864⟩] seg11865 valid11865

theorem f11866 : PackedForcing.Closed 16 s11866 :=
  checked [⟨s11853,f11853⟩,⟨s11857,f11857⟩,⟨s11865,f11865⟩] seg11866 valid11866

theorem f11867 : PackedForcing.Closed 16 s11867 :=
  checked [⟨s11853,f11853⟩,⟨s11866,f11866⟩] seg11867 valid11867

theorem f11868 : PackedForcing.Closed 16 s11868 :=
  checked [⟨s11839,f11839⟩,⟨s11867,f11867⟩] seg11868 valid11868

theorem f11869 : PackedForcing.Closed 16 s11869 :=
  checked [⟨s11766,f11766⟩,⟨s11868,f11868⟩] seg11869 valid11869

theorem f11870 : PackedForcing.Closed 16 s11870 :=
  checked [] seg11870 valid11870

theorem f11871 : PackedForcing.Closed 16 s11871 :=
  checked [⟨s11870,f11870⟩] seg11871 valid11871

theorem f11872 : PackedForcing.Closed 16 s11872 :=
  checked [⟨s11871,f11871⟩] seg11872 valid11872

theorem f11873 : PackedForcing.Closed 16 s11873 :=
  checked [⟨s11872,f11872⟩] seg11873 valid11873

theorem f11874 : PackedForcing.Closed 16 s11874 :=
  checked [] seg11874 valid11874

theorem f11875 : PackedForcing.Closed 16 s11875 :=
  checked [⟨s11874,f11874⟩] seg11875 valid11875

theorem f11876 : PackedForcing.Closed 16 s11876 :=
  checked [⟨s11875,f11875⟩] seg11876 valid11876

theorem f11877 : PackedForcing.Closed 16 s11877 :=
  checked [⟨s11876,f11876⟩] seg11877 valid11877

theorem f11878 : PackedForcing.Closed 16 s11878 :=
  checked [] seg11878 valid11878

theorem f11879 : PackedForcing.Closed 16 s11879 :=
  checked [⟨s11878,f11878⟩] seg11879 valid11879

theorem f11880 : PackedForcing.Closed 16 s11880 :=
  checked [⟨s11879,f11879⟩] seg11880 valid11880

theorem f11881 : PackedForcing.Closed 16 s11881 :=
  checked [] seg11881 valid11881

end ErdosGyarfas.Rows.K16
