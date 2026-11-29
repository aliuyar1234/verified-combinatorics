import ErdosGyarfas.Rows.K15Data54
import ErdosGyarfas.Rows.K15Proof53

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f11664 : RowForcing.Closed 15 s11664 :=
  checked [] seg11664 valid11664

theorem f11665 : RowForcing.Closed 15 s11665 :=
  checked [⟨s11664,f11664⟩] seg11665 valid11665

theorem f11666 : RowForcing.Closed 15 s11666 :=
  checked [⟨s11663,f11663⟩,⟨s11665,f11665⟩] seg11666 valid11666

theorem f11667 : RowForcing.Closed 15 s11667 :=
  checked [⟨s11666,f11666⟩] seg11667 valid11667

theorem f11668 : RowForcing.Closed 15 s11668 :=
  checked [] seg11668 valid11668

theorem f11669 : RowForcing.Closed 15 s11669 :=
  checked [] seg11669 valid11669

theorem f11670 : RowForcing.Closed 15 s11670 :=
  checked [⟨s11669,f11669⟩] seg11670 valid11670

theorem f11671 : RowForcing.Closed 15 s11671 :=
  checked [⟨s11667,f11667⟩,⟨s11668,f11668⟩,⟨s11670,f11670⟩] seg11671 valid11671

theorem f11672 : RowForcing.Closed 15 s11672 :=
  checked [⟨s11671,f11671⟩] seg11672 valid11672

theorem f11673 : RowForcing.Closed 15 s11673 :=
  checked [⟨s11672,f11672⟩] seg11673 valid11673

theorem f11674 : RowForcing.Closed 15 s11674 :=
  checked [] seg11674 valid11674

theorem f11675 : RowForcing.Closed 15 s11675 :=
  checked [⟨s11671,f11671⟩,⟨s11674,f11674⟩] seg11675 valid11675

theorem f11676 : RowForcing.Closed 15 s11676 :=
  checked [⟨s11671,f11671⟩,⟨s11673,f11673⟩,⟨s11675,f11675⟩] seg11676 valid11676

theorem f11677 : RowForcing.Closed 15 s11677 :=
  checked [] seg11677 valid11677

theorem f11678 : RowForcing.Closed 15 s11678 :=
  checked [] seg11678 valid11678

theorem f11679 : RowForcing.Closed 15 s11679 :=
  checked [⟨s11678,f11678⟩] seg11679 valid11679

theorem f11680 : RowForcing.Closed 15 s11680 :=
  checked [⟨s11671,f11671⟩,⟨s11679,f11679⟩] seg11680 valid11680

theorem f11681 : RowForcing.Closed 15 s11681 :=
  checked [⟨s11671,f11671⟩,⟨s11680,f11680⟩] seg11681 valid11681

theorem f11682 : RowForcing.Closed 15 s11682 :=
  checked [⟨s11571,f11571⟩,⟨s11681,f11681⟩] seg11682 valid11682

theorem f11683 : RowForcing.Closed 15 s11683 :=
  checked [⟨s11682,f11682⟩] seg11683 valid11683

theorem f11684 : RowForcing.Closed 15 s11684 :=
  checked [⟨s11571,f11571⟩,⟨s11683,f11683⟩] seg11684 valid11684

theorem f11685 : RowForcing.Closed 15 s11685 :=
  checked [⟨s11677,f11677⟩,⟨s11684,f11684⟩] seg11685 valid11685

theorem f11686 : RowForcing.Closed 15 s11686 :=
  checked [⟨s11676,f11676⟩,⟨s11685,f11685⟩] seg11686 valid11686

theorem f11687 : RowForcing.Closed 15 s11687 :=
  checked [⟨s11676,f11676⟩,⟨s11671,f11671⟩,⟨s11685,f11685⟩,⟨s11686,f11686⟩] seg11687 valid11687

theorem f11688 : RowForcing.Closed 15 s11688 :=
  checked [⟨s11676,f11676⟩,⟨s11671,f11671⟩,⟨s11687,f11687⟩] seg11688 valid11688

theorem f11689 : RowForcing.Closed 15 s11689 :=
  checked [⟨s11676,f11676⟩,⟨s11671,f11671⟩,⟨s11688,f11688⟩] seg11689 valid11689

theorem f11690 : RowForcing.Closed 15 s11690 :=
  checked [⟨s11571,f11571⟩,⟨s11671,f11671⟩,⟨s11689,f11689⟩] seg11690 valid11690

theorem f11691 : RowForcing.Closed 15 s11691 :=
  checked [⟨s11571,f11571⟩,⟨s11690,f11690⟩] seg11691 valid11691

theorem f11692 : RowForcing.Closed 15 s11692 :=
  checked [⟨s10344,f10344⟩,⟨s11691,f11691⟩] seg11692 valid11692

theorem f11693 : RowForcing.Closed 15 s11693 :=
  checked [⟨s11692,f11692⟩] seg11693 valid11693

theorem f11694 : RowForcing.Closed 15 s11694 :=
  checked [] seg11694 valid11694

theorem f11695 : RowForcing.Closed 15 s11695 :=
  checked [⟨s11693,f11693⟩,⟨s11694,f11694⟩] seg11695 valid11695

theorem f11696 : RowForcing.Closed 15 s11696 :=
  checked [] seg11696 valid11696

theorem f11697 : RowForcing.Closed 15 s11697 :=
  checked [⟨s11696,f11696⟩] seg11697 valid11697

theorem f11698 : RowForcing.Closed 15 s11698 :=
  checked [⟨s11697,f11697⟩] seg11698 valid11698

theorem f11699 : RowForcing.Closed 15 s11699 :=
  checked [⟨s11698,f11698⟩] seg11699 valid11699

theorem f11700 : RowForcing.Closed 15 s11700 :=
  checked [] seg11700 valid11700

theorem f11701 : RowForcing.Closed 15 s11701 :=
  checked [⟨s11700,f11700⟩] seg11701 valid11701

theorem f11702 : RowForcing.Closed 15 s11702 :=
  checked [⟨s11701,f11701⟩] seg11702 valid11702

theorem f11703 : RowForcing.Closed 15 s11703 :=
  checked [] seg11703 valid11703

theorem f11704 : RowForcing.Closed 15 s11704 :=
  checked [⟨s11703,f11703⟩] seg11704 valid11704

theorem f11705 : RowForcing.Closed 15 s11705 :=
  checked [⟨s11702,f11702⟩,⟨s11704,f11704⟩] seg11705 valid11705

theorem f11706 : RowForcing.Closed 15 s11706 :=
  checked [⟨s11705,f11705⟩] seg11706 valid11706

theorem f11707 : RowForcing.Closed 15 s11707 :=
  checked [⟨s11706,f11706⟩] seg11707 valid11707

theorem f11708 : RowForcing.Closed 15 s11708 :=
  checked [⟨s11707,f11707⟩] seg11708 valid11708

theorem f11709 : RowForcing.Closed 15 s11709 :=
  checked [⟨s11708,f11708⟩] seg11709 valid11709

theorem f11710 : RowForcing.Closed 15 s11710 :=
  checked [⟨s11709,f11709⟩] seg11710 valid11710

theorem f11711 : RowForcing.Closed 15 s11711 :=
  checked [⟨s11699,f11699⟩,⟨s11709,f11709⟩,⟨s11710,f11710⟩] seg11711 valid11711

theorem f11712 : RowForcing.Closed 15 s11712 :=
  checked [⟨s11699,f11699⟩,⟨s11711,f11711⟩] seg11712 valid11712

theorem f11713 : RowForcing.Closed 15 s11713 :=
  checked [⟨s11699,f11699⟩,⟨s11712,f11712⟩] seg11713 valid11713

theorem f11714 : RowForcing.Closed 15 s11714 :=
  checked [⟨s11699,f11699⟩,⟨s11713,f11713⟩] seg11714 valid11714

theorem f11715 : RowForcing.Closed 15 s11715 :=
  checked [⟨s11699,f11699⟩,⟨s11714,f11714⟩] seg11715 valid11715

theorem f11716 : RowForcing.Closed 15 s11716 :=
  checked [⟨s11699,f11699⟩,⟨s11715,f11715⟩] seg11716 valid11716

theorem f11717 : RowForcing.Closed 15 s11717 :=
  checked [⟨s11699,f11699⟩,⟨s11716,f11716⟩] seg11717 valid11717

theorem f11718 : RowForcing.Closed 15 s11718 :=
  checked [⟨s11699,f11699⟩,⟨s11717,f11717⟩] seg11718 valid11718

theorem f11719 : RowForcing.Closed 15 s11719 :=
  checked [⟨s11699,f11699⟩,⟨s11718,f11718⟩] seg11719 valid11719

theorem f11720 : RowForcing.Closed 15 s11720 :=
  checked [⟨s11719,f11719⟩] seg11720 valid11720

theorem f11721 : RowForcing.Closed 15 s11721 :=
  checked [⟨s11720,f11720⟩] seg11721 valid11721

theorem f11722 : RowForcing.Closed 15 s11722 :=
  checked [] seg11722 valid11722

theorem f11723 : RowForcing.Closed 15 s11723 :=
  checked [⟨s11722,f11722⟩] seg11723 valid11723

theorem f11724 : RowForcing.Closed 15 s11724 :=
  checked [⟨s11723,f11723⟩] seg11724 valid11724

theorem f11725 : RowForcing.Closed 15 s11725 :=
  checked [⟨s11724,f11724⟩] seg11725 valid11725

theorem f11726 : RowForcing.Closed 15 s11726 :=
  checked [] seg11726 valid11726

theorem f11727 : RowForcing.Closed 15 s11727 :=
  checked [⟨s11726,f11726⟩] seg11727 valid11727

theorem f11728 : RowForcing.Closed 15 s11728 :=
  checked [⟨s11727,f11727⟩] seg11728 valid11728

theorem f11729 : RowForcing.Closed 15 s11729 :=
  checked [⟨s11728,f11728⟩] seg11729 valid11729

theorem f11730 : RowForcing.Closed 15 s11730 :=
  checked [] seg11730 valid11730

theorem f11731 : RowForcing.Closed 15 s11731 :=
  checked [⟨s11730,f11730⟩] seg11731 valid11731

theorem f11732 : RowForcing.Closed 15 s11732 :=
  checked [⟨s11731,f11731⟩] seg11732 valid11732

theorem f11733 : RowForcing.Closed 15 s11733 :=
  checked [⟨s11732,f11732⟩] seg11733 valid11733

theorem f11734 : RowForcing.Closed 15 s11734 :=
  checked [] seg11734 valid11734

theorem f11735 : RowForcing.Closed 15 s11735 :=
  checked [⟨s11734,f11734⟩] seg11735 valid11735

theorem f11736 : RowForcing.Closed 15 s11736 :=
  checked [⟨s11735,f11735⟩] seg11736 valid11736

theorem f11737 : RowForcing.Closed 15 s11737 :=
  checked [] seg11737 valid11737

theorem f11738 : RowForcing.Closed 15 s11738 :=
  checked [⟨s11737,f11737⟩] seg11738 valid11738

theorem f11739 : RowForcing.Closed 15 s11739 :=
  checked [⟨s11736,f11736⟩,⟨s11738,f11738⟩] seg11739 valid11739

theorem f11740 : RowForcing.Closed 15 s11740 :=
  checked [⟨s11739,f11739⟩] seg11740 valid11740

theorem f11741 : RowForcing.Closed 15 s11741 :=
  checked [⟨s11740,f11740⟩] seg11741 valid11741

theorem f11742 : RowForcing.Closed 15 s11742 :=
  checked [⟨s11741,f11741⟩] seg11742 valid11742

theorem f11743 : RowForcing.Closed 15 s11743 :=
  checked [⟨s11742,f11742⟩] seg11743 valid11743

theorem f11744 : RowForcing.Closed 15 s11744 :=
  checked [⟨s11743,f11743⟩] seg11744 valid11744

theorem f11745 : RowForcing.Closed 15 s11745 :=
  checked [⟨s11729,f11729⟩,⟨s11743,f11743⟩,⟨s11744,f11744⟩] seg11745 valid11745

theorem f11746 : RowForcing.Closed 15 s11746 :=
  checked [⟨s11733,f11733⟩,⟨s11745,f11745⟩] seg11746 valid11746

theorem f11747 : RowForcing.Closed 15 s11747 :=
  checked [⟨s11733,f11733⟩,⟨s11746,f11746⟩] seg11747 valid11747

theorem f11748 : RowForcing.Closed 15 s11748 :=
  checked [⟨s11733,f11733⟩,⟨s11747,f11747⟩] seg11748 valid11748

theorem f11749 : RowForcing.Closed 15 s11749 :=
  checked [⟨s11733,f11733⟩,⟨s11748,f11748⟩] seg11749 valid11749

theorem f11750 : RowForcing.Closed 15 s11750 :=
  checked [⟨s11729,f11729⟩,⟨s11749,f11749⟩] seg11750 valid11750

theorem f11751 : RowForcing.Closed 15 s11751 :=
  checked [⟨s11729,f11729⟩,⟨s11750,f11750⟩] seg11751 valid11751

theorem f11752 : RowForcing.Closed 15 s11752 :=
  checked [⟨s11725,f11725⟩,⟨s11751,f11751⟩] seg11752 valid11752

theorem f11753 : RowForcing.Closed 15 s11753 :=
  checked [⟨s11725,f11725⟩,⟨s11752,f11752⟩] seg11753 valid11753

theorem f11754 : RowForcing.Closed 15 s11754 :=
  checked [⟨s11721,f11721⟩,⟨s11725,f11725⟩,⟨s11753,f11753⟩] seg11754 valid11754

theorem f11755 : RowForcing.Closed 15 s11755 :=
  checked [⟨s11721,f11721⟩,⟨s11754,f11754⟩] seg11755 valid11755

theorem f11756 : RowForcing.Closed 15 s11756 :=
  checked [⟨s11755,f11755⟩] seg11756 valid11756

theorem f11757 : RowForcing.Closed 15 s11757 :=
  checked [⟨s11756,f11756⟩] seg11757 valid11757

theorem f11758 : RowForcing.Closed 15 s11758 :=
  checked [] seg11758 valid11758

theorem f11759 : RowForcing.Closed 15 s11759 :=
  checked [⟨s11758,f11758⟩] seg11759 valid11759

theorem f11760 : RowForcing.Closed 15 s11760 :=
  checked [⟨s11759,f11759⟩] seg11760 valid11760

theorem f11761 : RowForcing.Closed 15 s11761 :=
  checked [⟨s11760,f11760⟩] seg11761 valid11761

theorem f11762 : RowForcing.Closed 15 s11762 :=
  checked [] seg11762 valid11762

theorem f11763 : RowForcing.Closed 15 s11763 :=
  checked [⟨s11762,f11762⟩] seg11763 valid11763

theorem f11764 : RowForcing.Closed 15 s11764 :=
  checked [⟨s11763,f11763⟩] seg11764 valid11764

theorem f11765 : RowForcing.Closed 15 s11765 :=
  checked [⟨s11764,f11764⟩] seg11765 valid11765

theorem f11766 : RowForcing.Closed 15 s11766 :=
  checked [] seg11766 valid11766

theorem f11767 : RowForcing.Closed 15 s11767 :=
  checked [⟨s11766,f11766⟩] seg11767 valid11767

theorem f11768 : RowForcing.Closed 15 s11768 :=
  checked [⟨s11767,f11767⟩] seg11768 valid11768

theorem f11769 : RowForcing.Closed 15 s11769 :=
  checked [] seg11769 valid11769

theorem f11770 : RowForcing.Closed 15 s11770 :=
  checked [⟨s11769,f11769⟩] seg11770 valid11770

theorem f11771 : RowForcing.Closed 15 s11771 :=
  checked [⟨s11768,f11768⟩,⟨s11770,f11770⟩] seg11771 valid11771

theorem f11772 : RowForcing.Closed 15 s11772 :=
  checked [⟨s11771,f11771⟩] seg11772 valid11772

theorem f11773 : RowForcing.Closed 15 s11773 :=
  checked [⟨s11772,f11772⟩] seg11773 valid11773

theorem f11774 : RowForcing.Closed 15 s11774 :=
  checked [⟨s11773,f11773⟩] seg11774 valid11774

theorem f11775 : RowForcing.Closed 15 s11775 :=
  checked [⟨s11774,f11774⟩] seg11775 valid11775

theorem f11776 : RowForcing.Closed 15 s11776 :=
  checked [⟨s11775,f11775⟩] seg11776 valid11776

theorem f11777 : RowForcing.Closed 15 s11777 :=
  checked [⟨s11765,f11765⟩,⟨s11775,f11775⟩,⟨s11776,f11776⟩] seg11777 valid11777

theorem f11778 : RowForcing.Closed 15 s11778 :=
  checked [⟨s11765,f11765⟩,⟨s11777,f11777⟩] seg11778 valid11778

theorem f11779 : RowForcing.Closed 15 s11779 :=
  checked [⟨s11765,f11765⟩,⟨s11778,f11778⟩] seg11779 valid11779

theorem f11780 : RowForcing.Closed 15 s11780 :=
  checked [⟨s11765,f11765⟩,⟨s11779,f11779⟩] seg11780 valid11780

theorem f11781 : RowForcing.Closed 15 s11781 :=
  checked [⟨s11765,f11765⟩,⟨s11780,f11780⟩] seg11781 valid11781

theorem f11782 : RowForcing.Closed 15 s11782 :=
  checked [⟨s11761,f11761⟩,⟨s11781,f11781⟩] seg11782 valid11782

theorem f11783 : RowForcing.Closed 15 s11783 :=
  checked [⟨s11761,f11761⟩,⟨s11782,f11782⟩] seg11783 valid11783

theorem f11784 : RowForcing.Closed 15 s11784 :=
  checked [⟨s11761,f11761⟩,⟨s11783,f11783⟩] seg11784 valid11784

theorem f11785 : RowForcing.Closed 15 s11785 :=
  checked [⟨s11761,f11761⟩,⟨s11784,f11784⟩] seg11785 valid11785

theorem f11786 : RowForcing.Closed 15 s11786 :=
  checked [⟨s11757,f11757⟩,⟨s11761,f11761⟩,⟨s11785,f11785⟩] seg11786 valid11786

theorem f11787 : RowForcing.Closed 15 s11787 :=
  checked [⟨s11757,f11757⟩,⟨s11761,f11761⟩,⟨s11786,f11786⟩] seg11787 valid11787

theorem f11788 : RowForcing.Closed 15 s11788 :=
  checked [⟨s11757,f11757⟩,⟨s11787,f11787⟩] seg11788 valid11788

theorem f11789 : RowForcing.Closed 15 s11789 :=
  checked [⟨s11757,f11757⟩,⟨s11788,f11788⟩] seg11789 valid11789

theorem f11790 : RowForcing.Closed 15 s11790 :=
  checked [⟨s11789,f11789⟩] seg11790 valid11790

theorem f11791 : RowForcing.Closed 15 s11791 :=
  checked [] seg11791 valid11791

theorem f11792 : RowForcing.Closed 15 s11792 :=
  checked [⟨s11791,f11791⟩] seg11792 valid11792

end ErdosGyarfas.Rows.K15
