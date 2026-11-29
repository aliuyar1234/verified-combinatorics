import ErdosGyarfas.Rows.K15Data91
import ErdosGyarfas.Rows.K15Proof90

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f19661 : RowForcing.Closed 15 s19661 :=
  checked [⟨s19660,f19660⟩] seg19661 valid19661

theorem f19662 : RowForcing.Closed 15 s19662 :=
  checked [⟨s19555,f19555⟩] seg19662 valid19662

theorem f19663 : RowForcing.Closed 15 s19663 :=
  checked [⟨s19662,f19662⟩,⟨s19555,f19555⟩] seg19663 valid19663

theorem f19664 : RowForcing.Closed 15 s19664 :=
  checked [⟨s19661,f19661⟩,⟨s19663,f19663⟩] seg19664 valid19664

theorem f19665 : RowForcing.Closed 15 s19665 :=
  checked [⟨s19664,f19664⟩] seg19665 valid19665

theorem f19666 : RowForcing.Closed 15 s19666 :=
  checked [⟨s19665,f19665⟩,⟨s19555,f19555⟩] seg19666 valid19666

theorem f19667 : RowForcing.Closed 15 s19667 :=
  checked [⟨s19538,f19538⟩,⟨s19666,f19666⟩,⟨s19555,f19555⟩] seg19667 valid19667

theorem f19668 : RowForcing.Closed 15 s19668 :=
  checked [⟨s19667,f19667⟩,⟨s19555,f19555⟩] seg19668 valid19668

theorem f19669 : RowForcing.Closed 15 s19669 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19667,f19667⟩,⟨s19668,f19668⟩] seg19669 valid19669

theorem f19670 : RowForcing.Closed 15 s19670 :=
  checked [⟨s19658,f19658⟩,⟨s19669,f19669⟩] seg19670 valid19670

theorem f19671 : RowForcing.Closed 15 s19671 :=
  checked [⟨s19670,f19670⟩] seg19671 valid19671

theorem f19672 : RowForcing.Closed 15 s19672 :=
  checked [⟨s19555,f19555⟩] seg19672 valid19672

theorem f19673 : RowForcing.Closed 15 s19673 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19672,f19672⟩] seg19673 valid19673

theorem f19674 : RowForcing.Closed 15 s19674 :=
  checked [⟨s19673,f19673⟩] seg19674 valid19674

theorem f19675 : RowForcing.Closed 15 s19675 :=
  checked [⟨s19555,f19555⟩] seg19675 valid19675

theorem f19676 : RowForcing.Closed 15 s19676 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19675,f19675⟩] seg19676 valid19676

theorem f19677 : RowForcing.Closed 15 s19677 :=
  checked [⟨s19674,f19674⟩,⟨s19676,f19676⟩] seg19677 valid19677

theorem f19678 : RowForcing.Closed 15 s19678 :=
  checked [⟨s19671,f19671⟩,⟨s19538,f19538⟩,⟨s19677,f19677⟩] seg19678 valid19678

theorem f19679 : RowForcing.Closed 15 s19679 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19678,f19678⟩] seg19679 valid19679

theorem f19680 : RowForcing.Closed 15 s19680 :=
  checked [⟨s19679,f19679⟩,⟨s19555,f19555⟩] seg19680 valid19680

theorem f19681 : RowForcing.Closed 15 s19681 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19680,f19680⟩] seg19681 valid19681

theorem f19682 : RowForcing.Closed 15 s19682 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19680,f19680⟩,⟨s19681,f19681⟩] seg19682 valid19682

theorem f19683 : RowForcing.Closed 15 s19683 :=
  checked [⟨s19555,f19555⟩,⟨s19536,f19536⟩,⟨s19674,f19674⟩,⟨s19682,f19682⟩] seg19683 valid19683

theorem f19684 : RowForcing.Closed 15 s19684 :=
  checked [⟨s19671,f19671⟩,⟨s19683,f19683⟩] seg19684 valid19684

theorem f19685 : RowForcing.Closed 15 s19685 :=
  checked [⟨s19684,f19684⟩] seg19685 valid19685

theorem f19686 : RowForcing.Closed 15 s19686 :=
  checked [⟨s19555,f19555⟩] seg19686 valid19686

theorem f19687 : RowForcing.Closed 15 s19687 :=
  checked [⟨s19686,f19686⟩,⟨s19555,f19555⟩] seg19687 valid19687

theorem f19688 : RowForcing.Closed 15 s19688 :=
  checked [⟨s19685,f19685⟩,⟨s19687,f19687⟩] seg19688 valid19688

theorem f19689 : RowForcing.Closed 15 s19689 :=
  checked [⟨s19555,f19555⟩] seg19689 valid19689

theorem f19690 : RowForcing.Closed 15 s19690 :=
  checked [⟨s19538,f19538⟩,⟨s19536,f19536⟩,⟨s19689,f19689⟩,⟨s19555,f19555⟩] seg19690 valid19690

theorem f19691 : RowForcing.Closed 15 s19691 :=
  checked [⟨s19538,f19538⟩,⟨s19688,f19688⟩,⟨s19690,f19690⟩] seg19691 valid19691

theorem f19692 : RowForcing.Closed 15 s19692 :=
  checked [⟨s19555,f19555⟩] seg19692 valid19692

theorem f19693 : RowForcing.Closed 15 s19693 :=
  checked [⟨s19555,f19555⟩,⟨s19692,f19692⟩] seg19693 valid19693

theorem f19694 : RowForcing.Closed 15 s19694 :=
  checked [⟨s19691,f19691⟩,⟨s19538,f19538⟩,⟨s19693,f19693⟩] seg19694 valid19694

theorem f19695 : RowForcing.Closed 15 s19695 :=
  checked [⟨s19555,f19555⟩] seg19695 valid19695

theorem f19696 : RowForcing.Closed 15 s19696 :=
  checked [⟨s19538,f19538⟩,⟨s19536,f19536⟩,⟨s19695,f19695⟩,⟨s19555,f19555⟩] seg19696 valid19696

theorem f19697 : RowForcing.Closed 15 s19697 :=
  checked [⟨s19694,f19694⟩,⟨s19696,f19696⟩] seg19697 valid19697

theorem f19698 : RowForcing.Closed 15 s19698 :=
  checked [⟨s19655,f19655⟩,⟨s19538,f19538⟩,⟨s19697,f19697⟩] seg19698 valid19698

theorem f19699 : RowForcing.Closed 15 s19699 :=
  checked [⟨s19698,f19698⟩,⟨s19555,f19555⟩] seg19699 valid19699

theorem f19700 : RowForcing.Closed 15 s19700 :=
  checked [⟨s19538,f19538⟩,⟨s19699,f19699⟩,⟨s19555,f19555⟩] seg19700 valid19700

theorem f19701 : RowForcing.Closed 15 s19701 :=
  checked [⟨s19700,f19700⟩,⟨s19555,f19555⟩] seg19701 valid19701

theorem f19702 : RowForcing.Closed 15 s19702 :=
  checked [⟨s19538,f19538⟩,⟨s19536,f19536⟩,⟨s19700,f19700⟩,⟨s19701,f19701⟩,⟨s19555,f19555⟩] seg19702 valid19702

theorem f19703 : RowForcing.Closed 15 s19703 :=
  checked [⟨s19691,f19691⟩,⟨s19538,f19538⟩,⟨s19694,f19694⟩,⟨s19702,f19702⟩] seg19703 valid19703

theorem f19704 : RowForcing.Closed 15 s19704 :=
  checked [⟨s19639,f19639⟩,⟨s19536,f19536⟩,⟨s19655,f19655⟩,⟨s19703,f19703⟩] seg19704 valid19704

theorem f19705 : RowForcing.Closed 15 s19705 :=
  checked [⟨s19704,f19704⟩] seg19705 valid19705

theorem f19706 : RowForcing.Closed 15 s19706 :=
  checked [⟨s19555,f19555⟩] seg19706 valid19706

theorem f19707 : RowForcing.Closed 15 s19707 :=
  checked [⟨s19706,f19706⟩,⟨s19555,f19555⟩] seg19707 valid19707

theorem f19708 : RowForcing.Closed 15 s19708 :=
  checked [⟨s19707,f19707⟩] seg19708 valid19708

theorem f19709 : RowForcing.Closed 15 s19709 :=
  checked [⟨s19555,f19555⟩] seg19709 valid19709

theorem f19710 : RowForcing.Closed 15 s19710 :=
  checked [⟨s19709,f19709⟩,⟨s19555,f19555⟩] seg19710 valid19710

theorem f19711 : RowForcing.Closed 15 s19711 :=
  checked [⟨s19705,f19705⟩,⟨s19708,f19708⟩,⟨s19710,f19710⟩] seg19711 valid19711

theorem f19712 : RowForcing.Closed 15 s19712 :=
  checked [⟨s19555,f19555⟩] seg19712 valid19712

theorem f19713 : RowForcing.Closed 15 s19713 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s19712,f19712⟩] seg19713 valid19713

theorem f19714 : RowForcing.Closed 15 s19714 :=
  checked [⟨s19713,f19713⟩] seg19714 valid19714

theorem f19715 : RowForcing.Closed 15 s19715 :=
  checked [⟨s19555,f19555⟩] seg19715 valid19715

theorem f19716 : RowForcing.Closed 15 s19716 :=
  checked [⟨s19715,f19715⟩,⟨s19555,f19555⟩] seg19716 valid19716

theorem f19717 : RowForcing.Closed 15 s19717 :=
  checked [⟨s19716,f19716⟩] seg19717 valid19717

theorem f19718 : RowForcing.Closed 15 s19718 :=
  checked [⟨s19555,f19555⟩] seg19718 valid19718

theorem f19719 : RowForcing.Closed 15 s19719 :=
  checked [⟨s19538,f19538⟩,⟨s19536,f19536⟩,⟨s19718,f19718⟩,⟨s19555,f19555⟩] seg19719 valid19719

theorem f19720 : RowForcing.Closed 15 s19720 :=
  checked [⟨s19717,f19717⟩,⟨s19719,f19719⟩] seg19720 valid19720

theorem f19721 : RowForcing.Closed 15 s19721 :=
  checked [⟨s19720,f19720⟩] seg19721 valid19721

theorem f19722 : RowForcing.Closed 15 s19722 :=
  checked [⟨s19721,f19721⟩,⟨s19555,f19555⟩] seg19722 valid19722

theorem f19723 : RowForcing.Closed 15 s19723 :=
  checked [⟨s19538,f19538⟩,⟨s19722,f19722⟩,⟨s19555,f19555⟩] seg19723 valid19723

theorem f19724 : RowForcing.Closed 15 s19724 :=
  checked [⟨s19723,f19723⟩,⟨s19555,f19555⟩] seg19724 valid19724

theorem f19725 : RowForcing.Closed 15 s19725 :=
  checked [⟨s19723,f19723⟩,⟨s19538,f19538⟩,⟨s19724,f19724⟩,⟨s19555,f19555⟩] seg19725 valid19725

theorem f19726 : RowForcing.Closed 15 s19726 :=
  checked [⟨s19538,f19538⟩,⟨s19714,f19714⟩,⟨s19725,f19725⟩] seg19726 valid19726

theorem f19727 : RowForcing.Closed 15 s19727 :=
  checked [⟨s19726,f19726⟩] seg19727 valid19727

theorem f19728 : RowForcing.Closed 15 s19728 :=
  checked [⟨s19555,f19555⟩] seg19728 valid19728

theorem f19729 : RowForcing.Closed 15 s19729 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s19728,f19728⟩] seg19729 valid19729

theorem f19730 : RowForcing.Closed 15 s19730 :=
  checked [⟨s19729,f19729⟩] seg19730 valid19730

theorem f19731 : RowForcing.Closed 15 s19731 :=
  checked [⟨s19555,f19555⟩] seg19731 valid19731

theorem f19732 : RowForcing.Closed 15 s19732 :=
  checked [⟨s19731,f19731⟩,⟨s19555,f19555⟩] seg19732 valid19732

theorem f19733 : RowForcing.Closed 15 s19733 :=
  checked [⟨s19732,f19732⟩] seg19733 valid19733

theorem f19734 : RowForcing.Closed 15 s19734 :=
  checked [⟨s19555,f19555⟩] seg19734 valid19734

theorem f19735 : RowForcing.Closed 15 s19735 :=
  checked [⟨s19734,f19734⟩,⟨s19555,f19555⟩] seg19735 valid19735

theorem f19736 : RowForcing.Closed 15 s19736 :=
  checked [⟨s19733,f19733⟩,⟨s19735,f19735⟩] seg19736 valid19736

theorem f19737 : RowForcing.Closed 15 s19737 :=
  checked [⟨s19736,f19736⟩] seg19737 valid19737

theorem f19738 : RowForcing.Closed 15 s19738 :=
  checked [⟨s19737,f19737⟩,⟨s19555,f19555⟩] seg19738 valid19738

theorem f19739 : RowForcing.Closed 15 s19739 :=
  checked [⟨s19538,f19538⟩,⟨s19738,f19738⟩,⟨s19555,f19555⟩] seg19739 valid19739

theorem f19740 : RowForcing.Closed 15 s19740 :=
  checked [⟨s19739,f19739⟩,⟨s19555,f19555⟩] seg19740 valid19740

theorem f19741 : RowForcing.Closed 15 s19741 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19739,f19739⟩,⟨s19740,f19740⟩] seg19741 valid19741

theorem f19742 : RowForcing.Closed 15 s19742 :=
  checked [⟨s19730,f19730⟩,⟨s19741,f19741⟩] seg19742 valid19742

theorem f19743 : RowForcing.Closed 15 s19743 :=
  checked [⟨s19742,f19742⟩] seg19743 valid19743

theorem f19744 : RowForcing.Closed 15 s19744 :=
  checked [⟨s19555,f19555⟩] seg19744 valid19744

theorem f19745 : RowForcing.Closed 15 s19745 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19744,f19744⟩] seg19745 valid19745

theorem f19746 : RowForcing.Closed 15 s19746 :=
  checked [⟨s19745,f19745⟩] seg19746 valid19746

theorem f19747 : RowForcing.Closed 15 s19747 :=
  checked [⟨s19555,f19555⟩] seg19747 valid19747

theorem f19748 : RowForcing.Closed 15 s19748 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19747,f19747⟩] seg19748 valid19748

theorem f19749 : RowForcing.Closed 15 s19749 :=
  checked [⟨s19746,f19746⟩,⟨s19748,f19748⟩] seg19749 valid19749

theorem f19750 : RowForcing.Closed 15 s19750 :=
  checked [⟨s19743,f19743⟩,⟨s19538,f19538⟩,⟨s19749,f19749⟩] seg19750 valid19750

theorem f19751 : RowForcing.Closed 15 s19751 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19750,f19750⟩] seg19751 valid19751

theorem f19752 : RowForcing.Closed 15 s19752 :=
  checked [⟨s19751,f19751⟩,⟨s19555,f19555⟩] seg19752 valid19752

theorem f19753 : RowForcing.Closed 15 s19753 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19752,f19752⟩] seg19753 valid19753

theorem f19754 : RowForcing.Closed 15 s19754 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19752,f19752⟩,⟨s19753,f19753⟩] seg19754 valid19754

theorem f19755 : RowForcing.Closed 15 s19755 :=
  checked [⟨s19746,f19746⟩,⟨s19754,f19754⟩] seg19755 valid19755

theorem f19756 : RowForcing.Closed 15 s19756 :=
  checked [⟨s19743,f19743⟩,⟨s19755,f19755⟩] seg19756 valid19756

theorem f19757 : RowForcing.Closed 15 s19757 :=
  checked [⟨s19756,f19756⟩] seg19757 valid19757

theorem f19758 : RowForcing.Closed 15 s19758 :=
  checked [⟨s19555,f19555⟩] seg19758 valid19758

theorem f19759 : RowForcing.Closed 15 s19759 :=
  checked [⟨s19758,f19758⟩,⟨s19555,f19555⟩] seg19759 valid19759

theorem f19760 : RowForcing.Closed 15 s19760 :=
  checked [⟨s19757,f19757⟩,⟨s19759,f19759⟩] seg19760 valid19760

theorem f19761 : RowForcing.Closed 15 s19761 :=
  checked [⟨s19555,f19555⟩] seg19761 valid19761

theorem f19762 : RowForcing.Closed 15 s19762 :=
  checked [⟨s19538,f19538⟩,⟨s19536,f19536⟩,⟨s19761,f19761⟩,⟨s19555,f19555⟩] seg19762 valid19762

theorem f19763 : RowForcing.Closed 15 s19763 :=
  checked [⟨s19538,f19538⟩,⟨s19760,f19760⟩,⟨s19762,f19762⟩] seg19763 valid19763

theorem f19764 : RowForcing.Closed 15 s19764 :=
  checked [⟨s19555,f19555⟩] seg19764 valid19764

theorem f19765 : RowForcing.Closed 15 s19765 :=
  checked [⟨s19555,f19555⟩,⟨s19764,f19764⟩] seg19765 valid19765

theorem f19766 : RowForcing.Closed 15 s19766 :=
  checked [⟨s19763,f19763⟩,⟨s19538,f19538⟩,⟨s19765,f19765⟩] seg19766 valid19766

theorem f19767 : RowForcing.Closed 15 s19767 :=
  checked [⟨s19555,f19555⟩] seg19767 valid19767

theorem f19768 : RowForcing.Closed 15 s19768 :=
  checked [⟨s19538,f19538⟩,⟨s19536,f19536⟩,⟨s19767,f19767⟩,⟨s19555,f19555⟩] seg19768 valid19768

theorem f19769 : RowForcing.Closed 15 s19769 :=
  checked [⟨s19766,f19766⟩,⟨s19768,f19768⟩] seg19769 valid19769

theorem f19770 : RowForcing.Closed 15 s19770 :=
  checked [⟨s19727,f19727⟩,⟨s19538,f19538⟩,⟨s19769,f19769⟩] seg19770 valid19770

theorem f19771 : RowForcing.Closed 15 s19771 :=
  checked [⟨s19770,f19770⟩,⟨s19555,f19555⟩] seg19771 valid19771

theorem f19772 : RowForcing.Closed 15 s19772 :=
  checked [⟨s19538,f19538⟩,⟨s19771,f19771⟩,⟨s19555,f19555⟩] seg19772 valid19772

theorem f19773 : RowForcing.Closed 15 s19773 :=
  checked [⟨s19772,f19772⟩,⟨s19555,f19555⟩] seg19773 valid19773

theorem f19774 : RowForcing.Closed 15 s19774 :=
  checked [⟨s19538,f19538⟩,⟨s19536,f19536⟩,⟨s19772,f19772⟩,⟨s19773,f19773⟩,⟨s19555,f19555⟩] seg19774 valid19774

theorem f19775 : RowForcing.Closed 15 s19775 :=
  checked [⟨s19536,f19536⟩,⟨s19538,f19538⟩,⟨s19763,f19763⟩,⟨s19766,f19766⟩,⟨s19774,f19774⟩] seg19775 valid19775

theorem f19776 : RowForcing.Closed 15 s19776 :=
  checked [⟨s19727,f19727⟩,⟨s19775,f19775⟩] seg19776 valid19776

theorem f19777 : RowForcing.Closed 15 s19777 :=
  checked [⟨s19776,f19776⟩] seg19777 valid19777

theorem f19778 : RowForcing.Closed 15 s19778 :=
  checked [⟨s19555,f19555⟩] seg19778 valid19778

theorem f19779 : RowForcing.Closed 15 s19779 :=
  checked [⟨s19555,f19555⟩,⟨s19778,f19778⟩] seg19779 valid19779

theorem f19780 : RowForcing.Closed 15 s19780 :=
  checked [⟨s19779,f19779⟩] seg19780 valid19780

theorem f19781 : RowForcing.Closed 15 s19781 :=
  checked [⟨s19555,f19555⟩] seg19781 valid19781

theorem f19782 : RowForcing.Closed 15 s19782 :=
  checked [⟨s19538,f19538⟩,⟨s19781,f19781⟩,⟨s19555,f19555⟩] seg19782 valid19782

theorem f19783 : RowForcing.Closed 15 s19783 :=
  checked [⟨s19780,f19780⟩,⟨s19782,f19782⟩] seg19783 valid19783

theorem f19784 : RowForcing.Closed 15 s19784 :=
  checked [⟨s19555,f19555⟩] seg19784 valid19784

theorem f19785 : RowForcing.Closed 15 s19785 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s19784,f19784⟩] seg19785 valid19785

theorem f19786 : RowForcing.Closed 15 s19786 :=
  checked [⟨s19538,f19538⟩,⟨s19785,f19785⟩] seg19786 valid19786

theorem f19787 : RowForcing.Closed 15 s19787 :=
  checked [⟨s19555,f19555⟩] seg19787 valid19787

theorem f19788 : RowForcing.Closed 15 s19788 :=
  checked [⟨s19538,f19538⟩,⟨s19787,f19787⟩,⟨s19555,f19555⟩] seg19788 valid19788

theorem f19789 : RowForcing.Closed 15 s19789 :=
  checked [⟨s19788,f19788⟩] seg19789 valid19789

theorem f19790 : RowForcing.Closed 15 s19790 :=
  checked [⟨s19555,f19555⟩] seg19790 valid19790

theorem f19791 : RowForcing.Closed 15 s19791 :=
  checked [⟨s19538,f19538⟩,⟨s19790,f19790⟩,⟨s19555,f19555⟩] seg19791 valid19791

theorem f19792 : RowForcing.Closed 15 s19792 :=
  checked [⟨s19789,f19789⟩,⟨s19791,f19791⟩] seg19792 valid19792

theorem f19793 : RowForcing.Closed 15 s19793 :=
  checked [⟨s19792,f19792⟩] seg19793 valid19793

theorem f19794 : RowForcing.Closed 15 s19794 :=
  checked [⟨s19793,f19793⟩,⟨s19555,f19555⟩] seg19794 valid19794

theorem f19795 : RowForcing.Closed 15 s19795 :=
  checked [⟨s19538,f19538⟩,⟨s19794,f19794⟩,⟨s19555,f19555⟩] seg19795 valid19795

theorem f19796 : RowForcing.Closed 15 s19796 :=
  checked [⟨s19795,f19795⟩,⟨s19555,f19555⟩] seg19796 valid19796

theorem f19797 : RowForcing.Closed 15 s19797 :=
  checked [⟨s19538,f19538⟩,⟨s19795,f19795⟩,⟨s19796,f19796⟩,⟨s19555,f19555⟩] seg19797 valid19797

theorem f19798 : RowForcing.Closed 15 s19798 :=
  checked [⟨s19783,f19783⟩,⟨s19538,f19538⟩,⟨s19786,f19786⟩,⟨s19797,f19797⟩] seg19798 valid19798

theorem f19799 : RowForcing.Closed 15 s19799 :=
  checked [⟨s19798,f19798⟩] seg19799 valid19799

theorem f19800 : RowForcing.Closed 15 s19800 :=
  checked [⟨s19799,f19799⟩,⟨s19555,f19555⟩] seg19800 valid19800

theorem f19801 : RowForcing.Closed 15 s19801 :=
  checked [⟨s19800,f19800⟩] seg19801 valid19801

theorem f19802 : RowForcing.Closed 15 s19802 :=
  checked [⟨s19555,f19555⟩,⟨s19799,f19799⟩] seg19802 valid19802

theorem f19803 : RowForcing.Closed 15 s19803 :=
  checked [⟨s19802,f19802⟩] seg19803 valid19803

theorem f19804 : RowForcing.Closed 15 s19804 :=
  checked [⟨s19555,f19555⟩] seg19804 valid19804

theorem f19805 : RowForcing.Closed 15 s19805 :=
  checked [⟨s19804,f19804⟩,⟨s19555,f19555⟩] seg19805 valid19805

theorem f19806 : RowForcing.Closed 15 s19806 :=
  checked [⟨s19801,f19801⟩,⟨s19803,f19803⟩,⟨s19805,f19805⟩] seg19806 valid19806

theorem f19807 : RowForcing.Closed 15 s19807 :=
  checked [⟨s19555,f19555⟩] seg19807 valid19807

theorem f19808 : RowForcing.Closed 15 s19808 :=
  checked [⟨s19555,f19555⟩,⟨s19807,f19807⟩] seg19808 valid19808

theorem f19809 : RowForcing.Closed 15 s19809 :=
  checked [⟨s19808,f19808⟩] seg19809 valid19809

theorem f19810 : RowForcing.Closed 15 s19810 :=
  checked [⟨s19555,f19555⟩] seg19810 valid19810

theorem f19811 : RowForcing.Closed 15 s19811 :=
  checked [⟨s19536,f19536⟩,⟨s19555,f19555⟩,⟨s19810,f19810⟩] seg19811 valid19811

theorem f19812 : RowForcing.Closed 15 s19812 :=
  checked [⟨s19806,f19806⟩,⟨s19536,f19536⟩,⟨s19811,f19811⟩] seg19812 valid19812

theorem f19813 : RowForcing.Closed 15 s19813 :=
  checked [⟨s19555,f19555⟩] seg19813 valid19813

theorem f19814 : RowForcing.Closed 15 s19814 :=
  checked [⟨s19555,f19555⟩,⟨s19813,f19813⟩] seg19814 valid19814

theorem f19815 : RowForcing.Closed 15 s19815 :=
  checked [⟨s19812,f19812⟩,⟨s19814,f19814⟩] seg19815 valid19815

theorem f19816 : RowForcing.Closed 15 s19816 :=
  checked [⟨s19555,f19555⟩] seg19816 valid19816

theorem f19817 : RowForcing.Closed 15 s19817 :=
  checked [⟨s19536,f19536⟩,⟨s19555,f19555⟩,⟨s19816,f19816⟩] seg19817 valid19817

theorem f19818 : RowForcing.Closed 15 s19818 :=
  checked [⟨s19809,f19809⟩,⟨s19812,f19812⟩,⟨s19536,f19536⟩,⟨s19815,f19815⟩,⟨s19817,f19817⟩] seg19818 valid19818

theorem f19819 : RowForcing.Closed 15 s19819 :=
  checked [⟨s19799,f19799⟩,⟨s19806,f19806⟩,⟨s19818,f19818⟩] seg19819 valid19819

theorem f19820 : RowForcing.Closed 15 s19820 :=
  checked [⟨s19555,f19555⟩] seg19820 valid19820

theorem f19821 : RowForcing.Closed 15 s19821 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19820,f19820⟩] seg19821 valid19821

theorem f19822 : RowForcing.Closed 15 s19822 :=
  checked [⟨s19821,f19821⟩] seg19822 valid19822

theorem f19823 : RowForcing.Closed 15 s19823 :=
  checked [⟨s19555,f19555⟩] seg19823 valid19823

theorem f19824 : RowForcing.Closed 15 s19824 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19823,f19823⟩] seg19824 valid19824

theorem f19825 : RowForcing.Closed 15 s19825 :=
  checked [⟨s19822,f19822⟩,⟨s19824,f19824⟩] seg19825 valid19825

theorem f19826 : RowForcing.Closed 15 s19826 :=
  checked [⟨s19799,f19799⟩,⟨s19538,f19538⟩,⟨s19825,f19825⟩] seg19826 valid19826

theorem f19827 : RowForcing.Closed 15 s19827 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19826,f19826⟩] seg19827 valid19827

theorem f19828 : RowForcing.Closed 15 s19828 :=
  checked [⟨s19827,f19827⟩,⟨s19555,f19555⟩] seg19828 valid19828

theorem f19829 : RowForcing.Closed 15 s19829 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19828,f19828⟩] seg19829 valid19829

theorem f19830 : RowForcing.Closed 15 s19830 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19828,f19828⟩,⟨s19829,f19829⟩] seg19830 valid19830

theorem f19831 : RowForcing.Closed 15 s19831 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s19822,f19822⟩,⟨s19830,f19830⟩] seg19831 valid19831

theorem f19832 : RowForcing.Closed 15 s19832 :=
  checked [⟨s19799,f19799⟩,⟨s19831,f19831⟩] seg19832 valid19832

theorem f19833 : RowForcing.Closed 15 s19833 :=
  checked [⟨s19777,f19777⟩,⟨s19538,f19538⟩,⟨s19832,f19832⟩] seg19833 valid19833

theorem f19834 : RowForcing.Closed 15 s19834 :=
  checked [⟨s19555,f19555⟩] seg19834 valid19834

theorem f19835 : RowForcing.Closed 15 s19835 :=
  checked [⟨s19538,f19538⟩,⟨s19834,f19834⟩,⟨s19555,f19555⟩] seg19835 valid19835

theorem f19836 : RowForcing.Closed 15 s19836 :=
  checked [⟨s19819,f19819⟩,⟨s19555,f19555⟩,⟨s19833,f19833⟩,⟨s19835,f19835⟩] seg19836 valid19836

theorem f19837 : RowForcing.Closed 15 s19837 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩] seg19837 valid19837

theorem f19838 : RowForcing.Closed 15 s19838 :=
  checked [⟨s19536,f19536⟩,⟨s19538,f19538⟩,⟨s19837,f19837⟩,⟨s19555,f19555⟩] seg19838 valid19838

theorem f19839 : RowForcing.Closed 15 s19839 :=
  checked [⟨s19836,f19836⟩,⟨s19538,f19538⟩,⟨s19838,f19838⟩] seg19839 valid19839

theorem f19840 : RowForcing.Closed 15 s19840 :=
  checked [⟨s19555,f19555⟩] seg19840 valid19840

theorem f19841 : RowForcing.Closed 15 s19841 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s19840,f19840⟩] seg19841 valid19841

theorem f19842 : RowForcing.Closed 15 s19842 :=
  checked [⟨s19819,f19819⟩,⟨s19555,f19555⟩,⟨s19839,f19839⟩,⟨s19841,f19841⟩] seg19842 valid19842

theorem f19843 : RowForcing.Closed 15 s19843 :=
  checked [⟨s19555,f19555⟩] seg19843 valid19843

end ErdosGyarfas.Rows.K15
