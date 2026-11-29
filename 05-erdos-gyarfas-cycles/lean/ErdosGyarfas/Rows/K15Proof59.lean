import ErdosGyarfas.Rows.K15Data59
import ErdosGyarfas.Rows.K15Proof58

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f12663 : RowForcing.Closed 15 s12663 :=
  checked [] seg12663 valid12663

theorem f12664 : RowForcing.Closed 15 s12664 :=
  checked [⟨s12663,f12663⟩] seg12664 valid12664

theorem f12665 : RowForcing.Closed 15 s12665 :=
  checked [⟨s12664,f12664⟩] seg12665 valid12665

theorem f12666 : RowForcing.Closed 15 s12666 :=
  checked [⟨s12665,f12665⟩] seg12666 valid12666

theorem f12667 : RowForcing.Closed 15 s12667 :=
  checked [⟨s12666,f12666⟩,⟨s12662,f12662⟩,⟨s12476,f12476⟩] seg12667 valid12667

theorem f12668 : RowForcing.Closed 15 s12668 :=
  checked [] seg12668 valid12668

theorem f12669 : RowForcing.Closed 15 s12669 :=
  checked [⟨s12668,f12668⟩] seg12669 valid12669

theorem f12670 : RowForcing.Closed 15 s12670 :=
  checked [⟨s12669,f12669⟩] seg12670 valid12670

theorem f12671 : RowForcing.Closed 15 s12671 :=
  checked [] seg12671 valid12671

theorem f12672 : RowForcing.Closed 15 s12672 :=
  checked [⟨s12671,f12671⟩] seg12672 valid12672

theorem f12673 : RowForcing.Closed 15 s12673 :=
  checked [⟨s12672,f12672⟩] seg12673 valid12673

theorem f12674 : RowForcing.Closed 15 s12674 :=
  checked [⟨s12673,f12673⟩] seg12674 valid12674

theorem f12675 : RowForcing.Closed 15 s12675 :=
  checked [] seg12675 valid12675

theorem f12676 : RowForcing.Closed 15 s12676 :=
  checked [⟨s12675,f12675⟩] seg12676 valid12676

theorem f12677 : RowForcing.Closed 15 s12677 :=
  checked [⟨s12258,f12258⟩] seg12677 valid12677

theorem f12678 : RowForcing.Closed 15 s12678 :=
  checked [⟨s12677,f12677⟩] seg12678 valid12678

theorem f12679 : RowForcing.Closed 15 s12679 :=
  checked [⟨s12678,f12678⟩] seg12679 valid12679

theorem f12680 : RowForcing.Closed 15 s12680 :=
  checked [⟨s12674,f12674⟩,⟨s12676,f12676⟩,⟨s12658,f12658⟩,⟨s12679,f12679⟩,⟨s12662,f12662⟩,⟨s12476,f12476⟩] seg12680 valid12680

theorem f12681 : RowForcing.Closed 15 s12681 :=
  checked [⟨s12658,f12658⟩,⟨s12662,f12662⟩,⟨s12667,f12667⟩,⟨s12670,f12670⟩,⟨s12680,f12680⟩] seg12681 valid12681

theorem f12682 : RowForcing.Closed 15 s12682 :=
  checked [] seg12682 valid12682

theorem f12683 : RowForcing.Closed 15 s12683 :=
  checked [⟨s12682,f12682⟩] seg12683 valid12683

theorem f12684 : RowForcing.Closed 15 s12684 :=
  checked [⟨s12258,f12258⟩,⟨s12683,f12683⟩] seg12684 valid12684

theorem f12685 : RowForcing.Closed 15 s12685 :=
  checked [⟨s12684,f12684⟩,⟨s12258,f12258⟩] seg12685 valid12685

theorem f12686 : RowForcing.Closed 15 s12686 :=
  checked [⟨s12258,f12258⟩] seg12686 valid12686

theorem f12687 : RowForcing.Closed 15 s12687 :=
  checked [⟨s12686,f12686⟩,⟨s12258,f12258⟩] seg12687 valid12687

theorem f12688 : RowForcing.Closed 15 s12688 :=
  checked [⟨s12486,f12486⟩] seg12688 valid12688

theorem f12689 : RowForcing.Closed 15 s12689 :=
  checked [⟨s12258,f12258⟩] seg12689 valid12689

theorem f12690 : RowForcing.Closed 15 s12690 :=
  checked [⟨s12689,f12689⟩,⟨s12486,f12486⟩] seg12690 valid12690

theorem f12691 : RowForcing.Closed 15 s12691 :=
  checked [⟨s12470,f12470⟩] seg12691 valid12691

theorem f12692 : RowForcing.Closed 15 s12692 :=
  checked [] seg12692 valid12692

theorem f12693 : RowForcing.Closed 15 s12693 :=
  checked [⟨s10467,f10467⟩,⟨s12258,f12258⟩,⟨s12692,f12692⟩] seg12693 valid12693

theorem f12694 : RowForcing.Closed 15 s12694 :=
  checked [] seg12694 valid12694

theorem f12695 : RowForcing.Closed 15 s12695 :=
  checked [⟨s10437,f10437⟩,⟨s12694,f12694⟩] seg12695 valid12695

theorem f12696 : RowForcing.Closed 15 s12696 :=
  checked [⟨s12690,f12690⟩,⟨s12691,f12691⟩,⟨s12693,f12693⟩,⟨s12472,f12472⟩,⟨s12695,f12695⟩,⟨s12258,f12258⟩] seg12696 valid12696

theorem f12697 : RowForcing.Closed 15 s12697 :=
  checked [⟨s12687,f12687⟩,⟨s12478,f12478⟩,⟨s12486,f12486⟩,⟨s12688,f12688⟩,⟨s12696,f12696⟩] seg12697 valid12697

theorem f12698 : RowForcing.Closed 15 s12698 :=
  checked [⟨s12472,f12472⟩] seg12698 valid12698

theorem f12699 : RowForcing.Closed 15 s12699 :=
  checked [] seg12699 valid12699

theorem f12700 : RowForcing.Closed 15 s12700 :=
  checked [⟨s12699,f12699⟩] seg12700 valid12700

theorem f12701 : RowForcing.Closed 15 s12701 :=
  checked [⟨s12700,f12700⟩] seg12701 valid12701

theorem f12702 : RowForcing.Closed 15 s12702 :=
  checked [⟨s12258,f12258⟩] seg12702 valid12702

theorem f12703 : RowForcing.Closed 15 s12703 :=
  checked [⟨s12702,f12702⟩,⟨s10468,f10468⟩,⟨s10465,f10465⟩,⟨s12442,f12442⟩] seg12703 valid12703

theorem f12704 : RowForcing.Closed 15 s12704 :=
  checked [⟨s12258,f12258⟩,⟨s12703,f12703⟩] seg12704 valid12704

theorem f12705 : RowForcing.Closed 15 s12705 :=
  checked [] seg12705 valid12705

theorem f12706 : RowForcing.Closed 15 s12706 :=
  checked [⟨s12705,f12705⟩] seg12706 valid12706

theorem f12707 : RowForcing.Closed 15 s12707 :=
  checked [] seg12707 valid12707

theorem f12708 : RowForcing.Closed 15 s12708 :=
  checked [⟨s12639,f12639⟩,⟨s10392,f10392⟩] seg12708 valid12708

theorem f12709 : RowForcing.Closed 15 s12709 :=
  checked [⟨s10392,f10392⟩,⟨s12707,f12707⟩,⟨s12708,f12708⟩] seg12709 valid12709

theorem f12710 : RowForcing.Closed 15 s12710 :=
  checked [⟨s12486,f12486⟩,⟨s12706,f12706⟩,⟨s12709,f12709⟩] seg12710 valid12710

theorem f12711 : RowForcing.Closed 15 s12711 :=
  checked [] seg12711 valid12711

theorem f12712 : RowForcing.Closed 15 s12712 :=
  checked [⟨s10468,f10468⟩,⟨s12711,f12711⟩] seg12712 valid12712

theorem f12713 : RowForcing.Closed 15 s12713 :=
  checked [⟨s12701,f12701⟩,⟨s12704,f12704⟩,⟨s3924,f3924⟩,⟨s12710,f12710⟩,⟨s12711,f12711⟩,⟨s12712,f12712⟩,⟨s12476,f12476⟩] seg12713 valid12713

theorem f12714 : RowForcing.Closed 15 s12714 :=
  checked [] seg12714 valid12714

theorem f12715 : RowForcing.Closed 15 s12715 :=
  checked [] seg12715 valid12715

theorem f12716 : RowForcing.Closed 15 s12716 :=
  checked [⟨s12715,f12715⟩] seg12716 valid12716

theorem f12717 : RowForcing.Closed 15 s12717 :=
  checked [] seg12717 valid12717

theorem f12718 : RowForcing.Closed 15 s12718 :=
  checked [⟨s12717,f12717⟩] seg12718 valid12718

theorem f12719 : RowForcing.Closed 15 s12719 :=
  checked [] seg12719 valid12719

theorem f12720 : RowForcing.Closed 15 s12720 :=
  checked [⟨s12719,f12719⟩] seg12720 valid12720

theorem f12721 : RowForcing.Closed 15 s12721 :=
  checked [⟨s12720,f12720⟩] seg12721 valid12721

theorem f12722 : RowForcing.Closed 15 s12722 :=
  checked [⟨s12721,f12721⟩] seg12722 valid12722

theorem f12723 : RowForcing.Closed 15 s12723 :=
  checked [⟨s12722,f12722⟩] seg12723 valid12723

theorem f12724 : RowForcing.Closed 15 s12724 :=
  checked [⟨s12723,f12723⟩] seg12724 valid12724

theorem f12725 : RowForcing.Closed 15 s12725 :=
  checked [] seg12725 valid12725

theorem f12726 : RowForcing.Closed 15 s12726 :=
  checked [⟨s12725,f12725⟩] seg12726 valid12726

theorem f12727 : RowForcing.Closed 15 s12727 :=
  checked [⟨s12724,f12724⟩,⟨s12726,f12726⟩] seg12727 valid12727

theorem f12728 : RowForcing.Closed 15 s12728 :=
  checked [⟨s12718,f12718⟩,⟨s12727,f12727⟩] seg12728 valid12728

theorem f12729 : RowForcing.Closed 15 s12729 :=
  checked [⟨s12258,f12258⟩,⟨s12728,f12728⟩] seg12729 valid12729

theorem f12730 : RowForcing.Closed 15 s12730 :=
  checked [⟨s12729,f12729⟩,⟨s12713,f12713⟩,⟨s12258,f12258⟩] seg12730 valid12730

theorem f12731 : RowForcing.Closed 15 s12731 :=
  checked [] seg12731 valid12731

theorem f12732 : RowForcing.Closed 15 s12732 :=
  checked [⟨s12731,f12731⟩] seg12732 valid12732

theorem f12733 : RowForcing.Closed 15 s12733 :=
  checked [⟨s12716,f12716⟩,⟨s12729,f12729⟩,⟨s12730,f12730⟩,⟨s12732,f12732⟩,⟨s12476,f12476⟩] seg12733 valid12733

theorem f12734 : RowForcing.Closed 15 s12734 :=
  checked [⟨s12652,f12652⟩] seg12734 valid12734

theorem f12735 : RowForcing.Closed 15 s12735 :=
  checked [] seg12735 valid12735

theorem f12736 : RowForcing.Closed 15 s12736 :=
  checked [⟨s12735,f12735⟩] seg12736 valid12736

theorem f12737 : RowForcing.Closed 15 s12737 :=
  checked [⟨s12258,f12258⟩,⟨s12736,f12736⟩] seg12737 valid12737

theorem f12738 : RowForcing.Closed 15 s12738 :=
  checked [⟨s12737,f12737⟩,⟨s12713,f12713⟩,⟨s12258,f12258⟩] seg12738 valid12738

theorem f12739 : RowForcing.Closed 15 s12739 :=
  checked [⟨s10469,f10469⟩,⟨s12639,f12639⟩] seg12739 valid12739

theorem f12740 : RowForcing.Closed 15 s12740 :=
  checked [⟨s12739,f12739⟩] seg12740 valid12740

theorem f12741 : RowForcing.Closed 15 s12741 :=
  checked [⟨s12739,f12739⟩,⟨s12740,f12740⟩] seg12741 valid12741

theorem f12742 : RowForcing.Closed 15 s12742 :=
  checked [⟨s12734,f12734⟩,⟨s12737,f12737⟩,⟨s12738,f12738⟩,⟨s12741,f12741⟩,⟨s12476,f12476⟩] seg12742 valid12742

theorem f12743 : RowForcing.Closed 15 s12743 :=
  checked [] seg12743 valid12743

theorem f12744 : RowForcing.Closed 15 s12744 :=
  checked [⟨s10776,f10776⟩] seg12744 valid12744

theorem f12745 : RowForcing.Closed 15 s12745 :=
  checked [⟨s3924,f3924⟩,⟨s12733,f12733⟩,⟨s12470,f12470⟩,⟨s12639,f12639⟩] seg12745 valid12745

theorem f12746 : RowForcing.Closed 15 s12746 :=
  checked [⟨s12639,f12639⟩] seg12746 valid12746

theorem f12747 : RowForcing.Closed 15 s12747 :=
  checked [⟨s12639,f12639⟩,⟨s12746,f12746⟩] seg12747 valid12747

theorem f12748 : RowForcing.Closed 15 s12748 :=
  checked [] seg12748 valid12748

theorem f12749 : RowForcing.Closed 15 s12749 :=
  checked [⟨s12713,f12713⟩,⟨s12258,f12258⟩] seg12749 valid12749

theorem f12750 : RowForcing.Closed 15 s12750 :=
  checked [⟨s12258,f12258⟩] seg12750 valid12750

theorem f12751 : RowForcing.Closed 15 s12751 :=
  checked [⟨s12258,f12258⟩] seg12751 valid12751

theorem f12752 : RowForcing.Closed 15 s12752 :=
  checked [⟨s3954,f3954⟩,⟨s12750,f12750⟩,⟨s5252,f5252⟩,⟨s12751,f12751⟩,⟨s12639,f12639⟩] seg12752 valid12752

theorem f12753 : RowForcing.Closed 15 s12753 :=
  checked [⟨s12749,f12749⟩,⟨s12752,f12752⟩] seg12753 valid12753

theorem f12754 : RowForcing.Closed 15 s12754 :=
  checked [] seg12754 valid12754

theorem f12755 : RowForcing.Closed 15 s12755 :=
  checked [] seg12755 valid12755

theorem f12756 : RowForcing.Closed 15 s12756 :=
  checked [⟨s12755,f12755⟩] seg12756 valid12756

theorem f12757 : RowForcing.Closed 15 s12757 :=
  checked [⟨s12742,f12742⟩] seg12757 valid12757

theorem f12758 : RowForcing.Closed 15 s12758 :=
  checked [] seg12758 valid12758

theorem f12759 : RowForcing.Closed 15 s12759 :=
  checked [⟨s3924,f3924⟩,⟨s12756,f12756⟩,⟨s12757,f12757⟩,⟨s12639,f12639⟩] seg12759 valid12759

theorem f12760 : RowForcing.Closed 15 s12760 :=
  checked [⟨s3950,f3950⟩,⟨s10465,f10465⟩,⟨s12754,f12754⟩,⟨s3924,f3924⟩,⟨s12756,f12756⟩,⟨s12757,f12757⟩,⟨s12758,f12758⟩,⟨s12639,f12639⟩,⟨s12748,f12748⟩,⟨s10437,f10437⟩,⟨s12759,f12759⟩] seg12760 valid12760

theorem f12761 : RowForcing.Closed 15 s12761 :=
  checked [⟨s12744,f12744⟩,⟨s12745,f12745⟩,⟨s12747,f12747⟩,⟨s12748,f12748⟩,⟨s12639,f12639⟩,⟨s12753,f12753⟩,⟨s12760,f12760⟩] seg12761 valid12761

theorem f12762 : RowForcing.Closed 15 s12762 :=
  checked [] seg12762 valid12762

theorem f12763 : RowForcing.Closed 15 s12763 :=
  checked [⟨s12762,f12762⟩] seg12763 valid12763

theorem f12764 : RowForcing.Closed 15 s12764 :=
  checked [⟨s12763,f12763⟩,⟨s12615,f12615⟩] seg12764 valid12764

theorem f12765 : RowForcing.Closed 15 s12765 :=
  checked [⟨s10437,f10437⟩] seg12765 valid12765

theorem f12766 : RowForcing.Closed 15 s12766 :=
  checked [⟨s12681,f12681⟩] seg12766 valid12766

theorem f12767 : RowForcing.Closed 15 s12767 :=
  checked [⟨s12765,f12765⟩,⟨s12714,f12714⟩,⟨s12523,f12523⟩,⟨s12764,f12764⟩,⟨s10437,f10437⟩,⟨s12766,f12766⟩] seg12767 valid12767

theorem f12768 : RowForcing.Closed 15 s12768 :=
  checked [⟨s12258,f12258⟩] seg12768 valid12768

theorem f12769 : RowForcing.Closed 15 s12769 :=
  checked [⟨s10437,f10437⟩] seg12769 valid12769

theorem f12770 : RowForcing.Closed 15 s12770 :=
  checked [] seg12770 valid12770

theorem f12771 : RowForcing.Closed 15 s12771 :=
  checked [⟨s12770,f12770⟩] seg12771 valid12771

theorem f12772 : RowForcing.Closed 15 s12772 :=
  checked [] seg12772 valid12772

theorem f12773 : RowForcing.Closed 15 s12773 :=
  checked [] seg12773 valid12773

theorem f12774 : RowForcing.Closed 15 s12774 :=
  checked [⟨s10466,f10466⟩] seg12774 valid12774

theorem f12775 : RowForcing.Closed 15 s12775 :=
  checked [] seg12775 valid12775

theorem f12776 : RowForcing.Closed 15 s12776 :=
  checked [⟨s12764,f12764⟩,⟨s10437,f10437⟩] seg12776 valid12776

theorem f12777 : RowForcing.Closed 15 s12777 :=
  checked [] seg12777 valid12777

theorem f12778 : RowForcing.Closed 15 s12778 :=
  checked [⟨s10466,f10466⟩,⟨s12776,f12776⟩,⟨s10437,f10437⟩,⟨s12773,f12773⟩,⟨s12777,f12777⟩,⟨s12764,f12764⟩] seg12778 valid12778

theorem f12779 : RowForcing.Closed 15 s12779 :=
  checked [] seg12779 valid12779

theorem f12780 : RowForcing.Closed 15 s12780 :=
  checked [] seg12780 valid12780

theorem f12781 : RowForcing.Closed 15 s12781 :=
  checked [⟨s12778,f12778⟩] seg12781 valid12781

theorem f12782 : RowForcing.Closed 15 s12782 :=
  checked [⟨s12768,f12768⟩,⟨s12778,f12778⟩] seg12782 valid12782

theorem f12783 : RowForcing.Closed 15 s12783 :=
  checked [] seg12783 valid12783

theorem f12784 : RowForcing.Closed 15 s12784 :=
  checked [⟨s3924,f3924⟩,⟨s3907,f3907⟩,⟨s12771,f12771⟩,⟨s12764,f12764⟩,⟨s12778,f12778⟩,⟨s12681,f12681⟩] seg12784 valid12784

theorem f12785 : RowForcing.Closed 15 s12785 :=
  checked [⟨s3950,f3950⟩,⟨s10465,f10465⟩,⟨s3954,f3954⟩,⟨s10467,f10467⟩,⟨s10468,f10468⟩,⟨s12258,f12258⟩,⟨s6201,f6201⟩,⟨s12768,f12768⟩,⟨s6690,f6690⟩,⟨s12769,f12769⟩,⟨s3924,f3924⟩,⟨s3907,f3907⟩,⟨s12771,f12771⟩,⟨s12714,f12714⟩,⟨s12772,f12772⟩,⟨s12773,f12773⟩,⟨s12774,f12774⟩,⟨s12775,f12775⟩,⟨s12764,f12764⟩,⟨s12778,f12778⟩,⟨s12743,f12743⟩,⟨s12779,f12779⟩,⟨s12780,f12780⟩,⟨s12781,f12781⟩,⟨s12782,f12782⟩,⟨s12783,f12783⟩,⟨s10437,f10437⟩,⟨s12784,f12784⟩] seg12785 valid12785

theorem f12786 : RowForcing.Closed 15 s12786 :=
  checked [⟨s12685,f12685⟩,⟨s12697,f12697⟩,⟨s12698,f12698⟩,⟨s12713,f12713⟩,⟨s12714,f12714⟩,⟨s12733,f12733⟩,⟨s12742,f12742⟩,⟨s12743,f12743⟩,⟨s12761,f12761⟩,⟨s12615,f12615⟩,⟨s12764,f12764⟩,⟨s12767,f12767⟩,⟨s12785,f12785⟩] seg12786 valid12786

theorem f12787 : RowForcing.Closed 15 s12787 :=
  checked [⟨s12472,f12472⟩,⟨s12476,f12476⟩,⟨s12478,f12478⟩,⟨s12486,f12486⟩,⟨s12523,f12523⟩,⟨s12615,f12615⟩,⟨s12639,f12639⟩,⟨s12652,f12652⟩,⟨s12681,f12681⟩,⟨s12786,f12786⟩] seg12787 valid12787

theorem f12788 : RowForcing.Closed 15 s12788 :=
  checked [⟨s10776,f10776⟩] seg12788 valid12788

theorem f12789 : RowForcing.Closed 15 s12789 :=
  checked [⟨s10776,f10776⟩] seg12789 valid12789

theorem f12790 : RowForcing.Closed 15 s12790 :=
  checked [⟨s12788,f12788⟩] seg12790 valid12790

theorem f12791 : RowForcing.Closed 15 s12791 :=
  checked [⟨s10776,f10776⟩] seg12791 valid12791

theorem f12792 : RowForcing.Closed 15 s12792 :=
  checked [⟨s12791,f12791⟩] seg12792 valid12792

theorem f12793 : RowForcing.Closed 15 s12793 :=
  checked [⟨s12792,f12792⟩] seg12793 valid12793

theorem f12794 : RowForcing.Closed 15 s12794 :=
  checked [⟨s12790,f12790⟩,⟨s12793,f12793⟩,⟨s10776,f10776⟩] seg12794 valid12794

theorem f12795 : RowForcing.Closed 15 s12795 :=
  checked [⟨s10776,f10776⟩] seg12795 valid12795

theorem f12796 : RowForcing.Closed 15 s12796 :=
  checked [⟨s12795,f12795⟩,⟨s10776,f10776⟩] seg12796 valid12796

theorem f12797 : RowForcing.Closed 15 s12797 :=
  checked [] seg12797 valid12797

theorem f12798 : RowForcing.Closed 15 s12798 :=
  checked [⟨s12797,f12797⟩] seg12798 valid12798

theorem f12799 : RowForcing.Closed 15 s12799 :=
  checked [⟨s12798,f12798⟩] seg12799 valid12799

theorem f12800 : RowForcing.Closed 15 s12800 :=
  checked [⟨s12799,f12799⟩] seg12800 valid12800

theorem f12801 : RowForcing.Closed 15 s12801 :=
  checked [⟨s12800,f12800⟩] seg12801 valid12801

theorem f12802 : RowForcing.Closed 15 s12802 :=
  checked [⟨s12258,f12258⟩] seg12802 valid12802

theorem f12803 : RowForcing.Closed 15 s12803 :=
  checked [⟨s12802,f12802⟩] seg12803 valid12803

theorem f12804 : RowForcing.Closed 15 s12804 :=
  checked [⟨s12803,f12803⟩] seg12804 valid12804

theorem f12805 : RowForcing.Closed 15 s12805 :=
  checked [⟨s10776,f10776⟩] seg12805 valid12805

theorem f12806 : RowForcing.Closed 15 s12806 :=
  checked [⟨s12801,f12801⟩,⟨s12804,f12804⟩,⟨s12805,f12805⟩] seg12806 valid12806

theorem f12807 : RowForcing.Closed 15 s12807 :=
  checked [⟨s12806,f12806⟩] seg12807 valid12807

theorem f12808 : RowForcing.Closed 15 s12808 :=
  checked [⟨s12807,f12807⟩,⟨s10776,f10776⟩] seg12808 valid12808

theorem f12809 : RowForcing.Closed 15 s12809 :=
  checked [⟨s10776,f10776⟩] seg12809 valid12809

theorem f12810 : RowForcing.Closed 15 s12810 :=
  checked [⟨s10776,f10776⟩] seg12810 valid12810

theorem f12811 : RowForcing.Closed 15 s12811 :=
  checked [⟨s10776,f10776⟩] seg12811 valid12811

theorem f12812 : RowForcing.Closed 15 s12812 :=
  checked [⟨s12809,f12809⟩,⟨s12810,f12810⟩,⟨s12811,f12811⟩,⟨s10776,f10776⟩] seg12812 valid12812

theorem f12813 : RowForcing.Closed 15 s12813 :=
  checked [] seg12813 valid12813

theorem f12814 : RowForcing.Closed 15 s12814 :=
  checked [⟨s12258,f12258⟩] seg12814 valid12814

theorem f12815 : RowForcing.Closed 15 s12815 :=
  checked [⟨s12814,f12814⟩,⟨s10776,f10776⟩] seg12815 valid12815

theorem f12816 : RowForcing.Closed 15 s12816 :=
  checked [⟨s5288,f5288⟩] seg12816 valid12816

theorem f12817 : RowForcing.Closed 15 s12817 :=
  checked [⟨s10776,f10776⟩] seg12817 valid12817

theorem f12818 : RowForcing.Closed 15 s12818 :=
  checked [⟨s10776,f10776⟩] seg12818 valid12818

theorem f12819 : RowForcing.Closed 15 s12819 :=
  checked [⟨s10776,f10776⟩] seg12819 valid12819

theorem f12820 : RowForcing.Closed 15 s12820 :=
  checked [⟨s12819,f12819⟩,⟨s10776,f10776⟩] seg12820 valid12820

theorem f12821 : RowForcing.Closed 15 s12821 :=
  checked [] seg12821 valid12821

theorem f12822 : RowForcing.Closed 15 s12822 :=
  checked [⟨s10477,f10477⟩] seg12822 valid12822

theorem f12823 : RowForcing.Closed 15 s12823 :=
  checked [⟨s12821,f12821⟩,⟨s12822,f12822⟩] seg12823 valid12823

theorem f12824 : RowForcing.Closed 15 s12824 :=
  checked [⟨s10285,f10285⟩] seg12824 valid12824

theorem f12825 : RowForcing.Closed 15 s12825 :=
  checked [] seg12825 valid12825

theorem f12826 : RowForcing.Closed 15 s12826 :=
  checked [⟨s12825,f12825⟩] seg12826 valid12826

theorem f12827 : RowForcing.Closed 15 s12827 :=
  checked [⟨s12826,f12826⟩] seg12827 valid12827

theorem f12828 : RowForcing.Closed 15 s12828 :=
  checked [⟨s12827,f12827⟩] seg12828 valid12828

theorem f12829 : RowForcing.Closed 15 s12829 :=
  checked [] seg12829 valid12829

theorem f12830 : RowForcing.Closed 15 s12830 :=
  checked [⟨s12829,f12829⟩] seg12830 valid12830

theorem f12831 : RowForcing.Closed 15 s12831 :=
  checked [⟨s12828,f12828⟩,⟨s12830,f12830⟩] seg12831 valid12831

theorem f12832 : RowForcing.Closed 15 s12832 :=
  checked [⟨s12258,f12258⟩,⟨s12820,f12820⟩,⟨s12831,f12831⟩] seg12832 valid12832

theorem f12833 : RowForcing.Closed 15 s12833 :=
  checked [⟨s10408,f10408⟩] seg12833 valid12833

theorem f12834 : RowForcing.Closed 15 s12834 :=
  checked [⟨s12833,f12833⟩] seg12834 valid12834

theorem f12835 : RowForcing.Closed 15 s12835 :=
  checked [⟨s12823,f12823⟩,⟨s12824,f12824⟩,⟨s3955,f3955⟩,⟨s12832,f12832⟩,⟨s12834,f12834⟩,⟨s10776,f10776⟩] seg12835 valid12835

theorem f12836 : RowForcing.Closed 15 s12836 :=
  checked [⟨s10776,f10776⟩,⟨s12817,f12817⟩,⟨s12818,f12818⟩,⟨s12820,f12820⟩,⟨s12835,f12835⟩] seg12836 valid12836

theorem f12837 : RowForcing.Closed 15 s12837 :=
  checked [] seg12837 valid12837

theorem f12838 : RowForcing.Closed 15 s12838 :=
  checked [⟨s12837,f12837⟩] seg12838 valid12838

theorem f12839 : RowForcing.Closed 15 s12839 :=
  checked [] seg12839 valid12839

theorem f12840 : RowForcing.Closed 15 s12840 :=
  checked [] seg12840 valid12840

theorem f12841 : RowForcing.Closed 15 s12841 :=
  checked [⟨s10408,f10408⟩,⟨s12839,f12839⟩,⟨s12258,f12258⟩,⟨s12840,f12840⟩] seg12841 valid12841

theorem f12842 : RowForcing.Closed 15 s12842 :=
  checked [⟨s10344,f10344⟩,⟨s12788,f12788⟩,⟨s12789,f12789⟩,⟨s12794,f12794⟩,⟨s12796,f12796⟩,⟨s12806,f12806⟩,⟨s12808,f12808⟩,⟨s12812,f12812⟩,⟨s12813,f12813⟩,⟨s12815,f12815⟩,⟨s12816,f12816⟩,⟨s12836,f12836⟩,⟨s12838,f12838⟩,⟨s12841,f12841⟩] seg12842 valid12842

theorem f12843 : RowForcing.Closed 15 s12843 :=
  checked [] seg12843 valid12843

theorem f12844 : RowForcing.Closed 15 s12844 :=
  checked [] seg12844 valid12844

theorem f12845 : RowForcing.Closed 15 s12845 :=
  checked [] seg12845 valid12845

theorem f12846 : RowForcing.Closed 15 s12846 :=
  checked [⟨s12845,f12845⟩] seg12846 valid12846

theorem f12847 : RowForcing.Closed 15 s12847 :=
  checked [⟨s12846,f12846⟩] seg12847 valid12847

theorem f12848 : RowForcing.Closed 15 s12848 :=
  checked [⟨s12844,f12844⟩,⟨s12846,f12846⟩,⟨s10392,f10392⟩,⟨s12847,f12847⟩] seg12848 valid12848

theorem f12849 : RowForcing.Closed 15 s12849 :=
  checked [⟨s5695,f5695⟩] seg12849 valid12849

theorem f12850 : RowForcing.Closed 15 s12850 :=
  checked [] seg12850 valid12850

theorem f12851 : RowForcing.Closed 15 s12851 :=
  checked [⟨s12850,f12850⟩] seg12851 valid12851

theorem f12852 : RowForcing.Closed 15 s12852 :=
  checked [⟨s12851,f12851⟩] seg12852 valid12852

theorem f12853 : RowForcing.Closed 15 s12853 :=
  checked [⟨s12852,f12852⟩] seg12853 valid12853

theorem f12854 : RowForcing.Closed 15 s12854 :=
  checked [] seg12854 valid12854

theorem f12855 : RowForcing.Closed 15 s12855 :=
  checked [⟨s12854,f12854⟩] seg12855 valid12855

theorem f12856 : RowForcing.Closed 15 s12856 :=
  checked [⟨s12855,f12855⟩] seg12856 valid12856

theorem f12857 : RowForcing.Closed 15 s12857 :=
  checked [] seg12857 valid12857

theorem f12858 : RowForcing.Closed 15 s12858 :=
  checked [⟨s12857,f12857⟩] seg12858 valid12858

theorem f12859 : RowForcing.Closed 15 s12859 :=
  checked [⟨s12858,f12858⟩] seg12859 valid12859

theorem f12860 : RowForcing.Closed 15 s12860 :=
  checked [⟨s12859,f12859⟩] seg12860 valid12860

theorem f12861 : RowForcing.Closed 15 s12861 :=
  checked [⟨s12843,f12843⟩] seg12861 valid12861

theorem f12862 : RowForcing.Closed 15 s12862 :=
  checked [⟨s12861,f12861⟩] seg12862 valid12862

theorem f12863 : RowForcing.Closed 15 s12863 :=
  checked [⟨s12860,f12860⟩,⟨s12843,f12843⟩,⟨s12862,f12862⟩,⟨s10477,f10477⟩] seg12863 valid12863

theorem f12864 : RowForcing.Closed 15 s12864 :=
  checked [] seg12864 valid12864

theorem f12865 : RowForcing.Closed 15 s12865 :=
  checked [⟨s12864,f12864⟩] seg12865 valid12865

theorem f12866 : RowForcing.Closed 15 s12866 :=
  checked [⟨s12865,f12865⟩] seg12866 valid12866

theorem f12867 : RowForcing.Closed 15 s12867 :=
  checked [⟨s12866,f12866⟩] seg12867 valid12867

theorem f12868 : RowForcing.Closed 15 s12868 :=
  checked [] seg12868 valid12868

theorem f12869 : RowForcing.Closed 15 s12869 :=
  checked [⟨s12868,f12868⟩] seg12869 valid12869

theorem f12870 : RowForcing.Closed 15 s12870 :=
  checked [⟨s3827,f3827⟩,⟨s12863,f12863⟩,⟨s12869,f12869⟩] seg12870 valid12870

theorem f12871 : RowForcing.Closed 15 s12871 :=
  checked [] seg12871 valid12871

theorem f12872 : RowForcing.Closed 15 s12872 :=
  checked [⟨s12871,f12871⟩] seg12872 valid12872

theorem f12873 : RowForcing.Closed 15 s12873 :=
  checked [⟨s12872,f12872⟩] seg12873 valid12873

theorem f12874 : RowForcing.Closed 15 s12874 :=
  checked [] seg12874 valid12874

theorem f12875 : RowForcing.Closed 15 s12875 :=
  checked [⟨s12874,f12874⟩] seg12875 valid12875

theorem f12876 : RowForcing.Closed 15 s12876 :=
  checked [] seg12876 valid12876

theorem f12877 : RowForcing.Closed 15 s12877 :=
  checked [⟨s12870,f12870⟩,⟨s12874,f12874⟩,⟨s10776,f10776⟩,⟨s10477,f10477⟩,⟨s12875,f12875⟩,⟨s12876,f12876⟩] seg12877 valid12877

theorem f12878 : RowForcing.Closed 15 s12878 :=
  checked [⟨s3827,f3827⟩,⟨s12849,f12849⟩,⟨s12853,f12853⟩,⟨s12856,f12856⟩,⟨s12863,f12863⟩,⟨s12867,f12867⟩,⟨s12870,f12870⟩,⟨s12873,f12873⟩,⟨s12877,f12877⟩] seg12878 valid12878

theorem f12879 : RowForcing.Closed 15 s12879 :=
  checked [⟨s10344,f10344⟩,⟨s12849,f12849⟩,⟨s12853,f12853⟩,⟨s12856,f12856⟩,⟨s12863,f12863⟩,⟨s12867,f12867⟩,⟨s12870,f12870⟩,⟨s12873,f12873⟩,⟨s12878,f12878⟩] seg12879 valid12879

theorem f12880 : RowForcing.Closed 15 s12880 :=
  checked [] seg12880 valid12880

theorem f12881 : RowForcing.Closed 15 s12881 :=
  checked [⟨s12880,f12880⟩] seg12881 valid12881

theorem f12882 : RowForcing.Closed 15 s12882 :=
  checked [⟨s12881,f12881⟩] seg12882 valid12882

theorem f12883 : RowForcing.Closed 15 s12883 :=
  checked [⟨s12882,f12882⟩] seg12883 valid12883

theorem f12884 : RowForcing.Closed 15 s12884 :=
  checked [] seg12884 valid12884

theorem f12885 : RowForcing.Closed 15 s12885 :=
  checked [⟨s12884,f12884⟩] seg12885 valid12885

theorem f12886 : RowForcing.Closed 15 s12886 :=
  checked [⟨s12885,f12885⟩] seg12886 valid12886

theorem f12887 : RowForcing.Closed 15 s12887 :=
  checked [] seg12887 valid12887

theorem f12888 : RowForcing.Closed 15 s12888 :=
  checked [⟨s12887,f12887⟩] seg12888 valid12888

theorem f12889 : RowForcing.Closed 15 s12889 :=
  checked [⟨s12883,f12883⟩,⟨s12886,f12886⟩,⟨s12888,f12888⟩] seg12889 valid12889

theorem f12890 : RowForcing.Closed 15 s12890 :=
  checked [⟨s12889,f12889⟩] seg12890 valid12890

theorem f12891 : RowForcing.Closed 15 s12891 :=
  checked [⟨s12470,f12470⟩] seg12891 valid12891

theorem f12892 : RowForcing.Closed 15 s12892 :=
  checked [⟨s12891,f12891⟩] seg12892 valid12892

theorem f12893 : RowForcing.Closed 15 s12893 :=
  checked [⟨s12470,f12470⟩] seg12893 valid12893

theorem f12894 : RowForcing.Closed 15 s12894 :=
  checked [⟨s12893,f12893⟩] seg12894 valid12894

theorem f12895 : RowForcing.Closed 15 s12895 :=
  checked [⟨s12848,f12848⟩] seg12895 valid12895

theorem f12896 : RowForcing.Closed 15 s12896 :=
  checked [] seg12896 valid12896

theorem f12897 : RowForcing.Closed 15 s12897 :=
  checked [⟨s12896,f12896⟩] seg12897 valid12897

theorem f12898 : RowForcing.Closed 15 s12898 :=
  checked [⟨s5229,f5229⟩,⟨s12897,f12897⟩] seg12898 valid12898

theorem f12899 : RowForcing.Closed 15 s12899 :=
  checked [⟨s12787,f12787⟩] seg12899 valid12899

theorem f12900 : RowForcing.Closed 15 s12900 :=
  checked [] seg12900 valid12900

theorem f12901 : RowForcing.Closed 15 s12901 :=
  checked [⟨s12900,f12900⟩] seg12901 valid12901

theorem f12902 : RowForcing.Closed 15 s12902 :=
  checked [⟨s12901,f12901⟩] seg12902 valid12902

theorem f12903 : RowForcing.Closed 15 s12903 :=
  checked [⟨s12902,f12902⟩] seg12903 valid12903

theorem f12904 : RowForcing.Closed 15 s12904 :=
  checked [] seg12904 valid12904

theorem f12905 : RowForcing.Closed 15 s12905 :=
  checked [⟨s12258,f12258⟩,⟨s12904,f12904⟩] seg12905 valid12905

theorem f12906 : RowForcing.Closed 15 s12906 :=
  checked [⟨s12470,f12470⟩,⟨s12258,f12258⟩,⟨s4745,f4745⟩,⟨s12903,f12903⟩,⟨s12905,f12905⟩] seg12906 valid12906

theorem f12907 : RowForcing.Closed 15 s12907 :=
  checked [⟨s12895,f12895⟩,⟨s12898,f12898⟩,⟨s12899,f12899⟩,⟨s12906,f12906⟩] seg12907 valid12907

theorem f12908 : RowForcing.Closed 15 s12908 :=
  checked [⟨s12892,f12892⟩,⟨s12894,f12894⟩,⟨s12907,f12907⟩] seg12908 valid12908

theorem f12909 : RowForcing.Closed 15 s12909 :=
  checked [] seg12909 valid12909

theorem f12910 : RowForcing.Closed 15 s12910 :=
  checked [⟨s12909,f12909⟩] seg12910 valid12910

theorem f12911 : RowForcing.Closed 15 s12911 :=
  checked [] seg12911 valid12911

theorem f12912 : RowForcing.Closed 15 s12912 :=
  checked [⟨s12911,f12911⟩] seg12912 valid12912

theorem f12913 : RowForcing.Closed 15 s12913 :=
  checked [⟨s12442,f12442⟩] seg12913 valid12913

theorem f12914 : RowForcing.Closed 15 s12914 :=
  checked [⟨s12913,f12913⟩,⟨s12442,f12442⟩] seg12914 valid12914

theorem f12915 : RowForcing.Closed 15 s12915 :=
  checked [] seg12915 valid12915

theorem f12916 : RowForcing.Closed 15 s12916 :=
  checked [] seg12916 valid12916

theorem f12917 : RowForcing.Closed 15 s12917 :=
  checked [⟨s12916,f12916⟩] seg12917 valid12917

theorem f12918 : RowForcing.Closed 15 s12918 :=
  checked [⟨s12917,f12917⟩] seg12918 valid12918

theorem f12919 : RowForcing.Closed 15 s12919 :=
  checked [] seg12919 valid12919

theorem f12920 : RowForcing.Closed 15 s12920 :=
  checked [⟨s12919,f12919⟩] seg12920 valid12920

theorem f12921 : RowForcing.Closed 15 s12921 :=
  checked [⟨s12915,f12915⟩,⟨s12918,f12918⟩,⟨s12920,f12920⟩] seg12921 valid12921

theorem f12922 : RowForcing.Closed 15 s12922 :=
  checked [] seg12922 valid12922

theorem f12923 : RowForcing.Closed 15 s12923 :=
  checked [⟨s12922,f12922⟩,⟨s12442,f12442⟩] seg12923 valid12923

theorem f12924 : RowForcing.Closed 15 s12924 :=
  checked [] seg12924 valid12924

theorem f12925 : RowForcing.Closed 15 s12925 :=
  checked [] seg12925 valid12925

theorem f12926 : RowForcing.Closed 15 s12926 :=
  checked [⟨s12924,f12924⟩,⟨s12925,f12925⟩] seg12926 valid12926

theorem f12927 : RowForcing.Closed 15 s12927 :=
  checked [⟨s8353,f8353⟩,⟨s12914,f12914⟩,⟨s12921,f12921⟩,⟨s12923,f12923⟩,⟨s12926,f12926⟩] seg12927 valid12927

theorem f12928 : RowForcing.Closed 15 s12928 :=
  checked [] seg12928 valid12928

theorem f12929 : RowForcing.Closed 15 s12929 :=
  checked [⟨s12928,f12928⟩] seg12929 valid12929

theorem f12930 : RowForcing.Closed 15 s12930 :=
  checked [⟨s12928,f12928⟩,⟨s12929,f12929⟩] seg12930 valid12930

theorem f12931 : RowForcing.Closed 15 s12931 :=
  checked [] seg12931 valid12931

theorem f12932 : RowForcing.Closed 15 s12932 :=
  checked [] seg12932 valid12932

theorem f12933 : RowForcing.Closed 15 s12933 :=
  checked [⟨s12932,f12932⟩] seg12933 valid12933

theorem f12934 : RowForcing.Closed 15 s12934 :=
  checked [⟨s10392,f10392⟩] seg12934 valid12934

theorem f12935 : RowForcing.Closed 15 s12935 :=
  checked [⟨s12931,f12931⟩,⟨s12933,f12933⟩,⟨s12934,f12934⟩] seg12935 valid12935

theorem f12936 : RowForcing.Closed 15 s12936 :=
  checked [⟨s12931,f12931⟩,⟨s12933,f12933⟩,⟨s12934,f12934⟩,⟨s12935,f12935⟩] seg12936 valid12936

theorem f12937 : RowForcing.Closed 15 s12937 :=
  checked [⟨s10392,f10392⟩] seg12937 valid12937

theorem f12938 : RowForcing.Closed 15 s12938 :=
  checked [] seg12938 valid12938

theorem f12939 : RowForcing.Closed 15 s12939 :=
  checked [] seg12939 valid12939

theorem f12940 : RowForcing.Closed 15 s12940 :=
  checked [⟨s10392,f10392⟩] seg12940 valid12940

theorem f12941 : RowForcing.Closed 15 s12941 :=
  checked [] seg12941 valid12941

theorem f12942 : RowForcing.Closed 15 s12942 :=
  checked [⟨s10477,f10477⟩,⟨s10776,f10776⟩,⟨s12937,f12937⟩,⟨s12938,f12938⟩,⟨s12939,f12939⟩,⟨s12940,f12940⟩,⟨s12941,f12941⟩] seg12942 valid12942

theorem f12943 : RowForcing.Closed 15 s12943 :=
  checked [⟨s10285,f10285⟩,⟨s12843,f12843⟩,⟨s12848,f12848⟩,⟨s12879,f12879⟩,⟨s12890,f12890⟩,⟨s12908,f12908⟩,⟨s5322,f5322⟩,⟨s12910,f12910⟩,⟨s12912,f12912⟩,⟨s12927,f12927⟩,⟨s12930,f12930⟩,⟨s12936,f12936⟩,⟨s12942,f12942⟩] seg12943 valid12943

theorem f12944 : RowForcing.Closed 15 s12944 :=
  checked [] seg12944 valid12944

theorem f12945 : RowForcing.Closed 15 s12945 :=
  checked [⟨s4150,f4150⟩,⟨s12943,f12943⟩,⟨s12944,f12944⟩] seg12945 valid12945

theorem f12946 : RowForcing.Closed 15 s12946 :=
  checked [] seg12946 valid12946

theorem f12947 : RowForcing.Closed 15 s12947 :=
  checked [⟨s12946,f12946⟩] seg12947 valid12947

theorem f12948 : RowForcing.Closed 15 s12948 :=
  checked [] seg12948 valid12948

theorem f12949 : RowForcing.Closed 15 s12949 :=
  checked [⟨s12948,f12948⟩] seg12949 valid12949

theorem f12950 : RowForcing.Closed 15 s12950 :=
  checked [⟨s12949,f12949⟩] seg12950 valid12950

theorem f12951 : RowForcing.Closed 15 s12951 :=
  checked [] seg12951 valid12951

theorem f12952 : RowForcing.Closed 15 s12952 :=
  checked [⟨s12951,f12951⟩] seg12952 valid12952

theorem f12953 : RowForcing.Closed 15 s12953 :=
  checked [⟨s12950,f12950⟩,⟨s12952,f12952⟩] seg12953 valid12953

theorem f12954 : RowForcing.Closed 15 s12954 :=
  checked [⟨s12953,f12953⟩] seg12954 valid12954

theorem f12955 : RowForcing.Closed 15 s12955 :=
  checked [⟨s12954,f12954⟩] seg12955 valid12955

theorem f12956 : RowForcing.Closed 15 s12956 :=
  checked [] seg12956 valid12956

theorem f12957 : RowForcing.Closed 15 s12957 :=
  checked [⟨s12956,f12956⟩] seg12957 valid12957

theorem f12958 : RowForcing.Closed 15 s12958 :=
  checked [⟨s12957,f12957⟩] seg12958 valid12958

theorem f12959 : RowForcing.Closed 15 s12959 :=
  checked [] seg12959 valid12959

theorem f12960 : RowForcing.Closed 15 s12960 :=
  checked [⟨s12959,f12959⟩] seg12960 valid12960

theorem f12961 : RowForcing.Closed 15 s12961 :=
  checked [⟨s12958,f12958⟩,⟨s12960,f12960⟩] seg12961 valid12961

theorem f12962 : RowForcing.Closed 15 s12962 :=
  checked [⟨s12955,f12955⟩,⟨s12961,f12961⟩] seg12962 valid12962

end ErdosGyarfas.Rows.K15
