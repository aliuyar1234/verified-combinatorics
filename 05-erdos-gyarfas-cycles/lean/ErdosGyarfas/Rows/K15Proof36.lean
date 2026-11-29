import ErdosGyarfas.Rows.K15Data36
import ErdosGyarfas.Rows.K15Proof35

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f7688 : RowForcing.Closed 15 s7688 :=
  checked [] seg7688 valid7688

theorem f7689 : RowForcing.Closed 15 s7689 :=
  checked [⟨s7688,f7688⟩] seg7689 valid7689

theorem f7690 : RowForcing.Closed 15 s7690 :=
  checked [⟨s7687,f7687⟩,⟨s7689,f7689⟩] seg7690 valid7690

theorem f7691 : RowForcing.Closed 15 s7691 :=
  checked [⟨s7683,f7683⟩,⟨s7690,f7690⟩] seg7691 valid7691

theorem f7692 : RowForcing.Closed 15 s7692 :=
  checked [⟨s7139,f7139⟩,⟨s7683,f7683⟩,⟨s7691,f7691⟩] seg7692 valid7692

theorem f7693 : RowForcing.Closed 15 s7693 :=
  checked [⟨s7692,f7692⟩] seg7693 valid7693

theorem f7694 : RowForcing.Closed 15 s7694 :=
  checked [] seg7694 valid7694

theorem f7695 : RowForcing.Closed 15 s7695 :=
  checked [⟨s7694,f7694⟩] seg7695 valid7695

theorem f7696 : RowForcing.Closed 15 s7696 :=
  checked [⟨s7695,f7695⟩] seg7696 valid7696

theorem f7697 : RowForcing.Closed 15 s7697 :=
  checked [⟨s7696,f7696⟩] seg7697 valid7697

theorem f7698 : RowForcing.Closed 15 s7698 :=
  checked [] seg7698 valid7698

theorem f7699 : RowForcing.Closed 15 s7699 :=
  checked [⟨s7698,f7698⟩] seg7699 valid7699

theorem f7700 : RowForcing.Closed 15 s7700 :=
  checked [⟨s7697,f7697⟩,⟨s7699,f7699⟩] seg7700 valid7700

theorem f7701 : RowForcing.Closed 15 s7701 :=
  checked [⟨s7693,f7693⟩,⟨s7700,f7700⟩] seg7701 valid7701

theorem f7702 : RowForcing.Closed 15 s7702 :=
  checked [⟨s7701,f7701⟩] seg7702 valid7702

theorem f7703 : RowForcing.Closed 15 s7703 :=
  checked [] seg7703 valid7703

theorem f7704 : RowForcing.Closed 15 s7704 :=
  checked [⟨s7703,f7703⟩] seg7704 valid7704

theorem f7705 : RowForcing.Closed 15 s7705 :=
  checked [⟨s7704,f7704⟩] seg7705 valid7705

theorem f7706 : RowForcing.Closed 15 s7706 :=
  checked [⟨s7704,f7704⟩,⟨s7705,f7705⟩] seg7706 valid7706

theorem f7707 : RowForcing.Closed 15 s7707 :=
  checked [⟨s7702,f7702⟩,⟨s7365,f7365⟩,⟨s7706,f7706⟩] seg7707 valid7707

theorem f7708 : RowForcing.Closed 15 s7708 :=
  checked [⟨s7702,f7702⟩,⟨s7365,f7365⟩,⟨s7707,f7707⟩] seg7708 valid7708

theorem f7709 : RowForcing.Closed 15 s7709 :=
  checked [] seg7709 valid7709

theorem f7710 : RowForcing.Closed 15 s7710 :=
  checked [] seg7710 valid7710

theorem f7711 : RowForcing.Closed 15 s7711 :=
  checked [⟨s7709,f7709⟩,⟨s7710,f7710⟩] seg7711 valid7711

theorem f7712 : RowForcing.Closed 15 s7712 :=
  checked [⟨s7711,f7711⟩] seg7712 valid7712

theorem f7713 : RowForcing.Closed 15 s7713 :=
  checked [⟨s7711,f7711⟩,⟨s7712,f7712⟩] seg7713 valid7713

theorem f7714 : RowForcing.Closed 15 s7714 :=
  checked [⟨s7359,f7359⟩,⟨s7708,f7708⟩,⟨s7713,f7713⟩] seg7714 valid7714

theorem f7715 : RowForcing.Closed 15 s7715 :=
  checked [⟨s7714,f7714⟩] seg7715 valid7715

theorem f7716 : RowForcing.Closed 15 s7716 :=
  checked [⟨s7715,f7715⟩] seg7716 valid7716

theorem f7717 : RowForcing.Closed 15 s7717 :=
  checked [] seg7717 valid7717

theorem f7718 : RowForcing.Closed 15 s7718 :=
  checked [⟨s7717,f7717⟩] seg7718 valid7718

theorem f7719 : RowForcing.Closed 15 s7719 :=
  checked [⟨s7718,f7718⟩] seg7719 valid7719

theorem f7720 : RowForcing.Closed 15 s7720 :=
  checked [⟨s7719,f7719⟩] seg7720 valid7720

theorem f7721 : RowForcing.Closed 15 s7721 :=
  checked [] seg7721 valid7721

theorem f7722 : RowForcing.Closed 15 s7722 :=
  checked [⟨s7721,f7721⟩] seg7722 valid7722

theorem f7723 : RowForcing.Closed 15 s7723 :=
  checked [⟨s7720,f7720⟩,⟨s7722,f7722⟩] seg7723 valid7723

theorem f7724 : RowForcing.Closed 15 s7724 :=
  checked [⟨s7683,f7683⟩,⟨s7723,f7723⟩] seg7724 valid7724

theorem f7725 : RowForcing.Closed 15 s7725 :=
  checked [⟨s7139,f7139⟩,⟨s7683,f7683⟩,⟨s7724,f7724⟩] seg7725 valid7725

theorem f7726 : RowForcing.Closed 15 s7726 :=
  checked [⟨s7139,f7139⟩,⟨s7725,f7725⟩] seg7726 valid7726

theorem f7727 : RowForcing.Closed 15 s7727 :=
  checked [] seg7727 valid7727

theorem f7728 : RowForcing.Closed 15 s7728 :=
  checked [⟨s7727,f7727⟩] seg7728 valid7728

theorem f7729 : RowForcing.Closed 15 s7729 :=
  checked [⟨s7728,f7728⟩] seg7729 valid7729

theorem f7730 : RowForcing.Closed 15 s7730 :=
  checked [⟨s7729,f7729⟩] seg7730 valid7730

theorem f7731 : RowForcing.Closed 15 s7731 :=
  checked [] seg7731 valid7731

theorem f7732 : RowForcing.Closed 15 s7732 :=
  checked [⟨s7731,f7731⟩] seg7732 valid7732

theorem f7733 : RowForcing.Closed 15 s7733 :=
  checked [⟨s7730,f7730⟩,⟨s7732,f7732⟩] seg7733 valid7733

theorem f7734 : RowForcing.Closed 15 s7734 :=
  checked [⟨s7139,f7139⟩,⟨s7726,f7726⟩,⟨s7733,f7733⟩] seg7734 valid7734

theorem f7735 : RowForcing.Closed 15 s7735 :=
  checked [⟨s7716,f7716⟩,⟨s7734,f7734⟩] seg7735 valid7735

theorem f7736 : RowForcing.Closed 15 s7736 :=
  checked [⟨s2993,f2993⟩,⟨s7735,f7735⟩] seg7736 valid7736

theorem f7737 : RowForcing.Closed 15 s7737 :=
  checked [⟨s7736,f7736⟩] seg7737 valid7737

theorem f7738 : RowForcing.Closed 15 s7738 :=
  checked [⟨s2993,f2993⟩,⟨s7735,f7735⟩] seg7738 valid7738

theorem f7739 : RowForcing.Closed 15 s7739 :=
  checked [⟨s7737,f7737⟩,⟨s7738,f7738⟩] seg7739 valid7739

theorem f7740 : RowForcing.Closed 15 s7740 :=
  checked [⟨s7683,f7683⟩,⟨s7739,f7739⟩] seg7740 valid7740

theorem f7741 : RowForcing.Closed 15 s7741 :=
  checked [⟨s7139,f7139⟩,⟨s7683,f7683⟩,⟨s7740,f7740⟩] seg7741 valid7741

theorem f7742 : RowForcing.Closed 15 s7742 :=
  checked [⟨s7139,f7139⟩,⟨s7741,f7741⟩] seg7742 valid7742

theorem f7743 : RowForcing.Closed 15 s7743 :=
  checked [] seg7743 valid7743

theorem f7744 : RowForcing.Closed 15 s7744 :=
  checked [⟨s7743,f7743⟩] seg7744 valid7744

theorem f7745 : RowForcing.Closed 15 s7745 :=
  checked [⟨s7744,f7744⟩] seg7745 valid7745

theorem f7746 : RowForcing.Closed 15 s7746 :=
  checked [⟨s7745,f7745⟩] seg7746 valid7746

theorem f7747 : RowForcing.Closed 15 s7747 :=
  checked [] seg7747 valid7747

theorem f7748 : RowForcing.Closed 15 s7748 :=
  checked [⟨s7747,f7747⟩] seg7748 valid7748

theorem f7749 : RowForcing.Closed 15 s7749 :=
  checked [⟨s7746,f7746⟩,⟨s7748,f7748⟩] seg7749 valid7749

theorem f7750 : RowForcing.Closed 15 s7750 :=
  checked [⟨s7139,f7139⟩,⟨s7742,f7742⟩,⟨s7749,f7749⟩] seg7750 valid7750

theorem f7751 : RowForcing.Closed 15 s7751 :=
  checked [⟨s7716,f7716⟩,⟨s7735,f7735⟩,⟨s7750,f7750⟩] seg7751 valid7751

theorem f7752 : RowForcing.Closed 15 s7752 :=
  checked [⟨s7751,f7751⟩] seg7752 valid7752

theorem f7753 : RowForcing.Closed 15 s7753 :=
  checked [] seg7753 valid7753

theorem f7754 : RowForcing.Closed 15 s7754 :=
  checked [⟨s7753,f7753⟩] seg7754 valid7754

theorem f7755 : RowForcing.Closed 15 s7755 :=
  checked [⟨s7754,f7754⟩] seg7755 valid7755

theorem f7756 : RowForcing.Closed 15 s7756 :=
  checked [⟨s7754,f7754⟩,⟨s7755,f7755⟩] seg7756 valid7756

theorem f7757 : RowForcing.Closed 15 s7757 :=
  checked [⟨s7716,f7716⟩,⟨s7756,f7756⟩] seg7757 valid7757

theorem f7758 : RowForcing.Closed 15 s7758 :=
  checked [⟨s7757,f7757⟩] seg7758 valid7758

theorem f7759 : RowForcing.Closed 15 s7759 :=
  checked [⟨s7758,f7758⟩] seg7759 valid7759

theorem f7760 : RowForcing.Closed 15 s7760 :=
  checked [⟨s7758,f7758⟩,⟨s7759,f7759⟩] seg7760 valid7760

theorem f7761 : RowForcing.Closed 15 s7761 :=
  checked [⟨s7716,f7716⟩,⟨s7757,f7757⟩,⟨s7760,f7760⟩] seg7761 valid7761

theorem f7762 : RowForcing.Closed 15 s7762 :=
  checked [⟨s7752,f7752⟩,⟨s7365,f7365⟩,⟨s7761,f7761⟩] seg7762 valid7762

theorem f7763 : RowForcing.Closed 15 s7763 :=
  checked [⟨s7752,f7752⟩,⟨s7365,f7365⟩,⟨s7762,f7762⟩] seg7763 valid7763

theorem f7764 : RowForcing.Closed 15 s7764 :=
  checked [] seg7764 valid7764

theorem f7765 : RowForcing.Closed 15 s7765 :=
  checked [⟨s7764,f7764⟩] seg7765 valid7765

theorem f7766 : RowForcing.Closed 15 s7766 :=
  checked [⟨s7765,f7765⟩] seg7766 valid7766

theorem f7767 : RowForcing.Closed 15 s7767 :=
  checked [⟨s7683,f7683⟩,⟨s7716,f7716⟩,⟨s7766,f7766⟩] seg7767 valid7767

theorem f7768 : RowForcing.Closed 15 s7768 :=
  checked [⟨s7767,f7767⟩] seg7768 valid7768

theorem f7769 : RowForcing.Closed 15 s7769 :=
  checked [] seg7769 valid7769

theorem f7770 : RowForcing.Closed 15 s7770 :=
  checked [⟨s7769,f7769⟩] seg7770 valid7770

theorem f7771 : RowForcing.Closed 15 s7771 :=
  checked [⟨s7768,f7768⟩,⟨s7770,f7770⟩] seg7771 valid7771

theorem f7772 : RowForcing.Closed 15 s7772 :=
  checked [⟨s7768,f7768⟩,⟨s7771,f7771⟩] seg7772 valid7772

theorem f7773 : RowForcing.Closed 15 s7773 :=
  checked [⟨s7768,f7768⟩,⟨s7772,f7772⟩] seg7773 valid7773

theorem f7774 : RowForcing.Closed 15 s7774 :=
  checked [⟨s7768,f7768⟩,⟨s7773,f7773⟩] seg7774 valid7774

theorem f7775 : RowForcing.Closed 15 s7775 :=
  checked [⟨s7774,f7774⟩] seg7775 valid7775

theorem f7776 : RowForcing.Closed 15 s7776 :=
  checked [⟨s7775,f7775⟩] seg7776 valid7776

theorem f7777 : RowForcing.Closed 15 s7777 :=
  checked [⟨s7775,f7775⟩,⟨s7776,f7776⟩] seg7777 valid7777

theorem f7778 : RowForcing.Closed 15 s7778 :=
  checked [⟨s7716,f7716⟩,⟨s7774,f7774⟩,⟨s7777,f7777⟩] seg7778 valid7778

theorem f7779 : RowForcing.Closed 15 s7779 :=
  checked [⟨s7716,f7716⟩,⟨s7778,f7778⟩] seg7779 valid7779

theorem f7780 : RowForcing.Closed 15 s7780 :=
  checked [⟨s7779,f7779⟩] seg7780 valid7780

theorem f7781 : RowForcing.Closed 15 s7781 :=
  checked [⟨s7780,f7780⟩] seg7781 valid7781

theorem f7782 : RowForcing.Closed 15 s7782 :=
  checked [⟨s7780,f7780⟩,⟨s7781,f7781⟩] seg7782 valid7782

theorem f7783 : RowForcing.Closed 15 s7783 :=
  checked [⟨s7716,f7716⟩,⟨s7779,f7779⟩,⟨s7782,f7782⟩] seg7783 valid7783

theorem f7784 : RowForcing.Closed 15 s7784 :=
  checked [⟨s7359,f7359⟩,⟨s7763,f7763⟩,⟨s7783,f7783⟩] seg7784 valid7784

theorem f7785 : RowForcing.Closed 15 s7785 :=
  checked [⟨s7716,f7716⟩,⟨s7784,f7784⟩] seg7785 valid7785

theorem f7786 : RowForcing.Closed 15 s7786 :=
  checked [⟨s7683,f7683⟩,⟨s7716,f7716⟩,⟨s7785,f7785⟩] seg7786 valid7786

theorem f7787 : RowForcing.Closed 15 s7787 :=
  checked [⟨s7786,f7786⟩] seg7787 valid7787

theorem f7788 : RowForcing.Closed 15 s7788 :=
  checked [⟨s7787,f7787⟩] seg7788 valid7788

theorem f7789 : RowForcing.Closed 15 s7789 :=
  checked [] seg7789 valid7789

theorem f7790 : RowForcing.Closed 15 s7790 :=
  checked [⟨s7789,f7789⟩] seg7790 valid7790

theorem f7791 : RowForcing.Closed 15 s7791 :=
  checked [⟨s7788,f7788⟩,⟨s7790,f7790⟩] seg7791 valid7791

theorem f7792 : RowForcing.Closed 15 s7792 :=
  checked [] seg7792 valid7792

theorem f7793 : RowForcing.Closed 15 s7793 :=
  checked [] seg7793 valid7793

theorem f7794 : RowForcing.Closed 15 s7794 :=
  checked [⟨s7793,f7793⟩] seg7794 valid7794

theorem f7795 : RowForcing.Closed 15 s7795 :=
  checked [⟨s7788,f7788⟩,⟨s7794,f7794⟩] seg7795 valid7795

theorem f7796 : RowForcing.Closed 15 s7796 :=
  checked [⟨s7683,f7683⟩,⟨s7795,f7795⟩] seg7796 valid7796

theorem f7797 : RowForcing.Closed 15 s7797 :=
  checked [⟨s7796,f7796⟩] seg7797 valid7797

theorem f7798 : RowForcing.Closed 15 s7798 :=
  checked [⟨s7683,f7683⟩,⟨s7797,f7797⟩] seg7798 valid7798

theorem f7799 : RowForcing.Closed 15 s7799 :=
  checked [⟨s7792,f7792⟩,⟨s7798,f7798⟩] seg7799 valid7799

theorem f7800 : RowForcing.Closed 15 s7800 :=
  checked [⟨s7683,f7683⟩,⟨s7799,f7799⟩] seg7800 valid7800

theorem f7801 : RowForcing.Closed 15 s7801 :=
  checked [⟨s7792,f7792⟩,⟨s7800,f7800⟩] seg7801 valid7801

theorem f7802 : RowForcing.Closed 15 s7802 :=
  checked [⟨s7788,f7788⟩,⟨s7801,f7801⟩] seg7802 valid7802

theorem f7803 : RowForcing.Closed 15 s7803 :=
  checked [⟨s7683,f7683⟩,⟨s7788,f7788⟩,⟨s7802,f7802⟩] seg7803 valid7803

theorem f7804 : RowForcing.Closed 15 s7804 :=
  checked [⟨s7788,f7788⟩,⟨s7803,f7803⟩] seg7804 valid7804

theorem f7805 : RowForcing.Closed 15 s7805 :=
  checked [⟨s7683,f7683⟩,⟨s7788,f7788⟩,⟨s7804,f7804⟩] seg7805 valid7805

theorem f7806 : RowForcing.Closed 15 s7806 :=
  checked [⟨s7788,f7788⟩,⟨s7805,f7805⟩] seg7806 valid7806

theorem f7807 : RowForcing.Closed 15 s7807 :=
  checked [⟨s7788,f7788⟩,⟨s7806,f7806⟩] seg7807 valid7807

theorem f7808 : RowForcing.Closed 15 s7808 :=
  checked [⟨s7683,f7683⟩,⟨s7807,f7807⟩] seg7808 valid7808

theorem f7809 : RowForcing.Closed 15 s7809 :=
  checked [⟨s7139,f7139⟩,⟨s7683,f7683⟩,⟨s7808,f7808⟩] seg7809 valid7809

theorem f7810 : RowForcing.Closed 15 s7810 :=
  checked [⟨s7139,f7139⟩,⟨s7809,f7809⟩] seg7810 valid7810

theorem f7811 : RowForcing.Closed 15 s7811 :=
  checked [] seg7811 valid7811

theorem f7812 : RowForcing.Closed 15 s7812 :=
  checked [⟨s7811,f7811⟩] seg7812 valid7812

theorem f7813 : RowForcing.Closed 15 s7813 :=
  checked [⟨s7812,f7812⟩] seg7813 valid7813

theorem f7814 : RowForcing.Closed 15 s7814 :=
  checked [⟨s7813,f7813⟩] seg7814 valid7814

theorem f7815 : RowForcing.Closed 15 s7815 :=
  checked [] seg7815 valid7815

theorem f7816 : RowForcing.Closed 15 s7816 :=
  checked [⟨s7815,f7815⟩] seg7816 valid7816

theorem f7817 : RowForcing.Closed 15 s7817 :=
  checked [⟨s7814,f7814⟩,⟨s7816,f7816⟩] seg7817 valid7817

theorem f7818 : RowForcing.Closed 15 s7818 :=
  checked [⟨s7139,f7139⟩,⟨s7810,f7810⟩,⟨s7817,f7817⟩] seg7818 valid7818

theorem f7819 : RowForcing.Closed 15 s7819 :=
  checked [⟨s7818,f7818⟩] seg7819 valid7819

theorem f7820 : RowForcing.Closed 15 s7820 :=
  checked [] seg7820 valid7820

theorem f7821 : RowForcing.Closed 15 s7821 :=
  checked [⟨s7683,f7683⟩,⟨s7791,f7791⟩,⟨s7820,f7820⟩] seg7821 valid7821

theorem f7822 : RowForcing.Closed 15 s7822 :=
  checked [⟨s7821,f7821⟩] seg7822 valid7822

theorem f7823 : RowForcing.Closed 15 s7823 :=
  checked [⟨s7683,f7683⟩,⟨s7788,f7788⟩,⟨s7822,f7822⟩] seg7823 valid7823

end ErdosGyarfas.Rows.K15
