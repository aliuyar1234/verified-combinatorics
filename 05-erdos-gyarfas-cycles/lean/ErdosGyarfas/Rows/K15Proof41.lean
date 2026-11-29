import ErdosGyarfas.Rows.K15Data41
import ErdosGyarfas.Rows.K15Proof40

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f8703 : RowForcing.Closed 15 s8703 :=
  checked [] seg8703 valid8703

theorem f8704 : RowForcing.Closed 15 s8704 :=
  checked [] seg8704 valid8704

theorem f8705 : RowForcing.Closed 15 s8705 :=
  checked [⟨s8704,f8704⟩] seg8705 valid8705

theorem f8706 : RowForcing.Closed 15 s8706 :=
  checked [⟨s8705,f8705⟩] seg8706 valid8706

theorem f8707 : RowForcing.Closed 15 s8707 :=
  checked [] seg8707 valid8707

theorem f8708 : RowForcing.Closed 15 s8708 :=
  checked [⟨s8707,f8707⟩] seg8708 valid8708

theorem f8709 : RowForcing.Closed 15 s8709 :=
  checked [⟨s8706,f8706⟩,⟨s8703,f8703⟩,⟨s8708,f8708⟩] seg8709 valid8709

theorem f8710 : RowForcing.Closed 15 s8710 :=
  checked [⟨s8703,f8703⟩,⟨s8709,f8709⟩] seg8710 valid8710

theorem f8711 : RowForcing.Closed 15 s8711 :=
  checked [⟨s8710,f8710⟩] seg8711 valid8711

theorem f8712 : RowForcing.Closed 15 s8712 :=
  checked [⟨s8711,f8711⟩] seg8712 valid8712

theorem f8713 : RowForcing.Closed 15 s8713 :=
  checked [] seg8713 valid8713

theorem f8714 : RowForcing.Closed 15 s8714 :=
  checked [] seg8714 valid8714

theorem f8715 : RowForcing.Closed 15 s8715 :=
  checked [⟨s8714,f8714⟩] seg8715 valid8715

theorem f8716 : RowForcing.Closed 15 s8716 :=
  checked [⟨s8715,f8715⟩] seg8716 valid8716

theorem f8717 : RowForcing.Closed 15 s8717 :=
  checked [] seg8717 valid8717

theorem f8718 : RowForcing.Closed 15 s8718 :=
  checked [⟨s8717,f8717⟩] seg8718 valid8718

theorem f8719 : RowForcing.Closed 15 s8719 :=
  checked [⟨s8716,f8716⟩,⟨s8713,f8713⟩,⟨s8718,f8718⟩] seg8719 valid8719

theorem f8720 : RowForcing.Closed 15 s8720 :=
  checked [⟨s8713,f8713⟩,⟨s8719,f8719⟩] seg8720 valid8720

theorem f8721 : RowForcing.Closed 15 s8721 :=
  checked [⟨s8720,f8720⟩] seg8721 valid8721

theorem f8722 : RowForcing.Closed 15 s8722 :=
  checked [⟨s8721,f8721⟩] seg8722 valid8722

theorem f8723 : RowForcing.Closed 15 s8723 :=
  checked [] seg8723 valid8723

theorem f8724 : RowForcing.Closed 15 s8724 :=
  checked [] seg8724 valid8724

theorem f8725 : RowForcing.Closed 15 s8725 :=
  checked [⟨s8724,f8724⟩] seg8725 valid8725

theorem f8726 : RowForcing.Closed 15 s8726 :=
  checked [⟨s8725,f8725⟩] seg8726 valid8726

theorem f8727 : RowForcing.Closed 15 s8727 :=
  checked [] seg8727 valid8727

theorem f8728 : RowForcing.Closed 15 s8728 :=
  checked [⟨s8727,f8727⟩] seg8728 valid8728

theorem f8729 : RowForcing.Closed 15 s8729 :=
  checked [⟨s8726,f8726⟩,⟨s8723,f8723⟩,⟨s8728,f8728⟩] seg8729 valid8729

theorem f8730 : RowForcing.Closed 15 s8730 :=
  checked [⟨s8723,f8723⟩,⟨s8729,f8729⟩] seg8730 valid8730

theorem f8731 : RowForcing.Closed 15 s8731 :=
  checked [⟨s8722,f8722⟩,⟨s8730,f8730⟩] seg8731 valid8731

theorem f8732 : RowForcing.Closed 15 s8732 :=
  checked [⟨s8712,f8712⟩,⟨s8722,f8722⟩,⟨s8731,f8731⟩] seg8732 valid8732

theorem f8733 : RowForcing.Closed 15 s8733 :=
  checked [⟨s8712,f8712⟩,⟨s8732,f8732⟩] seg8733 valid8733

theorem f8734 : RowForcing.Closed 15 s8734 :=
  checked [⟨s8733,f8733⟩] seg8734 valid8734

theorem f8735 : RowForcing.Closed 15 s8735 :=
  checked [⟨s8734,f8734⟩] seg8735 valid8735

theorem f8736 : RowForcing.Closed 15 s8736 :=
  checked [] seg8736 valid8736

theorem f8737 : RowForcing.Closed 15 s8737 :=
  checked [] seg8737 valid8737

theorem f8738 : RowForcing.Closed 15 s8738 :=
  checked [⟨s8737,f8737⟩] seg8738 valid8738

theorem f8739 : RowForcing.Closed 15 s8739 :=
  checked [⟨s8738,f8738⟩] seg8739 valid8739

theorem f8740 : RowForcing.Closed 15 s8740 :=
  checked [] seg8740 valid8740

theorem f8741 : RowForcing.Closed 15 s8741 :=
  checked [⟨s8740,f8740⟩] seg8741 valid8741

theorem f8742 : RowForcing.Closed 15 s8742 :=
  checked [⟨s8739,f8739⟩,⟨s8736,f8736⟩,⟨s8741,f8741⟩] seg8742 valid8742

theorem f8743 : RowForcing.Closed 15 s8743 :=
  checked [⟨s8736,f8736⟩,⟨s8742,f8742⟩] seg8743 valid8743

theorem f8744 : RowForcing.Closed 15 s8744 :=
  checked [⟨s8743,f8743⟩] seg8744 valid8744

theorem f8745 : RowForcing.Closed 15 s8745 :=
  checked [⟨s8744,f8744⟩] seg8745 valid8745

theorem f8746 : RowForcing.Closed 15 s8746 :=
  checked [] seg8746 valid8746

theorem f8747 : RowForcing.Closed 15 s8747 :=
  checked [] seg8747 valid8747

theorem f8748 : RowForcing.Closed 15 s8748 :=
  checked [⟨s8747,f8747⟩] seg8748 valid8748

theorem f8749 : RowForcing.Closed 15 s8749 :=
  checked [⟨s8748,f8748⟩] seg8749 valid8749

theorem f8750 : RowForcing.Closed 15 s8750 :=
  checked [] seg8750 valid8750

theorem f8751 : RowForcing.Closed 15 s8751 :=
  checked [⟨s8750,f8750⟩] seg8751 valid8751

theorem f8752 : RowForcing.Closed 15 s8752 :=
  checked [⟨s8749,f8749⟩,⟨s8746,f8746⟩,⟨s8751,f8751⟩] seg8752 valid8752

theorem f8753 : RowForcing.Closed 15 s8753 :=
  checked [⟨s8746,f8746⟩,⟨s8752,f8752⟩] seg8753 valid8753

theorem f8754 : RowForcing.Closed 15 s8754 :=
  checked [⟨s8745,f8745⟩,⟨s8753,f8753⟩] seg8754 valid8754

theorem f8755 : RowForcing.Closed 15 s8755 :=
  checked [⟨s8735,f8735⟩,⟨s8745,f8745⟩,⟨s8754,f8754⟩] seg8755 valid8755

theorem f8756 : RowForcing.Closed 15 s8756 :=
  checked [⟨s8755,f8755⟩] seg8756 valid8756

theorem f8757 : RowForcing.Closed 15 s8757 :=
  checked [⟨s8756,f8756⟩] seg8757 valid8757

theorem f8758 : RowForcing.Closed 15 s8758 :=
  checked [] seg8758 valid8758

theorem f8759 : RowForcing.Closed 15 s8759 :=
  checked [] seg8759 valid8759

theorem f8760 : RowForcing.Closed 15 s8760 :=
  checked [⟨s8759,f8759⟩] seg8760 valid8760

theorem f8761 : RowForcing.Closed 15 s8761 :=
  checked [⟨s8760,f8760⟩] seg8761 valid8761

theorem f8762 : RowForcing.Closed 15 s8762 :=
  checked [] seg8762 valid8762

theorem f8763 : RowForcing.Closed 15 s8763 :=
  checked [⟨s8762,f8762⟩] seg8763 valid8763

theorem f8764 : RowForcing.Closed 15 s8764 :=
  checked [⟨s8761,f8761⟩,⟨s8758,f8758⟩,⟨s8763,f8763⟩] seg8764 valid8764

theorem f8765 : RowForcing.Closed 15 s8765 :=
  checked [⟨s8758,f8758⟩,⟨s8764,f8764⟩] seg8765 valid8765

theorem f8766 : RowForcing.Closed 15 s8766 :=
  checked [⟨s8757,f8757⟩,⟨s8765,f8765⟩] seg8766 valid8766

theorem f8767 : RowForcing.Closed 15 s8767 :=
  checked [⟨s8757,f8757⟩,⟨s8766,f8766⟩] seg8767 valid8767

theorem f8768 : RowForcing.Closed 15 s8768 :=
  checked [⟨s8735,f8735⟩,⟨s8757,f8757⟩,⟨s8767,f8767⟩] seg8768 valid8768

theorem f8769 : RowForcing.Closed 15 s8769 :=
  checked [⟨s8735,f8735⟩,⟨s8757,f8757⟩,⟨s8768,f8768⟩] seg8769 valid8769

theorem f8770 : RowForcing.Closed 15 s8770 :=
  checked [⟨s8735,f8735⟩,⟨s8769,f8769⟩] seg8770 valid8770

theorem f8771 : RowForcing.Closed 15 s8771 :=
  checked [⟨s8735,f8735⟩,⟨s8770,f8770⟩] seg8771 valid8771

theorem f8772 : RowForcing.Closed 15 s8772 :=
  checked [⟨s8771,f8771⟩] seg8772 valid8772

theorem f8773 : RowForcing.Closed 15 s8773 :=
  checked [] seg8773 valid8773

theorem f8774 : RowForcing.Closed 15 s8774 :=
  checked [] seg8774 valid8774

theorem f8775 : RowForcing.Closed 15 s8775 :=
  checked [⟨s8774,f8774⟩] seg8775 valid8775

theorem f8776 : RowForcing.Closed 15 s8776 :=
  checked [⟨s8775,f8775⟩] seg8776 valid8776

theorem f8777 : RowForcing.Closed 15 s8777 :=
  checked [] seg8777 valid8777

theorem f8778 : RowForcing.Closed 15 s8778 :=
  checked [⟨s8777,f8777⟩] seg8778 valid8778

theorem f8779 : RowForcing.Closed 15 s8779 :=
  checked [⟨s8776,f8776⟩,⟨s8773,f8773⟩,⟨s8778,f8778⟩] seg8779 valid8779

theorem f8780 : RowForcing.Closed 15 s8780 :=
  checked [⟨s8773,f8773⟩,⟨s8779,f8779⟩] seg8780 valid8780

theorem f8781 : RowForcing.Closed 15 s8781 :=
  checked [⟨s8780,f8780⟩] seg8781 valid8781

theorem f8782 : RowForcing.Closed 15 s8782 :=
  checked [⟨s8781,f8781⟩] seg8782 valid8782

theorem f8783 : RowForcing.Closed 15 s8783 :=
  checked [] seg8783 valid8783

theorem f8784 : RowForcing.Closed 15 s8784 :=
  checked [⟨s8783,f8783⟩] seg8784 valid8784

theorem f8785 : RowForcing.Closed 15 s8785 :=
  checked [⟨s8784,f8784⟩] seg8785 valid8785

theorem f8786 : RowForcing.Closed 15 s8786 :=
  checked [⟨s8785,f8785⟩] seg8786 valid8786

theorem f8787 : RowForcing.Closed 15 s8787 :=
  checked [] seg8787 valid8787

theorem f8788 : RowForcing.Closed 15 s8788 :=
  checked [] seg8788 valid8788

theorem f8789 : RowForcing.Closed 15 s8789 :=
  checked [⟨s8788,f8788⟩] seg8789 valid8789

theorem f8790 : RowForcing.Closed 15 s8790 :=
  checked [⟨s8789,f8789⟩] seg8790 valid8790

theorem f8791 : RowForcing.Closed 15 s8791 :=
  checked [] seg8791 valid8791

theorem f8792 : RowForcing.Closed 15 s8792 :=
  checked [⟨s8791,f8791⟩] seg8792 valid8792

theorem f8793 : RowForcing.Closed 15 s8793 :=
  checked [⟨s8790,f8790⟩,⟨s8787,f8787⟩,⟨s8792,f8792⟩] seg8793 valid8793

theorem f8794 : RowForcing.Closed 15 s8794 :=
  checked [⟨s8787,f8787⟩,⟨s8793,f8793⟩] seg8794 valid8794

theorem f8795 : RowForcing.Closed 15 s8795 :=
  checked [⟨s8782,f8782⟩,⟨s8786,f8786⟩,⟨s8794,f8794⟩] seg8795 valid8795

theorem f8796 : RowForcing.Closed 15 s8796 :=
  checked [⟨s8782,f8782⟩,⟨s8795,f8795⟩] seg8796 valid8796

theorem f8797 : RowForcing.Closed 15 s8797 :=
  checked [⟨s8772,f8772⟩,⟨s8796,f8796⟩] seg8797 valid8797

theorem f8798 : RowForcing.Closed 15 s8798 :=
  checked [⟨s8797,f8797⟩] seg8798 valid8798

theorem f8799 : RowForcing.Closed 15 s8799 :=
  checked [⟨s8798,f8798⟩] seg8799 valid8799

theorem f8800 : RowForcing.Closed 15 s8800 :=
  checked [⟨s8799,f8799⟩] seg8800 valid8800

theorem f8801 : RowForcing.Closed 15 s8801 :=
  checked [⟨s8800,f8800⟩] seg8801 valid8801

theorem f8802 : RowForcing.Closed 15 s8802 :=
  checked [⟨s8801,f8801⟩] seg8802 valid8802

theorem f8803 : RowForcing.Closed 15 s8803 :=
  checked [] seg8803 valid8803

theorem f8804 : RowForcing.Closed 15 s8804 :=
  checked [] seg8804 valid8804

theorem f8805 : RowForcing.Closed 15 s8805 :=
  checked [] seg8805 valid8805

theorem f8806 : RowForcing.Closed 15 s8806 :=
  checked [] seg8806 valid8806

theorem f8807 : RowForcing.Closed 15 s8807 :=
  checked [⟨s8806,f8806⟩] seg8807 valid8807

theorem f8808 : RowForcing.Closed 15 s8808 :=
  checked [⟨s8807,f8807⟩] seg8808 valid8808

theorem f8809 : RowForcing.Closed 15 s8809 :=
  checked [] seg8809 valid8809

theorem f8810 : RowForcing.Closed 15 s8810 :=
  checked [⟨s8809,f8809⟩] seg8810 valid8810

theorem f8811 : RowForcing.Closed 15 s8811 :=
  checked [⟨s8808,f8808⟩,⟨s8810,f8810⟩] seg8811 valid8811

theorem f8812 : RowForcing.Closed 15 s8812 :=
  checked [⟨s8808,f8808⟩,⟨s8805,f8805⟩,⟨s8811,f8811⟩] seg8812 valid8812

theorem f8813 : RowForcing.Closed 15 s8813 :=
  checked [⟨s8805,f8805⟩,⟨s8812,f8812⟩] seg8813 valid8813

theorem f8814 : RowForcing.Closed 15 s8814 :=
  checked [⟨s8813,f8813⟩] seg8814 valid8814

theorem f8815 : RowForcing.Closed 15 s8815 :=
  checked [⟨s8814,f8814⟩] seg8815 valid8815

theorem f8816 : RowForcing.Closed 15 s8816 :=
  checked [] seg8816 valid8816

theorem f8817 : RowForcing.Closed 15 s8817 :=
  checked [⟨s8816,f8816⟩] seg8817 valid8817

theorem f8818 : RowForcing.Closed 15 s8818 :=
  checked [⟨s8817,f8817⟩] seg8818 valid8818

theorem f8819 : RowForcing.Closed 15 s8819 :=
  checked [⟨s8818,f8818⟩] seg8819 valid8819

theorem f8820 : RowForcing.Closed 15 s8820 :=
  checked [⟨s8814,f8814⟩,⟨s8815,f8815⟩,⟨s8819,f8819⟩] seg8820 valid8820

theorem f8821 : RowForcing.Closed 15 s8821 :=
  checked [⟨s8803,f8803⟩,⟨s8804,f8804⟩,⟨s8820,f8820⟩] seg8821 valid8821

theorem f8822 : RowForcing.Closed 15 s8822 :=
  checked [⟨s8821,f8821⟩] seg8822 valid8822

theorem f8823 : RowForcing.Closed 15 s8823 :=
  checked [⟨s8822,f8822⟩] seg8823 valid8823

theorem f8824 : RowForcing.Closed 15 s8824 :=
  checked [] seg8824 valid8824

theorem f8825 : RowForcing.Closed 15 s8825 :=
  checked [] seg8825 valid8825

theorem f8826 : RowForcing.Closed 15 s8826 :=
  checked [] seg8826 valid8826

theorem f8827 : RowForcing.Closed 15 s8827 :=
  checked [⟨s8826,f8826⟩] seg8827 valid8827

theorem f8828 : RowForcing.Closed 15 s8828 :=
  checked [⟨s8827,f8827⟩] seg8828 valid8828

theorem f8829 : RowForcing.Closed 15 s8829 :=
  checked [⟨s8828,f8828⟩] seg8829 valid8829

theorem f8830 : RowForcing.Closed 15 s8830 :=
  checked [] seg8830 valid8830

theorem f8831 : RowForcing.Closed 15 s8831 :=
  checked [⟨s8830,f8830⟩] seg8831 valid8831

theorem f8832 : RowForcing.Closed 15 s8832 :=
  checked [⟨s8831,f8831⟩] seg8832 valid8832

theorem f8833 : RowForcing.Closed 15 s8833 :=
  checked [] seg8833 valid8833

theorem f8834 : RowForcing.Closed 15 s8834 :=
  checked [⟨s8833,f8833⟩] seg8834 valid8834

theorem f8835 : RowForcing.Closed 15 s8835 :=
  checked [⟨s8832,f8832⟩,⟨s8834,f8834⟩] seg8835 valid8835

theorem f8836 : RowForcing.Closed 15 s8836 :=
  checked [⟨s8835,f8835⟩] seg8836 valid8836

theorem f8837 : RowForcing.Closed 15 s8837 :=
  checked [⟨s8836,f8836⟩] seg8837 valid8837

theorem f8838 : RowForcing.Closed 15 s8838 :=
  checked [⟨s8837,f8837⟩] seg8838 valid8838

theorem f8839 : RowForcing.Closed 15 s8839 :=
  checked [⟨s8838,f8838⟩] seg8839 valid8839

theorem f8840 : RowForcing.Closed 15 s8840 :=
  checked [⟨s8839,f8839⟩] seg8840 valid8840

theorem f8841 : RowForcing.Closed 15 s8841 :=
  checked [⟨s8829,f8829⟩,⟨s8839,f8839⟩,⟨s8840,f8840⟩] seg8841 valid8841

theorem f8842 : RowForcing.Closed 15 s8842 :=
  checked [⟨s8829,f8829⟩,⟨s8841,f8841⟩] seg8842 valid8842

theorem f8843 : RowForcing.Closed 15 s8843 :=
  checked [⟨s8829,f8829⟩,⟨s8842,f8842⟩] seg8843 valid8843

theorem f8844 : RowForcing.Closed 15 s8844 :=
  checked [⟨s8829,f8829⟩,⟨s8843,f8843⟩] seg8844 valid8844

theorem f8845 : RowForcing.Closed 15 s8845 :=
  checked [⟨s8829,f8829⟩,⟨s8844,f8844⟩] seg8845 valid8845

theorem f8846 : RowForcing.Closed 15 s8846 :=
  checked [⟨s8845,f8845⟩] seg8846 valid8846

theorem f8847 : RowForcing.Closed 15 s8847 :=
  checked [⟨s8846,f8846⟩] seg8847 valid8847

theorem f8848 : RowForcing.Closed 15 s8848 :=
  checked [] seg8848 valid8848

theorem f8849 : RowForcing.Closed 15 s8849 :=
  checked [⟨s8848,f8848⟩] seg8849 valid8849

theorem f8850 : RowForcing.Closed 15 s8850 :=
  checked [⟨s8849,f8849⟩] seg8850 valid8850

theorem f8851 : RowForcing.Closed 15 s8851 :=
  checked [⟨s8850,f8850⟩] seg8851 valid8851

theorem f8852 : RowForcing.Closed 15 s8852 :=
  checked [] seg8852 valid8852

theorem f8853 : RowForcing.Closed 15 s8853 :=
  checked [⟨s8852,f8852⟩] seg8853 valid8853

theorem f8854 : RowForcing.Closed 15 s8854 :=
  checked [⟨s8853,f8853⟩] seg8854 valid8854

theorem f8855 : RowForcing.Closed 15 s8855 :=
  checked [] seg8855 valid8855

theorem f8856 : RowForcing.Closed 15 s8856 :=
  checked [⟨s8855,f8855⟩] seg8856 valid8856

theorem f8857 : RowForcing.Closed 15 s8857 :=
  checked [⟨s8854,f8854⟩,⟨s8856,f8856⟩] seg8857 valid8857

theorem f8858 : RowForcing.Closed 15 s8858 :=
  checked [⟨s8857,f8857⟩] seg8858 valid8858

theorem f8859 : RowForcing.Closed 15 s8859 :=
  checked [⟨s8858,f8858⟩] seg8859 valid8859

theorem f8860 : RowForcing.Closed 15 s8860 :=
  checked [⟨s8859,f8859⟩] seg8860 valid8860

theorem f8861 : RowForcing.Closed 15 s8861 :=
  checked [⟨s8860,f8860⟩] seg8861 valid8861

theorem f8862 : RowForcing.Closed 15 s8862 :=
  checked [⟨s8861,f8861⟩] seg8862 valid8862

theorem f8863 : RowForcing.Closed 15 s8863 :=
  checked [⟨s8851,f8851⟩,⟨s8861,f8861⟩,⟨s8862,f8862⟩] seg8863 valid8863

theorem f8864 : RowForcing.Closed 15 s8864 :=
  checked [⟨s8851,f8851⟩,⟨s8863,f8863⟩] seg8864 valid8864

theorem f8865 : RowForcing.Closed 15 s8865 :=
  checked [⟨s8851,f8851⟩,⟨s8864,f8864⟩] seg8865 valid8865

theorem f8866 : RowForcing.Closed 15 s8866 :=
  checked [⟨s8865,f8865⟩] seg8866 valid8866

theorem f8867 : RowForcing.Closed 15 s8867 :=
  checked [⟨s8866,f8866⟩] seg8867 valid8867

theorem f8868 : RowForcing.Closed 15 s8868 :=
  checked [] seg8868 valid8868

theorem f8869 : RowForcing.Closed 15 s8869 :=
  checked [⟨s8868,f8868⟩] seg8869 valid8869

theorem f8870 : RowForcing.Closed 15 s8870 :=
  checked [⟨s8869,f8869⟩] seg8870 valid8870

theorem f8871 : RowForcing.Closed 15 s8871 :=
  checked [⟨s8867,f8867⟩,⟨s8869,f8869⟩,⟨s8870,f8870⟩] seg8871 valid8871

theorem f8872 : RowForcing.Closed 15 s8872 :=
  checked [⟨s8871,f8871⟩] seg8872 valid8872

theorem f8873 : RowForcing.Closed 15 s8873 :=
  checked [⟨s8867,f8867⟩,⟨s8871,f8871⟩,⟨s8872,f8872⟩] seg8873 valid8873

theorem f8874 : RowForcing.Closed 15 s8874 :=
  checked [⟨s8867,f8867⟩,⟨s8873,f8873⟩] seg8874 valid8874

theorem f8875 : RowForcing.Closed 15 s8875 :=
  checked [⟨s8847,f8847⟩,⟨s8867,f8867⟩,⟨s8874,f8874⟩] seg8875 valid8875

theorem f8876 : RowForcing.Closed 15 s8876 :=
  checked [⟨s8867,f8867⟩,⟨s8875,f8875⟩] seg8876 valid8876

theorem f8877 : RowForcing.Closed 15 s8877 :=
  checked [⟨s8847,f8847⟩,⟨s8876,f8876⟩] seg8877 valid8877

theorem f8878 : RowForcing.Closed 15 s8878 :=
  checked [⟨s8877,f8877⟩] seg8878 valid8878

theorem f8879 : RowForcing.Closed 15 s8879 :=
  checked [⟨s8878,f8878⟩] seg8879 valid8879

theorem f8880 : RowForcing.Closed 15 s8880 :=
  checked [] seg8880 valid8880

theorem f8881 : RowForcing.Closed 15 s8881 :=
  checked [] seg8881 valid8881

theorem f8882 : RowForcing.Closed 15 s8882 :=
  checked [⟨s8880,f8880⟩,⟨s8881,f8881⟩] seg8882 valid8882

theorem f8883 : RowForcing.Closed 15 s8883 :=
  checked [⟨s8882,f8882⟩] seg8883 valid8883

end ErdosGyarfas.Rows.K15
