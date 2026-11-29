import ErdosGyarfas.Rows.K15Data15
import ErdosGyarfas.Rows.K15Proof14

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f2702 : RowForcing.Closed 15 s2702 :=
  checked [] seg2702 valid2702

theorem f2703 : RowForcing.Closed 15 s2703 :=
  checked [] seg2703 valid2703

theorem f2704 : RowForcing.Closed 15 s2704 :=
  checked [⟨s2703,f2703⟩] seg2704 valid2704

theorem f2705 : RowForcing.Closed 15 s2705 :=
  checked [⟨s2704,f2704⟩] seg2705 valid2705

theorem f2706 : RowForcing.Closed 15 s2706 :=
  checked [] seg2706 valid2706

theorem f2707 : RowForcing.Closed 15 s2707 :=
  checked [⟨s2706,f2706⟩] seg2707 valid2707

theorem f2708 : RowForcing.Closed 15 s2708 :=
  checked [⟨s2705,f2705⟩,⟨s2702,f2702⟩,⟨s2707,f2707⟩] seg2708 valid2708

theorem f2709 : RowForcing.Closed 15 s2709 :=
  checked [⟨s2702,f2702⟩,⟨s2708,f2708⟩] seg2709 valid2709

theorem f2710 : RowForcing.Closed 15 s2710 :=
  checked [⟨s2709,f2709⟩] seg2710 valid2710

theorem f2711 : RowForcing.Closed 15 s2711 :=
  checked [⟨s2710,f2710⟩] seg2711 valid2711

theorem f2712 : RowForcing.Closed 15 s2712 :=
  checked [] seg2712 valid2712

theorem f2713 : RowForcing.Closed 15 s2713 :=
  checked [⟨s2711,f2711⟩,⟨s2712,f2712⟩] seg2713 valid2713

theorem f2714 : RowForcing.Closed 15 s2714 :=
  checked [⟨s2657,f2657⟩,⟨s2689,f2689⟩,⟨s2671,f2671⟩,⟨s2701,f2701⟩,⟨s2713,f2713⟩] seg2714 valid2714

theorem f2715 : RowForcing.Closed 15 s2715 :=
  checked [⟨s2657,f2657⟩,⟨s2689,f2689⟩,⟨s2671,f2671⟩,⟨s2714,f2714⟩] seg2715 valid2715

theorem f2716 : RowForcing.Closed 15 s2716 :=
  checked [⟨s2555,f2555⟩,⟨s2657,f2657⟩,⟨s2671,f2671⟩,⟨s2715,f2715⟩] seg2716 valid2716

theorem f2717 : RowForcing.Closed 15 s2717 :=
  checked [⟨s2555,f2555⟩,⟨s2657,f2657⟩,⟨s2716,f2716⟩] seg2717 valid2717

theorem f2718 : RowForcing.Closed 15 s2718 :=
  checked [⟨s1321,f1321⟩,⟨s1326,f1326⟩,⟨s2717,f2717⟩] seg2718 valid2718

theorem f2719 : RowForcing.Closed 15 s2719 :=
  checked [⟨s1282,f1282⟩,⟨s1316,f1316⟩,⟨s2718,f2718⟩] seg2719 valid2719

theorem f2720 : RowForcing.Closed 15 s2720 :=
  checked [] seg2720 valid2720

theorem f2721 : RowForcing.Closed 15 s2721 :=
  checked [⟨s2720,f2720⟩] seg2721 valid2721

theorem f2722 : RowForcing.Closed 15 s2722 :=
  checked [⟨s2721,f2721⟩] seg2722 valid2722

theorem f2723 : RowForcing.Closed 15 s2723 :=
  checked [] seg2723 valid2723

theorem f2724 : RowForcing.Closed 15 s2724 :=
  checked [⟨s2723,f2723⟩] seg2724 valid2724

theorem f2725 : RowForcing.Closed 15 s2725 :=
  checked [⟨s2722,f2722⟩,⟨s2724,f2724⟩] seg2725 valid2725

theorem f2726 : RowForcing.Closed 15 s2726 :=
  checked [⟨s2725,f2725⟩] seg2726 valid2726

theorem f2727 : RowForcing.Closed 15 s2727 :=
  checked [⟨s2726,f2726⟩] seg2727 valid2727

theorem f2728 : RowForcing.Closed 15 s2728 :=
  checked [⟨s2727,f2727⟩] seg2728 valid2728

theorem f2729 : RowForcing.Closed 15 s2729 :=
  checked [] seg2729 valid2729

theorem f2730 : RowForcing.Closed 15 s2730 :=
  checked [⟨s2729,f2729⟩] seg2730 valid2730

theorem f2731 : RowForcing.Closed 15 s2731 :=
  checked [⟨s2730,f2730⟩] seg2731 valid2731

theorem f2732 : RowForcing.Closed 15 s2732 :=
  checked [⟨s2731,f2731⟩] seg2732 valid2732

theorem f2733 : RowForcing.Closed 15 s2733 :=
  checked [⟨s2732,f2732⟩] seg2733 valid2733

theorem f2734 : RowForcing.Closed 15 s2734 :=
  checked [] seg2734 valid2734

theorem f2735 : RowForcing.Closed 15 s2735 :=
  checked [⟨s2734,f2734⟩] seg2735 valid2735

theorem f2736 : RowForcing.Closed 15 s2736 :=
  checked [⟨s2735,f2735⟩] seg2736 valid2736

theorem f2737 : RowForcing.Closed 15 s2737 :=
  checked [⟨s2733,f2733⟩,⟨s2736,f2736⟩] seg2737 valid2737

theorem f2738 : RowForcing.Closed 15 s2738 :=
  checked [⟨s2733,f2733⟩,⟨s2737,f2737⟩] seg2738 valid2738

theorem f2739 : RowForcing.Closed 15 s2739 :=
  checked [⟨s2738,f2738⟩] seg2739 valid2739

theorem f2740 : RowForcing.Closed 15 s2740 :=
  checked [] seg2740 valid2740

theorem f2741 : RowForcing.Closed 15 s2741 :=
  checked [⟨s2740,f2740⟩] seg2741 valid2741

theorem f2742 : RowForcing.Closed 15 s2742 :=
  checked [⟨s2741,f2741⟩] seg2742 valid2742

theorem f2743 : RowForcing.Closed 15 s2743 :=
  checked [⟨s2728,f2728⟩,⟨s2739,f2739⟩,⟨s283,f283⟩,⟨s2742,f2742⟩] seg2743 valid2743

theorem f2744 : RowForcing.Closed 15 s2744 :=
  checked [⟨s2743,f2743⟩] seg2744 valid2744

theorem f2745 : RowForcing.Closed 15 s2745 :=
  checked [⟨s2744,f2744⟩] seg2745 valid2745

theorem f2746 : RowForcing.Closed 15 s2746 :=
  checked [] seg2746 valid2746

theorem f2747 : RowForcing.Closed 15 s2747 :=
  checked [⟨s2746,f2746⟩] seg2747 valid2747

theorem f2748 : RowForcing.Closed 15 s2748 :=
  checked [⟨s2747,f2747⟩] seg2748 valid2748

theorem f2749 : RowForcing.Closed 15 s2749 :=
  checked [⟨s2748,f2748⟩] seg2749 valid2749

theorem f2750 : RowForcing.Closed 15 s2750 :=
  checked [⟨s2749,f2749⟩] seg2750 valid2750

theorem f2751 : RowForcing.Closed 15 s2751 :=
  checked [] seg2751 valid2751

theorem f2752 : RowForcing.Closed 15 s2752 :=
  checked [⟨s2751,f2751⟩] seg2752 valid2752

theorem f2753 : RowForcing.Closed 15 s2753 :=
  checked [⟨s2752,f2752⟩] seg2753 valid2753

theorem f2754 : RowForcing.Closed 15 s2754 :=
  checked [⟨s2753,f2753⟩] seg2754 valid2754

theorem f2755 : RowForcing.Closed 15 s2755 :=
  checked [⟨s2754,f2754⟩] seg2755 valid2755

theorem f2756 : RowForcing.Closed 15 s2756 :=
  checked [⟨s2755,f2755⟩] seg2756 valid2756

theorem f2757 : RowForcing.Closed 15 s2757 :=
  checked [⟨s2756,f2756⟩] seg2757 valid2757

theorem f2758 : RowForcing.Closed 15 s2758 :=
  checked [] seg2758 valid2758

theorem f2759 : RowForcing.Closed 15 s2759 :=
  checked [⟨s862,f862⟩,⟨s2758,f2758⟩] seg2759 valid2759

theorem f2760 : RowForcing.Closed 15 s2760 :=
  checked [⟨s2759,f2759⟩] seg2760 valid2760

theorem f2761 : RowForcing.Closed 15 s2761 :=
  checked [⟨s2760,f2760⟩] seg2761 valid2761

theorem f2762 : RowForcing.Closed 15 s2762 :=
  checked [] seg2762 valid2762

theorem f2763 : RowForcing.Closed 15 s2763 :=
  checked [⟨s868,f868⟩,⟨s2762,f2762⟩] seg2763 valid2763

theorem f2764 : RowForcing.Closed 15 s2764 :=
  checked [⟨s2763,f2763⟩] seg2764 valid2764

theorem f2765 : RowForcing.Closed 15 s2765 :=
  checked [⟨s2764,f2764⟩] seg2765 valid2765

theorem f2766 : RowForcing.Closed 15 s2766 :=
  checked [⟨s2765,f2765⟩] seg2766 valid2766

theorem f2767 : RowForcing.Closed 15 s2767 :=
  checked [] seg2767 valid2767

theorem f2768 : RowForcing.Closed 15 s2768 :=
  checked [] seg2768 valid2768

theorem f2769 : RowForcing.Closed 15 s2769 :=
  checked [⟨s2761,f2761⟩,⟨s2767,f2767⟩,⟨s2768,f2768⟩] seg2769 valid2769

theorem f2770 : RowForcing.Closed 15 s2770 :=
  checked [⟨s2769,f2769⟩] seg2770 valid2770

theorem f2771 : RowForcing.Closed 15 s2771 :=
  checked [⟨s2770,f2770⟩] seg2771 valid2771

theorem f2772 : RowForcing.Closed 15 s2772 :=
  checked [] seg2772 valid2772

theorem f2773 : RowForcing.Closed 15 s2773 :=
  checked [⟨s2772,f2772⟩] seg2773 valid2773

theorem f2774 : RowForcing.Closed 15 s2774 :=
  checked [⟨s2773,f2773⟩] seg2774 valid2774

theorem f2775 : RowForcing.Closed 15 s2775 :=
  checked [] seg2775 valid2775

theorem f2776 : RowForcing.Closed 15 s2776 :=
  checked [⟨s2750,f2750⟩,⟨s2774,f2774⟩,⟨s2775,f2775⟩] seg2776 valid2776

theorem f2777 : RowForcing.Closed 15 s2777 :=
  checked [⟨s2776,f2776⟩] seg2777 valid2777

theorem f2778 : RowForcing.Closed 15 s2778 :=
  checked [] seg2778 valid2778

theorem f2779 : RowForcing.Closed 15 s2779 :=
  checked [] seg2779 valid2779

theorem f2780 : RowForcing.Closed 15 s2780 :=
  checked [⟨s2778,f2778⟩,⟨s2779,f2779⟩] seg2780 valid2780

theorem f2781 : RowForcing.Closed 15 s2781 :=
  checked [] seg2781 valid2781

theorem f2782 : RowForcing.Closed 15 s2782 :=
  checked [⟨s2781,f2781⟩] seg2782 valid2782

theorem f2783 : RowForcing.Closed 15 s2783 :=
  checked [⟨s2782,f2782⟩] seg2783 valid2783

theorem f2784 : RowForcing.Closed 15 s2784 :=
  checked [⟨s2783,f2783⟩] seg2784 valid2784

theorem f2785 : RowForcing.Closed 15 s2785 :=
  checked [] seg2785 valid2785

theorem f2786 : RowForcing.Closed 15 s2786 :=
  checked [⟨s2785,f2785⟩] seg2786 valid2786

theorem f2787 : RowForcing.Closed 15 s2787 :=
  checked [⟨s2786,f2786⟩] seg2787 valid2787

theorem f2788 : RowForcing.Closed 15 s2788 :=
  checked [⟨s2787,f2787⟩] seg2788 valid2788

theorem f2789 : RowForcing.Closed 15 s2789 :=
  checked [] seg2789 valid2789

theorem f2790 : RowForcing.Closed 15 s2790 :=
  checked [⟨s2780,f2780⟩] seg2790 valid2790

theorem f2791 : RowForcing.Closed 15 s2791 :=
  checked [⟨s2790,f2790⟩] seg2791 valid2791

theorem f2792 : RowForcing.Closed 15 s2792 :=
  checked [⟨s2791,f2791⟩] seg2792 valid2792

theorem f2793 : RowForcing.Closed 15 s2793 :=
  checked [⟨s2792,f2792⟩] seg2793 valid2793

theorem f2794 : RowForcing.Closed 15 s2794 :=
  checked [⟨s2780,f2780⟩] seg2794 valid2794

theorem f2795 : RowForcing.Closed 15 s2795 :=
  checked [⟨s2780,f2780⟩] seg2795 valid2795

theorem f2796 : RowForcing.Closed 15 s2796 :=
  checked [⟨s2795,f2795⟩] seg2796 valid2796

theorem f2797 : RowForcing.Closed 15 s2797 :=
  checked [⟨s2793,f2793⟩,⟨s2794,f2794⟩,⟨s2796,f2796⟩] seg2797 valid2797

theorem f2798 : RowForcing.Closed 15 s2798 :=
  checked [⟨s2793,f2793⟩,⟨s2794,f2794⟩,⟨s2797,f2797⟩] seg2798 valid2798

theorem f2799 : RowForcing.Closed 15 s2799 :=
  checked [⟨s2789,f2789⟩,⟨s2798,f2798⟩] seg2799 valid2799

theorem f2800 : RowForcing.Closed 15 s2800 :=
  checked [⟨s2789,f2789⟩,⟨s2799,f2799⟩] seg2800 valid2800

theorem f2801 : RowForcing.Closed 15 s2801 :=
  checked [] seg2801 valid2801

theorem f2802 : RowForcing.Closed 15 s2802 :=
  checked [] seg2802 valid2802

theorem f2803 : RowForcing.Closed 15 s2803 :=
  checked [⟨s2780,f2780⟩] seg2803 valid2803

theorem f2804 : RowForcing.Closed 15 s2804 :=
  checked [⟨s2803,f2803⟩] seg2804 valid2804

theorem f2805 : RowForcing.Closed 15 s2805 :=
  checked [⟨s2802,f2802⟩,⟨s2801,f2801⟩,⟨s2804,f2804⟩] seg2805 valid2805

theorem f2806 : RowForcing.Closed 15 s2806 :=
  checked [⟨s2800,f2800⟩,⟨s868,f868⟩,⟨s2801,f2801⟩,⟨s2805,f2805⟩] seg2806 valid2806

theorem f2807 : RowForcing.Closed 15 s2807 :=
  checked [⟨s2780,f2780⟩] seg2807 valid2807

theorem f2808 : RowForcing.Closed 15 s2808 :=
  checked [⟨s2807,f2807⟩] seg2808 valid2808

theorem f2809 : RowForcing.Closed 15 s2809 :=
  checked [⟨s2808,f2808⟩] seg2809 valid2809

theorem f2810 : RowForcing.Closed 15 s2810 :=
  checked [⟨s2809,f2809⟩] seg2810 valid2810

theorem f2811 : RowForcing.Closed 15 s2811 :=
  checked [] seg2811 valid2811

theorem f2812 : RowForcing.Closed 15 s2812 :=
  checked [⟨s2780,f2780⟩] seg2812 valid2812

theorem f2813 : RowForcing.Closed 15 s2813 :=
  checked [⟨s2812,f2812⟩] seg2813 valid2813

theorem f2814 : RowForcing.Closed 15 s2814 :=
  checked [⟨s2806,f2806⟩,⟨s2811,f2811⟩,⟨s2810,f2810⟩,⟨s2813,f2813⟩] seg2814 valid2814

theorem f2815 : RowForcing.Closed 15 s2815 :=
  checked [⟨s2800,f2800⟩,⟨s205,f205⟩,⟨s868,f868⟩,⟨s2806,f2806⟩,⟨s2810,f2810⟩,⟨s2814,f2814⟩] seg2815 valid2815

theorem f2816 : RowForcing.Closed 15 s2816 :=
  checked [⟨s2800,f2800⟩,⟨s205,f205⟩,⟨s868,f868⟩,⟨s2806,f2806⟩,⟨s2815,f2815⟩] seg2816 valid2816

theorem f2817 : RowForcing.Closed 15 s2817 :=
  checked [⟨s2784,f2784⟩,⟨s2788,f2788⟩,⟨s868,f868⟩,⟨s2816,f2816⟩] seg2817 valid2817

theorem f2818 : RowForcing.Closed 15 s2818 :=
  checked [⟨s2771,f2771⟩,⟨s2777,f2777⟩,⟨s2780,f2780⟩,⟨s2817,f2817⟩] seg2818 valid2818

theorem f2819 : RowForcing.Closed 15 s2819 :=
  checked [⟨s2771,f2771⟩,⟨s2777,f2777⟩,⟨s2818,f2818⟩] seg2819 valid2819

theorem f2820 : RowForcing.Closed 15 s2820 :=
  checked [⟨s2761,f2761⟩,⟨s2766,f2766⟩,⟨s2819,f2819⟩] seg2820 valid2820

theorem f2821 : RowForcing.Closed 15 s2821 :=
  checked [⟨s2750,f2750⟩,⟨s2757,f2757⟩,⟨s2820,f2820⟩] seg2821 valid2821

theorem f2822 : RowForcing.Closed 15 s2822 :=
  checked [] seg2822 valid2822

theorem f2823 : RowForcing.Closed 15 s2823 :=
  checked [⟨s2822,f2822⟩] seg2823 valid2823

theorem f2824 : RowForcing.Closed 15 s2824 :=
  checked [⟨s2823,f2823⟩] seg2824 valid2824

theorem f2825 : RowForcing.Closed 15 s2825 :=
  checked [] seg2825 valid2825

theorem f2826 : RowForcing.Closed 15 s2826 :=
  checked [⟨s2825,f2825⟩] seg2826 valid2826

theorem f2827 : RowForcing.Closed 15 s2827 :=
  checked [⟨s2824,f2824⟩,⟨s2826,f2826⟩] seg2827 valid2827

theorem f2828 : RowForcing.Closed 15 s2828 :=
  checked [⟨s2827,f2827⟩] seg2828 valid2828

theorem f2829 : RowForcing.Closed 15 s2829 :=
  checked [⟨s2828,f2828⟩] seg2829 valid2829

theorem f2830 : RowForcing.Closed 15 s2830 :=
  checked [⟨s2829,f2829⟩,⟨s2821,f2821⟩,⟨s2745,f2745⟩] seg2830 valid2830

theorem f2831 : RowForcing.Closed 15 s2831 :=
  checked [⟨s2830,f2830⟩] seg2831 valid2831

theorem f2832 : RowForcing.Closed 15 s2832 :=
  checked [] seg2832 valid2832

theorem f2833 : RowForcing.Closed 15 s2833 :=
  checked [⟨s2832,f2832⟩] seg2833 valid2833

theorem f2834 : RowForcing.Closed 15 s2834 :=
  checked [⟨s2833,f2833⟩] seg2834 valid2834

theorem f2835 : RowForcing.Closed 15 s2835 :=
  checked [] seg2835 valid2835

theorem f2836 : RowForcing.Closed 15 s2836 :=
  checked [⟨s2835,f2835⟩] seg2836 valid2836

theorem f2837 : RowForcing.Closed 15 s2837 :=
  checked [⟨s2834,f2834⟩,⟨s2836,f2836⟩] seg2837 valid2837

theorem f2838 : RowForcing.Closed 15 s2838 :=
  checked [⟨s2837,f2837⟩] seg2838 valid2838

theorem f2839 : RowForcing.Closed 15 s2839 :=
  checked [⟨s2838,f2838⟩] seg2839 valid2839

theorem f2840 : RowForcing.Closed 15 s2840 :=
  checked [⟨s2839,f2839⟩] seg2840 valid2840

theorem f2841 : RowForcing.Closed 15 s2841 :=
  checked [⟨s2840,f2840⟩,⟨s247,f247⟩,⟨s2821,f2821⟩] seg2841 valid2841

theorem f2842 : RowForcing.Closed 15 s2842 :=
  checked [] seg2842 valid2842

theorem f2843 : RowForcing.Closed 15 s2843 :=
  checked [⟨s2842,f2842⟩] seg2843 valid2843

theorem f2844 : RowForcing.Closed 15 s2844 :=
  checked [⟨s2843,f2843⟩] seg2844 valid2844

theorem f2845 : RowForcing.Closed 15 s2845 :=
  checked [] seg2845 valid2845

theorem f2846 : RowForcing.Closed 15 s2846 :=
  checked [⟨s2845,f2845⟩] seg2846 valid2846

theorem f2847 : RowForcing.Closed 15 s2847 :=
  checked [⟨s2844,f2844⟩,⟨s2846,f2846⟩] seg2847 valid2847

theorem f2848 : RowForcing.Closed 15 s2848 :=
  checked [⟨s2847,f2847⟩] seg2848 valid2848

theorem f2849 : RowForcing.Closed 15 s2849 :=
  checked [⟨s2848,f2848⟩] seg2849 valid2849

theorem f2850 : RowForcing.Closed 15 s2850 :=
  checked [] seg2850 valid2850

theorem f2851 : RowForcing.Closed 15 s2851 :=
  checked [⟨s2850,f2850⟩] seg2851 valid2851

theorem f2852 : RowForcing.Closed 15 s2852 :=
  checked [⟨s2851,f2851⟩] seg2852 valid2852

theorem f2853 : RowForcing.Closed 15 s2853 :=
  checked [] seg2853 valid2853

theorem f2854 : RowForcing.Closed 15 s2854 :=
  checked [⟨s2853,f2853⟩] seg2854 valid2854

theorem f2855 : RowForcing.Closed 15 s2855 :=
  checked [⟨s2852,f2852⟩,⟨s2854,f2854⟩] seg2855 valid2855

theorem f2856 : RowForcing.Closed 15 s2856 :=
  checked [⟨s2849,f2849⟩,⟨s2855,f2855⟩] seg2856 valid2856

theorem f2857 : RowForcing.Closed 15 s2857 :=
  checked [⟨s2849,f2849⟩,⟨s2856,f2856⟩] seg2857 valid2857

theorem f2858 : RowForcing.Closed 15 s2858 :=
  checked [⟨s2857,f2857⟩,⟨s2719,f2719⟩] seg2858 valid2858

theorem f2859 : RowForcing.Closed 15 s2859 :=
  checked [] seg2859 valid2859

theorem f2860 : RowForcing.Closed 15 s2860 :=
  checked [] seg2860 valid2860

theorem f2861 : RowForcing.Closed 15 s2861 :=
  checked [⟨s2860,f2860⟩] seg2861 valid2861

theorem f2862 : RowForcing.Closed 15 s2862 :=
  checked [⟨s2861,f2861⟩] seg2862 valid2862

theorem f2863 : RowForcing.Closed 15 s2863 :=
  checked [] seg2863 valid2863

theorem f2864 : RowForcing.Closed 15 s2864 :=
  checked [⟨s2863,f2863⟩] seg2864 valid2864

theorem f2865 : RowForcing.Closed 15 s2865 :=
  checked [⟨s2862,f2862⟩,⟨s2864,f2864⟩] seg2865 valid2865

theorem f2866 : RowForcing.Closed 15 s2866 :=
  checked [⟨s2865,f2865⟩] seg2866 valid2866

theorem f2867 : RowForcing.Closed 15 s2867 :=
  checked [⟨s2866,f2866⟩] seg2867 valid2867

theorem f2868 : RowForcing.Closed 15 s2868 :=
  checked [⟨s2867,f2867⟩] seg2868 valid2868

theorem f2869 : RowForcing.Closed 15 s2869 :=
  checked [⟨s2868,f2868⟩] seg2869 valid2869

theorem f2870 : RowForcing.Closed 15 s2870 :=
  checked [⟨s2869,f2869⟩] seg2870 valid2870

theorem f2871 : RowForcing.Closed 15 s2871 :=
  checked [⟨s2870,f2870⟩] seg2871 valid2871

theorem f2872 : RowForcing.Closed 15 s2872 :=
  checked [⟨s2871,f2871⟩] seg2872 valid2872

theorem f2873 : RowForcing.Closed 15 s2873 :=
  checked [⟨s1077,f1077⟩] seg2873 valid2873

theorem f2874 : RowForcing.Closed 15 s2874 :=
  checked [⟨s2873,f2873⟩] seg2874 valid2874

theorem f2875 : RowForcing.Closed 15 s2875 :=
  checked [] seg2875 valid2875

theorem f2876 : RowForcing.Closed 15 s2876 :=
  checked [⟨s2875,f2875⟩] seg2876 valid2876

theorem f2877 : RowForcing.Closed 15 s2877 :=
  checked [⟨s2876,f2876⟩] seg2877 valid2877

theorem f2878 : RowForcing.Closed 15 s2878 :=
  checked [⟨s2877,f2877⟩] seg2878 valid2878

theorem f2879 : RowForcing.Closed 15 s2879 :=
  checked [⟨s2878,f2878⟩] seg2879 valid2879

theorem f2880 : RowForcing.Closed 15 s2880 :=
  checked [] seg2880 valid2880

theorem f2881 : RowForcing.Closed 15 s2881 :=
  checked [⟨s2880,f2880⟩] seg2881 valid2881

theorem f2882 : RowForcing.Closed 15 s2882 :=
  checked [⟨s2881,f2881⟩] seg2882 valid2882

theorem f2883 : RowForcing.Closed 15 s2883 :=
  checked [⟨s2879,f2879⟩,⟨s2882,f2882⟩] seg2883 valid2883

theorem f2884 : RowForcing.Closed 15 s2884 :=
  checked [⟨s2874,f2874⟩,⟨s2883,f2883⟩] seg2884 valid2884

theorem f2885 : RowForcing.Closed 15 s2885 :=
  checked [⟨s2859,f2859⟩,⟨s2884,f2884⟩] seg2885 valid2885

theorem f2886 : RowForcing.Closed 15 s2886 :=
  checked [] seg2886 valid2886

theorem f2887 : RowForcing.Closed 15 s2887 :=
  checked [⟨s2886,f2886⟩] seg2887 valid2887

theorem f2888 : RowForcing.Closed 15 s2888 :=
  checked [⟨s2887,f2887⟩] seg2888 valid2888

theorem f2889 : RowForcing.Closed 15 s2889 :=
  checked [⟨s2888,f2888⟩] seg2889 valid2889

theorem f2890 : RowForcing.Closed 15 s2890 :=
  checked [⟨s2889,f2889⟩] seg2890 valid2890

theorem f2891 : RowForcing.Closed 15 s2891 :=
  checked [] seg2891 valid2891

theorem f2892 : RowForcing.Closed 15 s2892 :=
  checked [⟨s2891,f2891⟩] seg2892 valid2892

theorem f2893 : RowForcing.Closed 15 s2893 :=
  checked [⟨s2892,f2892⟩] seg2893 valid2893

theorem f2894 : RowForcing.Closed 15 s2894 :=
  checked [⟨s2893,f2893⟩] seg2894 valid2894

theorem f2895 : RowForcing.Closed 15 s2895 :=
  checked [⟨s2890,f2890⟩,⟨s2894,f2894⟩] seg2895 valid2895

theorem f2896 : RowForcing.Closed 15 s2896 :=
  checked [⟨s2859,f2859⟩,⟨s2895,f2895⟩] seg2896 valid2896

theorem f2897 : RowForcing.Closed 15 s2897 :=
  checked [] seg2897 valid2897

theorem f2898 : RowForcing.Closed 15 s2898 :=
  checked [⟨s2897,f2897⟩] seg2898 valid2898

theorem f2899 : RowForcing.Closed 15 s2899 :=
  checked [⟨s2898,f2898⟩] seg2899 valid2899

theorem f2900 : RowForcing.Closed 15 s2900 :=
  checked [] seg2900 valid2900

theorem f2901 : RowForcing.Closed 15 s2901 :=
  checked [⟨s2900,f2900⟩] seg2901 valid2901

theorem f2902 : RowForcing.Closed 15 s2902 :=
  checked [⟨s2899,f2899⟩,⟨s2901,f2901⟩] seg2902 valid2902

theorem f2903 : RowForcing.Closed 15 s2903 :=
  checked [⟨s2902,f2902⟩] seg2903 valid2903

theorem f2904 : RowForcing.Closed 15 s2904 :=
  checked [⟨s2903,f2903⟩] seg2904 valid2904

theorem f2905 : RowForcing.Closed 15 s2905 :=
  checked [⟨s2904,f2904⟩] seg2905 valid2905

theorem f2906 : RowForcing.Closed 15 s2906 :=
  checked [] seg2906 valid2906

theorem f2907 : RowForcing.Closed 15 s2907 :=
  checked [⟨s2906,f2906⟩] seg2907 valid2907

theorem f2908 : RowForcing.Closed 15 s2908 :=
  checked [⟨s2907,f2907⟩] seg2908 valid2908

theorem f2909 : RowForcing.Closed 15 s2909 :=
  checked [⟨s2908,f2908⟩] seg2909 valid2909

theorem f2910 : RowForcing.Closed 15 s2910 :=
  checked [⟨s2909,f2909⟩] seg2910 valid2910

theorem f2911 : RowForcing.Closed 15 s2911 :=
  checked [] seg2911 valid2911

theorem f2912 : RowForcing.Closed 15 s2912 :=
  checked [⟨s2911,f2911⟩] seg2912 valid2912

theorem f2913 : RowForcing.Closed 15 s2913 :=
  checked [⟨s2912,f2912⟩] seg2913 valid2913

theorem f2914 : RowForcing.Closed 15 s2914 :=
  checked [⟨s2913,f2913⟩] seg2914 valid2914

theorem f2915 : RowForcing.Closed 15 s2915 :=
  checked [] seg2915 valid2915

theorem f2916 : RowForcing.Closed 15 s2916 :=
  checked [⟨s2915,f2915⟩] seg2916 valid2916

theorem f2917 : RowForcing.Closed 15 s2917 :=
  checked [⟨s2914,f2914⟩,⟨s2916,f2916⟩] seg2917 valid2917

theorem f2918 : RowForcing.Closed 15 s2918 :=
  checked [⟨s2914,f2914⟩,⟨s2917,f2917⟩] seg2918 valid2918

theorem f2919 : RowForcing.Closed 15 s2919 :=
  checked [⟨s2918,f2918⟩] seg2919 valid2919

theorem f2920 : RowForcing.Closed 15 s2920 :=
  checked [⟨s2919,f2919⟩] seg2920 valid2920

theorem f2921 : RowForcing.Closed 15 s2921 :=
  checked [] seg2921 valid2921

theorem f2922 : RowForcing.Closed 15 s2922 :=
  checked [⟨s2921,f2921⟩] seg2922 valid2922

theorem f2923 : RowForcing.Closed 15 s2923 :=
  checked [⟨s2910,f2910⟩,⟨s2920,f2920⟩,⟨s2922,f2922⟩] seg2923 valid2923

theorem f2924 : RowForcing.Closed 15 s2924 :=
  checked [⟨s2920,f2920⟩,⟨s2910,f2910⟩,⟨s2923,f2923⟩] seg2924 valid2924

theorem f2925 : RowForcing.Closed 15 s2925 :=
  checked [⟨s2910,f2910⟩,⟨s2924,f2924⟩] seg2925 valid2925

theorem f2926 : RowForcing.Closed 15 s2926 :=
  checked [⟨s2896,f2896⟩,⟨s2885,f2885⟩,⟨s2925,f2925⟩] seg2926 valid2926

theorem f2927 : RowForcing.Closed 15 s2927 :=
  checked [⟨s2926,f2926⟩] seg2927 valid2927

theorem f2928 : RowForcing.Closed 15 s2928 :=
  checked [] seg2928 valid2928

theorem f2929 : RowForcing.Closed 15 s2929 :=
  checked [⟨s2821,f2821⟩] seg2929 valid2929

theorem f2930 : RowForcing.Closed 15 s2930 :=
  checked [⟨s2905,f2905⟩,⟨s2927,f2927⟩,⟨s2928,f2928⟩,⟨s2929,f2929⟩] seg2930 valid2930

theorem f2931 : RowForcing.Closed 15 s2931 :=
  checked [⟨s2885,f2885⟩,⟨s2896,f2896⟩,⟨s2930,f2930⟩] seg2931 valid2931

theorem f2932 : RowForcing.Closed 15 s2932 :=
  checked [⟨s2859,f2859⟩,⟨s2872,f2872⟩,⟨s2931,f2931⟩] seg2932 valid2932

theorem f2933 : RowForcing.Closed 15 s2933 :=
  checked [] seg2933 valid2933

theorem f2934 : RowForcing.Closed 15 s2934 :=
  checked [⟨s2933,f2933⟩] seg2934 valid2934

theorem f2935 : RowForcing.Closed 15 s2935 :=
  checked [] seg2935 valid2935

theorem f2936 : RowForcing.Closed 15 s2936 :=
  checked [⟨s2934,f2934⟩,⟨s2935,f2935⟩] seg2936 valid2936

theorem f2937 : RowForcing.Closed 15 s2937 :=
  checked [⟨s2936,f2936⟩] seg2937 valid2937

theorem f2938 : RowForcing.Closed 15 s2938 :=
  checked [] seg2938 valid2938

theorem f2939 : RowForcing.Closed 15 s2939 :=
  checked [⟨s2938,f2938⟩] seg2939 valid2939

theorem f2940 : RowForcing.Closed 15 s2940 :=
  checked [⟨s2939,f2939⟩] seg2940 valid2940

theorem f2941 : RowForcing.Closed 15 s2941 :=
  checked [] seg2941 valid2941

theorem f2942 : RowForcing.Closed 15 s2942 :=
  checked [] seg2942 valid2942

theorem f2943 : RowForcing.Closed 15 s2943 :=
  checked [⟨s2942,f2942⟩] seg2943 valid2943

theorem f2944 : RowForcing.Closed 15 s2944 :=
  checked [⟨s2943,f2943⟩] seg2944 valid2944

theorem f2945 : RowForcing.Closed 15 s2945 :=
  checked [] seg2945 valid2945

theorem f2946 : RowForcing.Closed 15 s2946 :=
  checked [⟨s2945,f2945⟩] seg2946 valid2946

theorem f2947 : RowForcing.Closed 15 s2947 :=
  checked [⟨s2944,f2944⟩,⟨s2946,f2946⟩] seg2947 valid2947

theorem f2948 : RowForcing.Closed 15 s2948 :=
  checked [⟨s2947,f2947⟩] seg2948 valid2948

theorem f2949 : RowForcing.Closed 15 s2949 :=
  checked [⟨s2941,f2941⟩,⟨s2948,f2948⟩] seg2949 valid2949

theorem f2950 : RowForcing.Closed 15 s2950 :=
  checked [⟨s2949,f2949⟩] seg2950 valid2950

theorem f2951 : RowForcing.Closed 15 s2951 :=
  checked [⟨s2950,f2950⟩] seg2951 valid2951

theorem f2952 : RowForcing.Closed 15 s2952 :=
  checked [⟨s655,f655⟩,⟨s2951,f2951⟩] seg2952 valid2952

theorem f2953 : RowForcing.Closed 15 s2953 :=
  checked [] seg2953 valid2953

theorem f2954 : RowForcing.Closed 15 s2954 :=
  checked [] seg2954 valid2954

theorem f2955 : RowForcing.Closed 15 s2955 :=
  checked [] seg2955 valid2955

theorem f2956 : RowForcing.Closed 15 s2956 :=
  checked [⟨s2953,f2953⟩,⟨s2954,f2954⟩,⟨s2955,f2955⟩] seg2956 valid2956

theorem f2957 : RowForcing.Closed 15 s2957 :=
  checked [⟨s2937,f2937⟩,⟨s2940,f2940⟩,⟨s2952,f2952⟩,⟨s2956,f2956⟩] seg2957 valid2957

theorem f2958 : RowForcing.Closed 15 s2958 :=
  checked [⟨s2957,f2957⟩] seg2958 valid2958

theorem f2959 : RowForcing.Closed 15 s2959 :=
  checked [⟨s2958,f2958⟩] seg2959 valid2959

theorem f2960 : RowForcing.Closed 15 s2960 :=
  checked [⟨s2959,f2959⟩,⟨s1208,f1208⟩] seg2960 valid2960

theorem f2961 : RowForcing.Closed 15 s2961 :=
  checked [] seg2961 valid2961

theorem f2962 : RowForcing.Closed 15 s2962 :=
  checked [⟨s2961,f2961⟩] seg2962 valid2962

theorem f2963 : RowForcing.Closed 15 s2963 :=
  checked [⟨s2962,f2962⟩] seg2963 valid2963

theorem f2964 : RowForcing.Closed 15 s2964 :=
  checked [] seg2964 valid2964

theorem f2965 : RowForcing.Closed 15 s2965 :=
  checked [⟨s2964,f2964⟩] seg2965 valid2965

theorem f2966 : RowForcing.Closed 15 s2966 :=
  checked [⟨s2963,f2963⟩,⟨s2965,f2965⟩] seg2966 valid2966

theorem f2967 : RowForcing.Closed 15 s2967 :=
  checked [] seg2967 valid2967

theorem f2968 : RowForcing.Closed 15 s2968 :=
  checked [] seg2968 valid2968

theorem f2969 : RowForcing.Closed 15 s2969 :=
  checked [⟨s2968,f2968⟩] seg2969 valid2969

theorem f2970 : RowForcing.Closed 15 s2970 :=
  checked [⟨s2969,f2969⟩] seg2970 valid2970

theorem f2971 : RowForcing.Closed 15 s2971 :=
  checked [] seg2971 valid2971

theorem f2972 : RowForcing.Closed 15 s2972 :=
  checked [] seg2972 valid2972

theorem f2973 : RowForcing.Closed 15 s2973 :=
  checked [⟨s2972,f2972⟩] seg2973 valid2973

theorem f2974 : RowForcing.Closed 15 s2974 :=
  checked [⟨s2973,f2973⟩] seg2974 valid2974

theorem f2975 : RowForcing.Closed 15 s2975 :=
  checked [⟨s2971,f2971⟩,⟨s2974,f2974⟩] seg2975 valid2975

theorem f2976 : RowForcing.Closed 15 s2976 :=
  checked [⟨s2966,f2966⟩,⟨s2967,f2967⟩,⟨s2970,f2970⟩,⟨s2975,f2975⟩] seg2976 valid2976

theorem f2977 : RowForcing.Closed 15 s2977 :=
  checked [⟨s2966,f2966⟩,⟨s2976,f2976⟩] seg2977 valid2977

theorem f2978 : RowForcing.Closed 15 s2978 :=
  checked [] seg2978 valid2978

theorem f2979 : RowForcing.Closed 15 s2979 :=
  checked [] seg2979 valid2979

theorem f2980 : RowForcing.Closed 15 s2980 :=
  checked [] seg2980 valid2980

theorem f2981 : RowForcing.Closed 15 s2981 :=
  checked [⟨s2980,f2980⟩] seg2981 valid2981

theorem f2982 : RowForcing.Closed 15 s2982 :=
  checked [⟨s2981,f2981⟩] seg2982 valid2982

theorem f2983 : RowForcing.Closed 15 s2983 :=
  checked [] seg2983 valid2983

theorem f2984 : RowForcing.Closed 15 s2984 :=
  checked [⟨s2983,f2983⟩] seg2984 valid2984

theorem f2985 : RowForcing.Closed 15 s2985 :=
  checked [⟨s2959,f2959⟩,⟨s2979,f2979⟩,⟨s2982,f2982⟩,⟨s2984,f2984⟩] seg2985 valid2985

end ErdosGyarfas.Rows.K15
