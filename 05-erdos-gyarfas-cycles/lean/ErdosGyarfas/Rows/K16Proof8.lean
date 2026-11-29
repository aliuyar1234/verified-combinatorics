import ErdosGyarfas.Rows.K16Data8
import ErdosGyarfas.Rows.K16Proof7

namespace ErdosGyarfas.Rows.K16
open PackedForcing
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f2683 : PackedForcing.Closed 16 s2683 :=
  checked [⟨s2662,f2662⟩] seg2683 valid2683

theorem f2684 : PackedForcing.Closed 16 s2684 :=
  checked [⟨s2683,f2683⟩] seg2684 valid2684

theorem f2685 : PackedForcing.Closed 16 s2685 :=
  checked [⟨s2683,f2683⟩,⟨s2684,f2684⟩] seg2685 valid2685

theorem f2686 : PackedForcing.Closed 16 s2686 :=
  checked [⟨s2662,f2662⟩] seg2686 valid2686

theorem f2687 : PackedForcing.Closed 16 s2687 :=
  checked [⟨s2686,f2686⟩] seg2687 valid2687

theorem f2688 : PackedForcing.Closed 16 s2688 :=
  checked [⟨s2686,f2686⟩,⟨s2687,f2687⟩] seg2688 valid2688

theorem f2689 : PackedForcing.Closed 16 s2689 :=
  checked [⟨s2672,f2672⟩,⟨s2682,f2682⟩,⟨s2685,f2685⟩,⟨s2688,f2688⟩] seg2689 valid2689

theorem f2690 : PackedForcing.Closed 16 s2690 :=
  checked [⟨s2672,f2672⟩,⟨s2682,f2682⟩,⟨s2685,f2685⟩,⟨s2689,f2689⟩] seg2690 valid2690

theorem f2691 : PackedForcing.Closed 16 s2691 :=
  checked [⟨s2672,f2672⟩,⟨s2682,f2682⟩,⟨s2690,f2690⟩] seg2691 valid2691

theorem f2692 : PackedForcing.Closed 16 s2692 :=
  checked [⟨s2667,f2667⟩,⟨s2672,f2672⟩,⟨s2691,f2691⟩] seg2692 valid2692

theorem f2693 : PackedForcing.Closed 16 s2693 :=
  checked [⟨s2672,f2672⟩,⟨s2692,f2692⟩] seg2693 valid2693

theorem f2694 : PackedForcing.Closed 16 s2694 :=
  checked [⟨s2667,f2667⟩,⟨s2693,f2693⟩] seg2694 valid2694

theorem f2695 : PackedForcing.Closed 16 s2695 :=
  checked [⟨s2658,f2658⟩,⟨s2662,f2662⟩,⟨s2694,f2694⟩] seg2695 valid2695

theorem f2696 : PackedForcing.Closed 16 s2696 :=
  checked [⟨s2658,f2658⟩,⟨s2695,f2695⟩] seg2696 valid2696

theorem f2697 : PackedForcing.Closed 16 s2697 :=
  checked [⟨s2696,f2696⟩] seg2697 valid2697

theorem f2698 : PackedForcing.Closed 16 s2698 :=
  checked [⟨s2697,f2697⟩] seg2698 valid2698

theorem f2699 : PackedForcing.Closed 16 s2699 :=
  checked [] seg2699 valid2699

theorem f2700 : PackedForcing.Closed 16 s2700 :=
  checked [] seg2700 valid2700

theorem f2701 : PackedForcing.Closed 16 s2701 :=
  checked [⟨s2699,f2699⟩,⟨s1625,f1625⟩,⟨s2700,f2700⟩] seg2701 valid2701

theorem f2702 : PackedForcing.Closed 16 s2702 :=
  checked [⟨s2701,f2701⟩] seg2702 valid2702

theorem f2703 : PackedForcing.Closed 16 s2703 :=
  checked [⟨s2702,f2702⟩] seg2703 valid2703

theorem f2704 : PackedForcing.Closed 16 s2704 :=
  checked [] seg2704 valid2704

theorem f2705 : PackedForcing.Closed 16 s2705 :=
  checked [] seg2705 valid2705

theorem f2706 : PackedForcing.Closed 16 s2706 :=
  checked [⟨s2704,f2704⟩,⟨s1625,f1625⟩,⟨s2705,f2705⟩] seg2706 valid2706

theorem f2707 : PackedForcing.Closed 16 s2707 :=
  checked [] seg2707 valid2707

theorem f2708 : PackedForcing.Closed 16 s2708 :=
  checked [] seg2708 valid2708

theorem f2709 : PackedForcing.Closed 16 s2709 :=
  checked [⟨s2707,f2707⟩,⟨s1625,f1625⟩,⟨s2708,f2708⟩] seg2709 valid2709

theorem f2710 : PackedForcing.Closed 16 s2710 :=
  checked [⟨s2618,f2618⟩,⟨s2703,f2703⟩,⟨s2706,f2706⟩,⟨s2709,f2709⟩] seg2710 valid2710

theorem f2711 : PackedForcing.Closed 16 s2711 :=
  checked [⟨s2618,f2618⟩,⟨s2703,f2703⟩,⟨s2710,f2710⟩] seg2711 valid2711

theorem f2712 : PackedForcing.Closed 16 s2712 :=
  checked [⟨s2490,f2490⟩,⟨s2698,f2698⟩,⟨s2618,f2618⟩,⟨s2703,f2703⟩,⟨s2711,f2711⟩] seg2712 valid2712

theorem f2713 : PackedForcing.Closed 16 s2713 :=
  checked [⟨s2490,f2490⟩,⟨s2698,f2698⟩,⟨s2618,f2618⟩,⟨s2712,f2712⟩] seg2713 valid2713

theorem f2714 : PackedForcing.Closed 16 s2714 :=
  checked [⟨s2483,f2483⟩,⟨s2618,f2618⟩,⟨s2656,f2656⟩,⟨s2490,f2490⟩,⟨s2713,f2713⟩] seg2714 valid2714

theorem f2715 : PackedForcing.Closed 16 s2715 :=
  checked [⟨s2647,f2647⟩,⟨s2714,f2714⟩] seg2715 valid2715

theorem f2716 : PackedForcing.Closed 16 s2716 :=
  checked [⟨s2715,f2715⟩] seg2716 valid2716

theorem f2717 : PackedForcing.Closed 16 s2717 :=
  checked [⟨s2716,f2716⟩] seg2717 valid2717

theorem f2718 : PackedForcing.Closed 16 s2718 :=
  checked [] seg2718 valid2718

theorem f2719 : PackedForcing.Closed 16 s2719 :=
  checked [] seg2719 valid2719

theorem f2720 : PackedForcing.Closed 16 s2720 :=
  checked [⟨s2718,f2718⟩,⟨s1625,f1625⟩,⟨s2719,f2719⟩] seg2720 valid2720

theorem f2721 : PackedForcing.Closed 16 s2721 :=
  checked [⟨s2717,f2717⟩,⟨s2618,f2618⟩,⟨s2720,f2720⟩] seg2721 valid2721

theorem f2722 : PackedForcing.Closed 16 s2722 :=
  checked [⟨s2717,f2717⟩,⟨s2618,f2618⟩,⟨s2721,f2721⟩] seg2722 valid2722

theorem f2723 : PackedForcing.Closed 16 s2723 :=
  checked [⟨s2717,f2717⟩,⟨s2618,f2618⟩,⟨s2722,f2722⟩] seg2723 valid2723

theorem f2724 : PackedForcing.Closed 16 s2724 :=
  checked [⟨s2717,f2717⟩,⟨s2618,f2618⟩,⟨s2723,f2723⟩] seg2724 valid2724

theorem f2725 : PackedForcing.Closed 16 s2725 :=
  checked [] seg2725 valid2725

theorem f2726 : PackedForcing.Closed 16 s2726 :=
  checked [] seg2726 valid2726

theorem f2727 : PackedForcing.Closed 16 s2727 :=
  checked [⟨s2725,f2725⟩,⟨s1625,f1625⟩,⟨s2726,f2726⟩] seg2727 valid2727

theorem f2728 : PackedForcing.Closed 16 s2728 :=
  checked [⟨s2490,f2490⟩,⟨s2618,f2618⟩,⟨s2724,f2724⟩,⟨s2727,f2727⟩] seg2728 valid2728

theorem f2729 : PackedForcing.Closed 16 s2729 :=
  checked [⟨s2619,f2619⟩,⟨s2728,f2728⟩] seg2729 valid2729

theorem f2730 : PackedForcing.Closed 16 s2730 :=
  checked [] seg2730 valid2730

theorem f2731 : PackedForcing.Closed 16 s2731 :=
  checked [] seg2731 valid2731

theorem f2732 : PackedForcing.Closed 16 s2732 :=
  checked [] seg2732 valid2732

theorem f2733 : PackedForcing.Closed 16 s2733 :=
  checked [⟨s2731,f2731⟩,⟨s1625,f1625⟩,⟨s2732,f2732⟩] seg2733 valid2733

theorem f2734 : PackedForcing.Closed 16 s2734 :=
  checked [⟨s2730,f2730⟩,⟨s2733,f2733⟩] seg2734 valid2734

theorem f2735 : PackedForcing.Closed 16 s2735 :=
  checked [⟨s2490,f2490⟩,⟨s2618,f2618⟩,⟨s2729,f2729⟩,⟨s2734,f2734⟩] seg2735 valid2735

theorem f2736 : PackedForcing.Closed 16 s2736 :=
  checked [⟨s2490,f2490⟩,⟨s2618,f2618⟩,⟨s2729,f2729⟩,⟨s2735,f2735⟩] seg2736 valid2736

theorem f2737 : PackedForcing.Closed 16 s2737 :=
  checked [⟨s2490,f2490⟩,⟨s2618,f2618⟩,⟨s2736,f2736⟩] seg2737 valid2737

theorem f2738 : PackedForcing.Closed 16 s2738 :=
  checked [⟨s2483,f2483⟩,⟨s2490,f2490⟩,⟨s2737,f2737⟩] seg2738 valid2738

theorem f2739 : PackedForcing.Closed 16 s2739 :=
  checked [⟨s2490,f2490⟩,⟨s2738,f2738⟩] seg2739 valid2739

theorem f2740 : PackedForcing.Closed 16 s2740 :=
  checked [⟨s2483,f2483⟩,⟨s2739,f2739⟩] seg2740 valid2740

theorem f2741 : PackedForcing.Closed 16 s2741 :=
  checked [⟨s2740,f2740⟩] seg2741 valid2741

theorem f2742 : PackedForcing.Closed 16 s2742 :=
  checked [⟨s2741,f2741⟩] seg2742 valid2742

theorem f2743 : PackedForcing.Closed 16 s2743 :=
  checked [] seg2743 valid2743

theorem f2744 : PackedForcing.Closed 16 s2744 :=
  checked [] seg2744 valid2744

theorem f2745 : PackedForcing.Closed 16 s2745 :=
  checked [] seg2745 valid2745

theorem f2746 : PackedForcing.Closed 16 s2746 :=
  checked [⟨s2744,f2744⟩,⟨s1625,f1625⟩,⟨s2745,f2745⟩] seg2746 valid2746

theorem f2747 : PackedForcing.Closed 16 s2747 :=
  checked [⟨s2743,f2743⟩,⟨s2746,f2746⟩] seg2747 valid2747

theorem f2748 : PackedForcing.Closed 16 s2748 :=
  checked [⟨s2747,f2747⟩] seg2748 valid2748

theorem f2749 : PackedForcing.Closed 16 s2749 :=
  checked [⟨s2748,f2748⟩] seg2749 valid2749

theorem f2750 : PackedForcing.Closed 16 s2750 :=
  checked [] seg2750 valid2750

theorem f2751 : PackedForcing.Closed 16 s2751 :=
  checked [] seg2751 valid2751

theorem f2752 : PackedForcing.Closed 16 s2752 :=
  checked [] seg2752 valid2752

theorem f2753 : PackedForcing.Closed 16 s2753 :=
  checked [⟨s2751,f2751⟩,⟨s1625,f1625⟩,⟨s2752,f2752⟩] seg2753 valid2753

theorem f2754 : PackedForcing.Closed 16 s2754 :=
  checked [⟨s2750,f2750⟩,⟨s2753,f2753⟩] seg2754 valid2754

theorem f2755 : PackedForcing.Closed 16 s2755 :=
  checked [⟨s2754,f2754⟩] seg2755 valid2755

theorem f2756 : PackedForcing.Closed 16 s2756 :=
  checked [⟨s2755,f2755⟩] seg2756 valid2756

theorem f2757 : PackedForcing.Closed 16 s2757 :=
  checked [] seg2757 valid2757

theorem f2758 : PackedForcing.Closed 16 s2758 :=
  checked [] seg2758 valid2758

theorem f2759 : PackedForcing.Closed 16 s2759 :=
  checked [⟨s2757,f2757⟩,⟨s1625,f1625⟩,⟨s2758,f2758⟩] seg2759 valid2759

theorem f2760 : PackedForcing.Closed 16 s2760 :=
  checked [⟨s2759,f2759⟩] seg2760 valid2760

theorem f2761 : PackedForcing.Closed 16 s2761 :=
  checked [⟨s2760,f2760⟩] seg2761 valid2761

theorem f2762 : PackedForcing.Closed 16 s2762 :=
  checked [] seg2762 valid2762

theorem f2763 : PackedForcing.Closed 16 s2763 :=
  checked [] seg2763 valid2763

theorem f2764 : PackedForcing.Closed 16 s2764 :=
  checked [⟨s2762,f2762⟩,⟨s1625,f1625⟩,⟨s2763,f2763⟩] seg2764 valid2764

theorem f2765 : PackedForcing.Closed 16 s2765 :=
  checked [⟨s2764,f2764⟩] seg2765 valid2765

theorem f2766 : PackedForcing.Closed 16 s2766 :=
  checked [⟨s2765,f2765⟩] seg2766 valid2766

theorem f2767 : PackedForcing.Closed 16 s2767 :=
  checked [] seg2767 valid2767

theorem f2768 : PackedForcing.Closed 16 s2768 :=
  checked [] seg2768 valid2768

theorem f2769 : PackedForcing.Closed 16 s2769 :=
  checked [⟨s2768,f2768⟩] seg2769 valid2769

theorem f2770 : PackedForcing.Closed 16 s2770 :=
  checked [⟨s2767,f2767⟩,⟨s2769,f2769⟩] seg2770 valid2770

theorem f2771 : PackedForcing.Closed 16 s2771 :=
  checked [⟨s2770,f2770⟩] seg2771 valid2771

theorem f2772 : PackedForcing.Closed 16 s2772 :=
  checked [] seg2772 valid2772

theorem f2773 : PackedForcing.Closed 16 s2773 :=
  checked [⟨s2772,f2772⟩] seg2773 valid2773

theorem f2774 : PackedForcing.Closed 16 s2774 :=
  checked [⟨s2773,f2773⟩] seg2774 valid2774

theorem f2775 : PackedForcing.Closed 16 s2775 :=
  checked [⟨s2774,f2774⟩] seg2775 valid2775

theorem f2776 : PackedForcing.Closed 16 s2776 :=
  checked [⟨s2775,f2775⟩] seg2776 valid2776

theorem f2777 : PackedForcing.Closed 16 s2777 :=
  checked [] seg2777 valid2777

theorem f2778 : PackedForcing.Closed 16 s2778 :=
  checked [] seg2778 valid2778

theorem f2779 : PackedForcing.Closed 16 s2779 :=
  checked [⟨s2778,f2778⟩] seg2779 valid2779

theorem f2780 : PackedForcing.Closed 16 s2780 :=
  checked [⟨s2777,f2777⟩,⟨s2779,f2779⟩] seg2780 valid2780

theorem f2781 : PackedForcing.Closed 16 s2781 :=
  checked [⟨s2776,f2776⟩,⟨s2771,f2771⟩,⟨s2780,f2780⟩] seg2781 valid2781

theorem f2782 : PackedForcing.Closed 16 s2782 :=
  checked [⟨s2771,f2771⟩,⟨s2776,f2776⟩,⟨s2781,f2781⟩] seg2782 valid2782

theorem f2783 : PackedForcing.Closed 16 s2783 :=
  checked [⟨s2771,f2771⟩,⟨s2776,f2776⟩,⟨s2782,f2782⟩] seg2783 valid2783

theorem f2784 : PackedForcing.Closed 16 s2784 :=
  checked [⟨s2771,f2771⟩,⟨s2776,f2776⟩,⟨s2783,f2783⟩] seg2784 valid2784

theorem f2785 : PackedForcing.Closed 16 s2785 :=
  checked [] seg2785 valid2785

theorem f2786 : PackedForcing.Closed 16 s2786 :=
  checked [] seg2786 valid2786

theorem f2787 : PackedForcing.Closed 16 s2787 :=
  checked [⟨s2785,f2785⟩,⟨s1625,f1625⟩,⟨s2786,f2786⟩] seg2787 valid2787

theorem f2788 : PackedForcing.Closed 16 s2788 :=
  checked [⟨s2766,f2766⟩,⟨s2771,f2771⟩,⟨s2784,f2784⟩,⟨s2787,f2787⟩] seg2788 valid2788

theorem f2789 : PackedForcing.Closed 16 s2789 :=
  checked [⟨s2766,f2766⟩,⟨s2771,f2771⟩,⟨s2788,f2788⟩] seg2789 valid2789

theorem f2790 : PackedForcing.Closed 16 s2790 :=
  checked [] seg2790 valid2790

theorem f2791 : PackedForcing.Closed 16 s2791 :=
  checked [⟨s2790,f2790⟩] seg2791 valid2791

theorem f2792 : PackedForcing.Closed 16 s2792 :=
  checked [⟨s2791,f2791⟩] seg2792 valid2792

theorem f2793 : PackedForcing.Closed 16 s2793 :=
  checked [⟨s2792,f2792⟩] seg2793 valid2793

theorem f2794 : PackedForcing.Closed 16 s2794 :=
  checked [⟨s2793,f2793⟩] seg2794 valid2794

theorem f2795 : PackedForcing.Closed 16 s2795 :=
  checked [⟨s2793,f2793⟩,⟨s2794,f2794⟩] seg2795 valid2795

theorem f2796 : PackedForcing.Closed 16 s2796 :=
  checked [] seg2796 valid2796

theorem f2797 : PackedForcing.Closed 16 s2797 :=
  checked [⟨s2796,f2796⟩] seg2797 valid2797

theorem f2798 : PackedForcing.Closed 16 s2798 :=
  checked [⟨s2797,f2797⟩] seg2798 valid2798

theorem f2799 : PackedForcing.Closed 16 s2799 :=
  checked [⟨s2798,f2798⟩] seg2799 valid2799

theorem f2800 : PackedForcing.Closed 16 s2800 :=
  checked [⟨s2799,f2799⟩] seg2800 valid2800

theorem f2801 : PackedForcing.Closed 16 s2801 :=
  checked [⟨s2799,f2799⟩,⟨s2800,f2800⟩] seg2801 valid2801

theorem f2802 : PackedForcing.Closed 16 s2802 :=
  checked [⟨s2766,f2766⟩,⟨s2789,f2789⟩,⟨s2795,f2795⟩,⟨s2801,f2801⟩] seg2802 valid2802

theorem f2803 : PackedForcing.Closed 16 s2803 :=
  checked [⟨s2766,f2766⟩,⟨s2789,f2789⟩,⟨s2795,f2795⟩,⟨s2802,f2802⟩] seg2803 valid2803

theorem f2804 : PackedForcing.Closed 16 s2804 :=
  checked [⟨s2766,f2766⟩,⟨s2789,f2789⟩,⟨s2803,f2803⟩] seg2804 valid2804

theorem f2805 : PackedForcing.Closed 16 s2805 :=
  checked [⟨s2761,f2761⟩,⟨s2766,f2766⟩,⟨s2804,f2804⟩] seg2805 valid2805

theorem f2806 : PackedForcing.Closed 16 s2806 :=
  checked [⟨s2766,f2766⟩,⟨s2805,f2805⟩] seg2806 valid2806

theorem f2807 : PackedForcing.Closed 16 s2807 :=
  checked [⟨s2761,f2761⟩,⟨s2806,f2806⟩] seg2807 valid2807

theorem f2808 : PackedForcing.Closed 16 s2808 :=
  checked [] seg2808 valid2808

theorem f2809 : PackedForcing.Closed 16 s2809 :=
  checked [⟨s2808,f2808⟩] seg2809 valid2809

theorem f2810 : PackedForcing.Closed 16 s2810 :=
  checked [⟨s2807,f2807⟩,⟨s2809,f2809⟩] seg2810 valid2810

theorem f2811 : PackedForcing.Closed 16 s2811 :=
  checked [⟨s2810,f2810⟩] seg2811 valid2811

theorem f2812 : PackedForcing.Closed 16 s2812 :=
  checked [] seg2812 valid2812

theorem f2813 : PackedForcing.Closed 16 s2813 :=
  checked [⟨s2812,f2812⟩] seg2813 valid2813

theorem f2814 : PackedForcing.Closed 16 s2814 :=
  checked [⟨s2813,f2813⟩] seg2814 valid2814

theorem f2815 : PackedForcing.Closed 16 s2815 :=
  checked [] seg2815 valid2815

theorem f2816 : PackedForcing.Closed 16 s2816 :=
  checked [⟨s2815,f2815⟩] seg2816 valid2816

theorem f2817 : PackedForcing.Closed 16 s2817 :=
  checked [⟨s2814,f2814⟩,⟨s2816,f2816⟩] seg2817 valid2817

theorem f2818 : PackedForcing.Closed 16 s2818 :=
  checked [⟨s2817,f2817⟩] seg2818 valid2818

theorem f2819 : PackedForcing.Closed 16 s2819 :=
  checked [⟨s2818,f2818⟩] seg2819 valid2819

theorem f2820 : PackedForcing.Closed 16 s2820 :=
  checked [⟨s2819,f2819⟩] seg2820 valid2820

theorem f2821 : PackedForcing.Closed 16 s2821 :=
  checked [⟨s2820,f2820⟩] seg2821 valid2821

theorem f2822 : PackedForcing.Closed 16 s2822 :=
  checked [] seg2822 valid2822

theorem f2823 : PackedForcing.Closed 16 s2823 :=
  checked [] seg2823 valid2823

theorem f2824 : PackedForcing.Closed 16 s2824 :=
  checked [] seg2824 valid2824

theorem f2825 : PackedForcing.Closed 16 s2825 :=
  checked [⟨s2823,f2823⟩,⟨s1625,f1625⟩,⟨s2824,f2824⟩] seg2825 valid2825

theorem f2826 : PackedForcing.Closed 16 s2826 :=
  checked [⟨s2825,f2825⟩] seg2826 valid2826

theorem f2827 : PackedForcing.Closed 16 s2827 :=
  checked [⟨s2826,f2826⟩] seg2827 valid2827

theorem f2828 : PackedForcing.Closed 16 s2828 :=
  checked [] seg2828 valid2828

theorem f2829 : PackedForcing.Closed 16 s2829 :=
  checked [] seg2829 valid2829

theorem f2830 : PackedForcing.Closed 16 s2830 :=
  checked [⟨s2828,f2828⟩,⟨s1625,f1625⟩,⟨s2829,f2829⟩] seg2830 valid2830

theorem f2831 : PackedForcing.Closed 16 s2831 :=
  checked [⟨s2830,f2830⟩] seg2831 valid2831

theorem f2832 : PackedForcing.Closed 16 s2832 :=
  checked [⟨s2831,f2831⟩] seg2832 valid2832

theorem f2833 : PackedForcing.Closed 16 s2833 :=
  checked [] seg2833 valid2833

theorem f2834 : PackedForcing.Closed 16 s2834 :=
  checked [] seg2834 valid2834

theorem f2835 : PackedForcing.Closed 16 s2835 :=
  checked [⟨s2834,f2834⟩] seg2835 valid2835

theorem f2836 : PackedForcing.Closed 16 s2836 :=
  checked [⟨s2833,f2833⟩,⟨s2835,f2835⟩] seg2836 valid2836

theorem f2837 : PackedForcing.Closed 16 s2837 :=
  checked [⟨s2836,f2836⟩] seg2837 valid2837

theorem f2838 : PackedForcing.Closed 16 s2838 :=
  checked [] seg2838 valid2838

theorem f2839 : PackedForcing.Closed 16 s2839 :=
  checked [⟨s2838,f2838⟩] seg2839 valid2839

theorem f2840 : PackedForcing.Closed 16 s2840 :=
  checked [⟨s2839,f2839⟩] seg2840 valid2840

theorem f2841 : PackedForcing.Closed 16 s2841 :=
  checked [⟨s2840,f2840⟩] seg2841 valid2841

theorem f2842 : PackedForcing.Closed 16 s2842 :=
  checked [⟨s2841,f2841⟩] seg2842 valid2842

theorem f2843 : PackedForcing.Closed 16 s2843 :=
  checked [] seg2843 valid2843

theorem f2844 : PackedForcing.Closed 16 s2844 :=
  checked [] seg2844 valid2844

theorem f2845 : PackedForcing.Closed 16 s2845 :=
  checked [⟨s2843,f2843⟩,⟨s2844,f2844⟩] seg2845 valid2845

theorem f2846 : PackedForcing.Closed 16 s2846 :=
  checked [⟨s2842,f2842⟩,⟨s2837,f2837⟩,⟨s2845,f2845⟩] seg2846 valid2846

theorem f2847 : PackedForcing.Closed 16 s2847 :=
  checked [⟨s2837,f2837⟩,⟨s2842,f2842⟩,⟨s2846,f2846⟩] seg2847 valid2847

theorem f2848 : PackedForcing.Closed 16 s2848 :=
  checked [⟨s2837,f2837⟩,⟨s2842,f2842⟩,⟨s2847,f2847⟩] seg2848 valid2848

theorem f2849 : PackedForcing.Closed 16 s2849 :=
  checked [⟨s2837,f2837⟩,⟨s2842,f2842⟩,⟨s2848,f2848⟩] seg2849 valid2849

theorem f2850 : PackedForcing.Closed 16 s2850 :=
  checked [] seg2850 valid2850

theorem f2851 : PackedForcing.Closed 16 s2851 :=
  checked [] seg2851 valid2851

theorem f2852 : PackedForcing.Closed 16 s2852 :=
  checked [⟨s2850,f2850⟩,⟨s1625,f1625⟩,⟨s2851,f2851⟩] seg2852 valid2852

theorem f2853 : PackedForcing.Closed 16 s2853 :=
  checked [⟨s2832,f2832⟩,⟨s2837,f2837⟩,⟨s2849,f2849⟩,⟨s2852,f2852⟩] seg2853 valid2853

theorem f2854 : PackedForcing.Closed 16 s2854 :=
  checked [⟨s2832,f2832⟩,⟨s2837,f2837⟩,⟨s2853,f2853⟩] seg2854 valid2854

theorem f2855 : PackedForcing.Closed 16 s2855 :=
  checked [] seg2855 valid2855

theorem f2856 : PackedForcing.Closed 16 s2856 :=
  checked [⟨s2855,f2855⟩] seg2856 valid2856

theorem f2857 : PackedForcing.Closed 16 s2857 :=
  checked [⟨s2856,f2856⟩] seg2857 valid2857

theorem f2858 : PackedForcing.Closed 16 s2858 :=
  checked [⟨s2857,f2857⟩] seg2858 valid2858

theorem f2859 : PackedForcing.Closed 16 s2859 :=
  checked [⟨s2858,f2858⟩] seg2859 valid2859

theorem f2860 : PackedForcing.Closed 16 s2860 :=
  checked [⟨s2858,f2858⟩,⟨s2859,f2859⟩] seg2860 valid2860

theorem f2861 : PackedForcing.Closed 16 s2861 :=
  checked [] seg2861 valid2861

theorem f2862 : PackedForcing.Closed 16 s2862 :=
  checked [⟨s2861,f2861⟩] seg2862 valid2862

theorem f2863 : PackedForcing.Closed 16 s2863 :=
  checked [⟨s2862,f2862⟩] seg2863 valid2863

theorem f2864 : PackedForcing.Closed 16 s2864 :=
  checked [⟨s2863,f2863⟩] seg2864 valid2864

theorem f2865 : PackedForcing.Closed 16 s2865 :=
  checked [⟨s2864,f2864⟩] seg2865 valid2865

theorem f2866 : PackedForcing.Closed 16 s2866 :=
  checked [⟨s2864,f2864⟩,⟨s2865,f2865⟩] seg2866 valid2866

theorem f2867 : PackedForcing.Closed 16 s2867 :=
  checked [⟨s2832,f2832⟩,⟨s2854,f2854⟩,⟨s2860,f2860⟩,⟨s2866,f2866⟩] seg2867 valid2867

theorem f2868 : PackedForcing.Closed 16 s2868 :=
  checked [⟨s2832,f2832⟩,⟨s2854,f2854⟩,⟨s2860,f2860⟩,⟨s2867,f2867⟩] seg2868 valid2868

theorem f2869 : PackedForcing.Closed 16 s2869 :=
  checked [⟨s2832,f2832⟩,⟨s2854,f2854⟩,⟨s2868,f2868⟩] seg2869 valid2869

theorem f2870 : PackedForcing.Closed 16 s2870 :=
  checked [⟨s2827,f2827⟩,⟨s2832,f2832⟩,⟨s2869,f2869⟩] seg2870 valid2870

theorem f2871 : PackedForcing.Closed 16 s2871 :=
  checked [⟨s2832,f2832⟩,⟨s2870,f2870⟩] seg2871 valid2871

theorem f2872 : PackedForcing.Closed 16 s2872 :=
  checked [⟨s2827,f2827⟩,⟨s2871,f2871⟩] seg2872 valid2872

theorem f2873 : PackedForcing.Closed 16 s2873 :=
  checked [⟨s2821,f2821⟩,⟨s2811,f2811⟩,⟨s2822,f2822⟩,⟨s2872,f2872⟩] seg2873 valid2873

theorem f2874 : PackedForcing.Closed 16 s2874 :=
  checked [⟨s2811,f2811⟩,⟨s2821,f2821⟩,⟨s2822,f2822⟩,⟨s2873,f2873⟩] seg2874 valid2874

theorem f2875 : PackedForcing.Closed 16 s2875 :=
  checked [⟨s2811,f2811⟩,⟨s2821,f2821⟩,⟨s2874,f2874⟩] seg2875 valid2875

theorem f2876 : PackedForcing.Closed 16 s2876 :=
  checked [⟨s2875,f2875⟩] seg2876 valid2876

theorem f2877 : PackedForcing.Closed 16 s2877 :=
  checked [⟨s2811,f2811⟩,⟨s2821,f2821⟩,⟨s2876,f2876⟩] seg2877 valid2877

theorem f2878 : PackedForcing.Closed 16 s2878 :=
  checked [] seg2878 valid2878

theorem f2879 : PackedForcing.Closed 16 s2879 :=
  checked [] seg2879 valid2879

theorem f2880 : PackedForcing.Closed 16 s2880 :=
  checked [] seg2880 valid2880

theorem f2881 : PackedForcing.Closed 16 s2881 :=
  checked [⟨s2879,f2879⟩,⟨s1625,f1625⟩,⟨s2880,f2880⟩] seg2881 valid2881

theorem f2882 : PackedForcing.Closed 16 s2882 :=
  checked [⟨s2878,f2878⟩,⟨s2881,f2881⟩] seg2882 valid2882

theorem f2883 : PackedForcing.Closed 16 s2883 :=
  checked [⟨s2756,f2756⟩,⟨s2811,f2811⟩,⟨s2877,f2877⟩,⟨s2882,f2882⟩] seg2883 valid2883

theorem f2884 : PackedForcing.Closed 16 s2884 :=
  checked [⟨s2756,f2756⟩,⟨s2811,f2811⟩,⟨s2883,f2883⟩] seg2884 valid2884

theorem f2885 : PackedForcing.Closed 16 s2885 :=
  checked [] seg2885 valid2885

theorem f2886 : PackedForcing.Closed 16 s2886 :=
  checked [] seg2886 valid2886

theorem f2887 : PackedForcing.Closed 16 s2887 :=
  checked [] seg2887 valid2887

theorem f2888 : PackedForcing.Closed 16 s2888 :=
  checked [⟨s2886,f2886⟩,⟨s1625,f1625⟩,⟨s2887,f2887⟩] seg2888 valid2888

theorem f2889 : PackedForcing.Closed 16 s2889 :=
  checked [⟨s2888,f2888⟩] seg2889 valid2889

theorem f2890 : PackedForcing.Closed 16 s2890 :=
  checked [⟨s2889,f2889⟩] seg2890 valid2890

theorem f2891 : PackedForcing.Closed 16 s2891 :=
  checked [] seg2891 valid2891

theorem f2892 : PackedForcing.Closed 16 s2892 :=
  checked [] seg2892 valid2892

theorem f2893 : PackedForcing.Closed 16 s2893 :=
  checked [⟨s2891,f2891⟩,⟨s1625,f1625⟩,⟨s2892,f2892⟩] seg2893 valid2893

theorem f2894 : PackedForcing.Closed 16 s2894 :=
  checked [⟨s2890,f2890⟩,⟨s2893,f2893⟩] seg2894 valid2894

theorem f2895 : PackedForcing.Closed 16 s2895 :=
  checked [⟨s2756,f2756⟩,⟨s2890,f2890⟩,⟨s2894,f2894⟩] seg2895 valid2895

theorem f2896 : PackedForcing.Closed 16 s2896 :=
  checked [⟨s2895,f2895⟩] seg2896 valid2896

theorem f2897 : PackedForcing.Closed 16 s2897 :=
  checked [⟨s2896,f2896⟩] seg2897 valid2897

theorem f2898 : PackedForcing.Closed 16 s2898 :=
  checked [] seg2898 valid2898

theorem f2899 : PackedForcing.Closed 16 s2899 :=
  checked [] seg2899 valid2899

theorem f2900 : PackedForcing.Closed 16 s2900 :=
  checked [⟨s2898,f2898⟩,⟨s1625,f1625⟩,⟨s2899,f2899⟩] seg2900 valid2900

theorem f2901 : PackedForcing.Closed 16 s2901 :=
  checked [] seg2901 valid2901

theorem f2902 : PackedForcing.Closed 16 s2902 :=
  checked [] seg2902 valid2902

theorem f2903 : PackedForcing.Closed 16 s2903 :=
  checked [⟨s2901,f2901⟩,⟨s1625,f1625⟩,⟨s2902,f2902⟩] seg2903 valid2903

theorem f2904 : PackedForcing.Closed 16 s2904 :=
  checked [⟨s2897,f2897⟩,⟨s2900,f2900⟩,⟨s2903,f2903⟩] seg2904 valid2904

theorem f2905 : PackedForcing.Closed 16 s2905 :=
  checked [⟨s2897,f2897⟩,⟨s2900,f2900⟩,⟨s2904,f2904⟩] seg2905 valid2905

theorem f2906 : PackedForcing.Closed 16 s2906 :=
  checked [⟨s2897,f2897⟩,⟨s2905,f2905⟩] seg2906 valid2906

theorem f2907 : PackedForcing.Closed 16 s2907 :=
  checked [⟨s2897,f2897⟩,⟨s2906,f2906⟩] seg2907 valid2907

theorem f2908 : PackedForcing.Closed 16 s2908 :=
  checked [⟨s2756,f2756⟩,⟨s2897,f2897⟩,⟨s2907,f2907⟩] seg2908 valid2908

theorem f2909 : PackedForcing.Closed 16 s2909 :=
  checked [⟨s2756,f2756⟩,⟨s2897,f2897⟩,⟨s2908,f2908⟩] seg2909 valid2909

theorem f2910 : PackedForcing.Closed 16 s2910 :=
  checked [⟨s2756,f2756⟩,⟨s2909,f2909⟩] seg2910 valid2910

theorem f2911 : PackedForcing.Closed 16 s2911 :=
  checked [⟨s2749,f2749⟩,⟨s2756,f2756⟩,⟨s2910,f2910⟩] seg2911 valid2911

theorem f2912 : PackedForcing.Closed 16 s2912 :=
  checked [⟨s2756,f2756⟩,⟨s2911,f2911⟩] seg2912 valid2912

theorem f2913 : PackedForcing.Closed 16 s2913 :=
  checked [⟨s2749,f2749⟩,⟨s2756,f2756⟩,⟨s2912,f2912⟩] seg2913 valid2913

theorem f2914 : PackedForcing.Closed 16 s2914 :=
  checked [] seg2914 valid2914

theorem f2915 : PackedForcing.Closed 16 s2915 :=
  checked [⟨s2914,f2914⟩] seg2915 valid2915

theorem f2916 : PackedForcing.Closed 16 s2916 :=
  checked [⟨s2915,f2915⟩] seg2916 valid2916

theorem f2917 : PackedForcing.Closed 16 s2917 :=
  checked [⟨s2916,f2916⟩] seg2917 valid2917

theorem f2918 : PackedForcing.Closed 16 s2918 :=
  checked [] seg2918 valid2918

theorem f2919 : PackedForcing.Closed 16 s2919 :=
  checked [⟨s2918,f2918⟩] seg2919 valid2919

theorem f2920 : PackedForcing.Closed 16 s2920 :=
  checked [⟨s2917,f2917⟩,⟨s2919,f2919⟩] seg2920 valid2920

theorem f2921 : PackedForcing.Closed 16 s2921 :=
  checked [⟨s2917,f2917⟩,⟨s2920,f2920⟩] seg2921 valid2921

theorem f2922 : PackedForcing.Closed 16 s2922 :=
  checked [⟨s2921,f2921⟩] seg2922 valid2922

theorem f2923 : PackedForcing.Closed 16 s2923 :=
  checked [⟨s2922,f2922⟩] seg2923 valid2923

theorem f2924 : PackedForcing.Closed 16 s2924 :=
  checked [⟨s2923,f2923⟩] seg2924 valid2924

theorem f2925 : PackedForcing.Closed 16 s2925 :=
  checked [] seg2925 valid2925

theorem f2926 : PackedForcing.Closed 16 s2926 :=
  checked [⟨s2925,f2925⟩] seg2926 valid2926

theorem f2927 : PackedForcing.Closed 16 s2927 :=
  checked [⟨s2926,f2926⟩] seg2927 valid2927

theorem f2928 : PackedForcing.Closed 16 s2928 :=
  checked [⟨s2927,f2927⟩] seg2928 valid2928

theorem f2929 : PackedForcing.Closed 16 s2929 :=
  checked [] seg2929 valid2929

theorem f2930 : PackedForcing.Closed 16 s2930 :=
  checked [] seg2930 valid2930

theorem f2931 : PackedForcing.Closed 16 s2931 :=
  checked [⟨s2929,f2929⟩,⟨s1625,f1625⟩,⟨s2930,f2930⟩] seg2931 valid2931

theorem f2932 : PackedForcing.Closed 16 s2932 :=
  checked [⟨s2931,f2931⟩] seg2932 valid2932

theorem f2933 : PackedForcing.Closed 16 s2933 :=
  checked [⟨s2932,f2932⟩] seg2933 valid2933

theorem f2934 : PackedForcing.Closed 16 s2934 :=
  checked [] seg2934 valid2934

theorem f2935 : PackedForcing.Closed 16 s2935 :=
  checked [] seg2935 valid2935

theorem f2936 : PackedForcing.Closed 16 s2936 :=
  checked [⟨s2934,f2934⟩,⟨s1625,f1625⟩,⟨s2935,f2935⟩] seg2936 valid2936

theorem f2937 : PackedForcing.Closed 16 s2937 :=
  checked [⟨s2936,f2936⟩] seg2937 valid2937

theorem f2938 : PackedForcing.Closed 16 s2938 :=
  checked [⟨s2937,f2937⟩] seg2938 valid2938

theorem f2939 : PackedForcing.Closed 16 s2939 :=
  checked [⟨s2928,f2928⟩] seg2939 valid2939

theorem f2940 : PackedForcing.Closed 16 s2940 :=
  checked [⟨s2928,f2928⟩] seg2940 valid2940

theorem f2941 : PackedForcing.Closed 16 s2941 :=
  checked [⟨s2940,f2940⟩] seg2941 valid2941

theorem f2942 : PackedForcing.Closed 16 s2942 :=
  checked [⟨s2928,f2928⟩] seg2942 valid2942

theorem f2943 : PackedForcing.Closed 16 s2943 :=
  checked [⟨s2939,f2939⟩,⟨s2941,f2941⟩,⟨s2942,f2942⟩] seg2943 valid2943

theorem f2944 : PackedForcing.Closed 16 s2944 :=
  checked [] seg2944 valid2944

end ErdosGyarfas.Rows.K16
