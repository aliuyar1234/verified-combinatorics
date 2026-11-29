import ErdosGyarfas.Rows.K15Data4
import ErdosGyarfas.Rows.K15Proof3

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f763 : RowForcing.Closed 15 s763 :=
  checked [⟨s762,f762⟩] seg763 valid763

theorem f764 : RowForcing.Closed 15 s764 :=
  checked [⟨s763,f763⟩] seg764 valid764

theorem f765 : RowForcing.Closed 15 s765 :=
  checked [⟨s764,f764⟩] seg765 valid765

theorem f766 : RowForcing.Closed 15 s766 :=
  checked [⟨s765,f765⟩] seg766 valid766

theorem f767 : RowForcing.Closed 15 s767 :=
  checked [⟨s766,f766⟩] seg767 valid767

theorem f768 : RowForcing.Closed 15 s768 :=
  checked [⟨s767,f767⟩] seg768 valid768

theorem f769 : RowForcing.Closed 15 s769 :=
  checked [] seg769 valid769

theorem f770 : RowForcing.Closed 15 s770 :=
  checked [] seg770 valid770

theorem f771 : RowForcing.Closed 15 s771 :=
  checked [⟨s770,f770⟩] seg771 valid771

theorem f772 : RowForcing.Closed 15 s772 :=
  checked [⟨s771,f771⟩] seg772 valid772

theorem f773 : RowForcing.Closed 15 s773 :=
  checked [] seg773 valid773

theorem f774 : RowForcing.Closed 15 s774 :=
  checked [⟨s773,f773⟩] seg774 valid774

theorem f775 : RowForcing.Closed 15 s775 :=
  checked [⟨s774,f774⟩] seg775 valid775

theorem f776 : RowForcing.Closed 15 s776 :=
  checked [] seg776 valid776

theorem f777 : RowForcing.Closed 15 s777 :=
  checked [⟨s776,f776⟩] seg777 valid777

theorem f778 : RowForcing.Closed 15 s778 :=
  checked [⟨s777,f777⟩] seg778 valid778

theorem f779 : RowForcing.Closed 15 s779 :=
  checked [⟨s778,f778⟩] seg779 valid779

theorem f780 : RowForcing.Closed 15 s780 :=
  checked [⟨s772,f772⟩,⟨s775,f775⟩,⟨s778,f778⟩,⟨s779,f779⟩] seg780 valid780

theorem f781 : RowForcing.Closed 15 s781 :=
  checked [⟨s772,f772⟩,⟨s775,f775⟩,⟨s780,f780⟩] seg781 valid781

theorem f782 : RowForcing.Closed 15 s782 :=
  checked [⟨s768,f768⟩,⟨s753,f753⟩,⟨s781,f781⟩] seg782 valid782

theorem f783 : RowForcing.Closed 15 s783 :=
  checked [⟨s718,f718⟩,⟨s714,f714⟩,⟨s772,f772⟩,⟨s782,f782⟩] seg783 valid783

theorem f784 : RowForcing.Closed 15 s784 :=
  checked [⟨s783,f783⟩] seg784 valid784

theorem f785 : RowForcing.Closed 15 s785 :=
  checked [] seg785 valid785

theorem f786 : RowForcing.Closed 15 s786 :=
  checked [⟨s769,f769⟩,⟨s784,f784⟩,⟨s785,f785⟩] seg786 valid786

theorem f787 : RowForcing.Closed 15 s787 :=
  checked [⟨s753,f753⟩,⟨s768,f768⟩,⟨s786,f786⟩] seg787 valid787

theorem f788 : RowForcing.Closed 15 s788 :=
  checked [⟨s714,f714⟩,⟨s718,f718⟩,⟨s787,f787⟩] seg788 valid788

theorem f789 : RowForcing.Closed 15 s789 :=
  checked [] seg789 valid789

theorem f790 : RowForcing.Closed 15 s790 :=
  checked [⟨s789,f789⟩] seg790 valid790

theorem f791 : RowForcing.Closed 15 s791 :=
  checked [⟨s790,f790⟩] seg791 valid791

theorem f792 : RowForcing.Closed 15 s792 :=
  checked [⟨s791,f791⟩] seg792 valid792

theorem f793 : RowForcing.Closed 15 s793 :=
  checked [⟨s792,f792⟩] seg793 valid793

theorem f794 : RowForcing.Closed 15 s794 :=
  checked [] seg794 valid794

theorem f795 : RowForcing.Closed 15 s795 :=
  checked [⟨s794,f794⟩] seg795 valid795

theorem f796 : RowForcing.Closed 15 s796 :=
  checked [⟨s795,f795⟩] seg796 valid796

theorem f797 : RowForcing.Closed 15 s797 :=
  checked [⟨s793,f793⟩,⟨s796,f796⟩] seg797 valid797

theorem f798 : RowForcing.Closed 15 s798 :=
  checked [⟨s793,f793⟩,⟨s797,f797⟩] seg798 valid798

theorem f799 : RowForcing.Closed 15 s799 :=
  checked [⟨s798,f798⟩] seg799 valid799

theorem f800 : RowForcing.Closed 15 s800 :=
  checked [⟨s799,f799⟩] seg800 valid800

theorem f801 : RowForcing.Closed 15 s801 :=
  checked [⟨s800,f800⟩,⟨s701,f701⟩] seg801 valid801

theorem f802 : RowForcing.Closed 15 s802 :=
  checked [] seg802 valid802

theorem f803 : RowForcing.Closed 15 s803 :=
  checked [⟨s802,f802⟩] seg803 valid803

theorem f804 : RowForcing.Closed 15 s804 :=
  checked [⟨s803,f803⟩] seg804 valid804

theorem f805 : RowForcing.Closed 15 s805 :=
  checked [] seg805 valid805

theorem f806 : RowForcing.Closed 15 s806 :=
  checked [⟨s805,f805⟩] seg806 valid806

theorem f807 : RowForcing.Closed 15 s807 :=
  checked [⟨s804,f804⟩,⟨s806,f806⟩] seg807 valid807

theorem f808 : RowForcing.Closed 15 s808 :=
  checked [⟨s807,f807⟩] seg808 valid808

theorem f809 : RowForcing.Closed 15 s809 :=
  checked [⟨s808,f808⟩] seg809 valid809

theorem f810 : RowForcing.Closed 15 s810 :=
  checked [⟨s809,f809⟩] seg810 valid810

theorem f811 : RowForcing.Closed 15 s811 :=
  checked [⟨s810,f810⟩] seg811 valid811

theorem f812 : RowForcing.Closed 15 s812 :=
  checked [] seg812 valid812

theorem f813 : RowForcing.Closed 15 s813 :=
  checked [⟨s812,f812⟩] seg813 valid813

theorem f814 : RowForcing.Closed 15 s814 :=
  checked [⟨s813,f813⟩] seg814 valid814

theorem f815 : RowForcing.Closed 15 s815 :=
  checked [] seg815 valid815

theorem f816 : RowForcing.Closed 15 s816 :=
  checked [⟨s815,f815⟩] seg816 valid816

theorem f817 : RowForcing.Closed 15 s817 :=
  checked [⟨s814,f814⟩,⟨s816,f816⟩] seg817 valid817

theorem f818 : RowForcing.Closed 15 s818 :=
  checked [⟨s817,f817⟩] seg818 valid818

theorem f819 : RowForcing.Closed 15 s819 :=
  checked [⟨s818,f818⟩] seg819 valid819

theorem f820 : RowForcing.Closed 15 s820 :=
  checked [] seg820 valid820

theorem f821 : RowForcing.Closed 15 s821 :=
  checked [⟨s820,f820⟩] seg821 valid821

theorem f822 : RowForcing.Closed 15 s822 :=
  checked [⟨s821,f821⟩] seg822 valid822

theorem f823 : RowForcing.Closed 15 s823 :=
  checked [⟨s822,f822⟩] seg823 valid823

theorem f824 : RowForcing.Closed 15 s824 :=
  checked [⟨s819,f819⟩,⟨s823,f823⟩] seg824 valid824

theorem f825 : RowForcing.Closed 15 s825 :=
  checked [⟨s811,f811⟩,⟨s824,f824⟩] seg825 valid825

theorem f826 : RowForcing.Closed 15 s826 :=
  checked [] seg826 valid826

theorem f827 : RowForcing.Closed 15 s827 :=
  checked [] seg827 valid827

theorem f828 : RowForcing.Closed 15 s828 :=
  checked [⟨s827,f827⟩] seg828 valid828

theorem f829 : RowForcing.Closed 15 s829 :=
  checked [⟨s828,f828⟩] seg829 valid829

theorem f830 : RowForcing.Closed 15 s830 :=
  checked [] seg830 valid830

theorem f831 : RowForcing.Closed 15 s831 :=
  checked [⟨s830,f830⟩] seg831 valid831

theorem f832 : RowForcing.Closed 15 s832 :=
  checked [⟨s829,f829⟩,⟨s826,f826⟩,⟨s831,f831⟩] seg832 valid832

theorem f833 : RowForcing.Closed 15 s833 :=
  checked [⟨s826,f826⟩,⟨s832,f832⟩] seg833 valid833

theorem f834 : RowForcing.Closed 15 s834 :=
  checked [⟨s833,f833⟩] seg834 valid834

theorem f835 : RowForcing.Closed 15 s835 :=
  checked [⟨s834,f834⟩] seg835 valid835

theorem f836 : RowForcing.Closed 15 s836 :=
  checked [⟨s835,f835⟩] seg836 valid836

theorem f837 : RowForcing.Closed 15 s837 :=
  checked [⟨s836,f836⟩] seg837 valid837

theorem f838 : RowForcing.Closed 15 s838 :=
  checked [⟨s825,f825⟩] seg838 valid838

theorem f839 : RowForcing.Closed 15 s839 :=
  checked [] seg839 valid839

theorem f840 : RowForcing.Closed 15 s840 :=
  checked [⟨s839,f839⟩] seg840 valid840

theorem f841 : RowForcing.Closed 15 s841 :=
  checked [⟨s840,f840⟩] seg841 valid841

theorem f842 : RowForcing.Closed 15 s842 :=
  checked [⟨s841,f841⟩] seg842 valid842

theorem f843 : RowForcing.Closed 15 s843 :=
  checked [⟨s842,f842⟩] seg843 valid843

theorem f844 : RowForcing.Closed 15 s844 :=
  checked [⟨s843,f843⟩] seg844 valid844

theorem f845 : RowForcing.Closed 15 s845 :=
  checked [⟨s844,f844⟩] seg845 valid845

theorem f846 : RowForcing.Closed 15 s846 :=
  checked [⟨s686,f686⟩] seg846 valid846

theorem f847 : RowForcing.Closed 15 s847 :=
  checked [⟨s680,f680⟩] seg847 valid847

theorem f848 : RowForcing.Closed 15 s848 :=
  checked [] seg848 valid848

theorem f849 : RowForcing.Closed 15 s849 :=
  checked [⟨s848,f848⟩] seg849 valid849

theorem f850 : RowForcing.Closed 15 s850 :=
  checked [⟨s849,f849⟩] seg850 valid850

theorem f851 : RowForcing.Closed 15 s851 :=
  checked [⟨s850,f850⟩] seg851 valid851

theorem f852 : RowForcing.Closed 15 s852 :=
  checked [⟨s847,f847⟩,⟨s851,f851⟩] seg852 valid852

theorem f853 : RowForcing.Closed 15 s853 :=
  checked [⟨s845,f845⟩] seg853 valid853

theorem f854 : RowForcing.Closed 15 s854 :=
  checked [⟨s801,f801⟩] seg854 valid854

theorem f855 : RowForcing.Closed 15 s855 :=
  checked [] seg855 valid855

theorem f856 : RowForcing.Closed 15 s856 :=
  checked [⟨s855,f855⟩,⟨s852,f852⟩] seg856 valid856

theorem f857 : RowForcing.Closed 15 s857 :=
  checked [⟨s856,f856⟩] seg857 valid857

theorem f858 : RowForcing.Closed 15 s858 :=
  checked [⟨s857,f857⟩] seg858 valid858

theorem f859 : RowForcing.Closed 15 s859 :=
  checked [] seg859 valid859

theorem f860 : RowForcing.Closed 15 s860 :=
  checked [⟨s859,f859⟩,⟨s852,f852⟩,⟨s701,f701⟩] seg860 valid860

theorem f861 : RowForcing.Closed 15 s861 :=
  checked [⟨s860,f860⟩] seg861 valid861

theorem f862 : RowForcing.Closed 15 s862 :=
  checked [⟨s858,f858⟩,⟨s861,f861⟩] seg862 valid862

theorem f863 : RowForcing.Closed 15 s863 :=
  checked [⟨s862,f862⟩] seg863 valid863

theorem f864 : RowForcing.Closed 15 s864 :=
  checked [⟨s788,f788⟩,⟨s863,f863⟩] seg864 valid864

theorem f865 : RowForcing.Closed 15 s865 :=
  checked [⟨s863,f863⟩] seg865 valid865

theorem f866 : RowForcing.Closed 15 s866 :=
  checked [⟨s864,f864⟩,⟨s865,f865⟩,⟨s788,f788⟩] seg866 valid866

theorem f867 : RowForcing.Closed 15 s867 :=
  checked [⟨s864,f864⟩,⟨s866,f866⟩] seg867 valid867

theorem f868 : RowForcing.Closed 15 s868 :=
  checked [⟨s863,f863⟩,⟨s867,f867⟩] seg868 valid868

theorem f869 : RowForcing.Closed 15 s869 :=
  checked [⟨s837,f837⟩] seg869 valid869

theorem f870 : RowForcing.Closed 15 s870 :=
  checked [⟨s868,f868⟩] seg870 valid870

theorem f871 : RowForcing.Closed 15 s871 :=
  checked [⟨s788,f788⟩] seg871 valid871

theorem f872 : RowForcing.Closed 15 s872 :=
  checked [⟨s680,f680⟩] seg872 valid872

theorem f873 : RowForcing.Closed 15 s873 :=
  checked [⟨s862,f862⟩] seg873 valid873

theorem f874 : RowForcing.Closed 15 s874 :=
  checked [⟨s701,f701⟩] seg874 valid874

theorem f875 : RowForcing.Closed 15 s875 :=
  checked [⟨s852,f852⟩] seg875 valid875

theorem f876 : RowForcing.Closed 15 s876 :=
  checked [⟨s665,f665⟩] seg876 valid876

theorem f877 : RowForcing.Closed 15 s877 :=
  checked [⟨s655,f655⟩] seg877 valid877

theorem f878 : RowForcing.Closed 15 s878 :=
  checked [] seg878 valid878

theorem f879 : RowForcing.Closed 15 s879 :=
  checked [] seg879 valid879

theorem f880 : RowForcing.Closed 15 s880 :=
  checked [] seg880 valid880

theorem f881 : RowForcing.Closed 15 s881 :=
  checked [⟨s878,f878⟩,⟨s879,f879⟩,⟨s880,f880⟩] seg881 valid881

theorem f882 : RowForcing.Closed 15 s882 :=
  checked [] seg882 valid882

theorem f883 : RowForcing.Closed 15 s883 :=
  checked [] seg883 valid883

theorem f884 : RowForcing.Closed 15 s884 :=
  checked [⟨s883,f883⟩] seg884 valid884

theorem f885 : RowForcing.Closed 15 s885 :=
  checked [⟨s884,f884⟩] seg885 valid885

theorem f886 : RowForcing.Closed 15 s886 :=
  checked [⟨s885,f885⟩] seg886 valid886

theorem f887 : RowForcing.Closed 15 s887 :=
  checked [⟨s886,f886⟩] seg887 valid887

theorem f888 : RowForcing.Closed 15 s888 :=
  checked [⟨s887,f887⟩] seg888 valid888

theorem f889 : RowForcing.Closed 15 s889 :=
  checked [] seg889 valid889

theorem f890 : RowForcing.Closed 15 s890 :=
  checked [⟨s888,f888⟩] seg890 valid890

theorem f891 : RowForcing.Closed 15 s891 :=
  checked [⟨s882,f882⟩,⟨s888,f888⟩,⟨s889,f889⟩,⟨s871,f871⟩,⟨s890,f890⟩] seg891 valid891

theorem f892 : RowForcing.Closed 15 s892 :=
  checked [] seg892 valid892

theorem f893 : RowForcing.Closed 15 s893 :=
  checked [⟨s892,f892⟩] seg893 valid893

theorem f894 : RowForcing.Closed 15 s894 :=
  checked [⟨s893,f893⟩] seg894 valid894

theorem f895 : RowForcing.Closed 15 s895 :=
  checked [⟨s894,f894⟩] seg895 valid895

theorem f896 : RowForcing.Closed 15 s896 :=
  checked [⟨s895,f895⟩] seg896 valid896

theorem f897 : RowForcing.Closed 15 s897 :=
  checked [⟨s896,f896⟩] seg897 valid897

theorem f898 : RowForcing.Closed 15 s898 :=
  checked [⟨s897,f897⟩] seg898 valid898

theorem f899 : RowForcing.Closed 15 s899 :=
  checked [] seg899 valid899

theorem f900 : RowForcing.Closed 15 s900 :=
  checked [⟨s899,f899⟩] seg900 valid900

theorem f901 : RowForcing.Closed 15 s901 :=
  checked [⟨s900,f900⟩] seg901 valid901

theorem f902 : RowForcing.Closed 15 s902 :=
  checked [⟨s901,f901⟩] seg902 valid902

theorem f903 : RowForcing.Closed 15 s903 :=
  checked [⟨s902,f902⟩] seg903 valid903

theorem f904 : RowForcing.Closed 15 s904 :=
  checked [] seg904 valid904

theorem f905 : RowForcing.Closed 15 s905 :=
  checked [⟨s904,f904⟩] seg905 valid905

theorem f906 : RowForcing.Closed 15 s906 :=
  checked [⟨s905,f905⟩] seg906 valid906

theorem f907 : RowForcing.Closed 15 s907 :=
  checked [] seg907 valid907

theorem f908 : RowForcing.Closed 15 s908 :=
  checked [⟨s907,f907⟩] seg908 valid908

theorem f909 : RowForcing.Closed 15 s909 :=
  checked [⟨s906,f906⟩,⟨s908,f908⟩] seg909 valid909

theorem f910 : RowForcing.Closed 15 s910 :=
  checked [⟨s909,f909⟩] seg910 valid910

theorem f911 : RowForcing.Closed 15 s911 :=
  checked [⟨s910,f910⟩] seg911 valid911

theorem f912 : RowForcing.Closed 15 s912 :=
  checked [] seg912 valid912

theorem f913 : RowForcing.Closed 15 s913 :=
  checked [⟨s912,f912⟩] seg913 valid913

theorem f914 : RowForcing.Closed 15 s914 :=
  checked [⟨s906,f906⟩,⟨s913,f913⟩] seg914 valid914

theorem f915 : RowForcing.Closed 15 s915 :=
  checked [⟨s911,f911⟩,⟨s914,f914⟩] seg915 valid915

theorem f916 : RowForcing.Closed 15 s916 :=
  checked [⟨s911,f911⟩,⟨s915,f915⟩] seg916 valid916

theorem f917 : RowForcing.Closed 15 s917 :=
  checked [⟨s906,f906⟩,⟨s916,f916⟩] seg917 valid917

theorem f918 : RowForcing.Closed 15 s918 :=
  checked [⟨s906,f906⟩,⟨s917,f917⟩] seg918 valid918

theorem f919 : RowForcing.Closed 15 s919 :=
  checked [⟨s903,f903⟩,⟨s918,f918⟩] seg919 valid919

theorem f920 : RowForcing.Closed 15 s920 :=
  checked [⟨s898,f898⟩,⟨s919,f919⟩] seg920 valid920

theorem f921 : RowForcing.Closed 15 s921 :=
  checked [] seg921 valid921

theorem f922 : RowForcing.Closed 15 s922 :=
  checked [⟨s921,f921⟩] seg922 valid922

theorem f923 : RowForcing.Closed 15 s923 :=
  checked [⟨s922,f922⟩] seg923 valid923

theorem f924 : RowForcing.Closed 15 s924 :=
  checked [] seg924 valid924

theorem f925 : RowForcing.Closed 15 s925 :=
  checked [⟨s924,f924⟩] seg925 valid925

theorem f926 : RowForcing.Closed 15 s926 :=
  checked [⟨s925,f925⟩] seg926 valid926

theorem f927 : RowForcing.Closed 15 s927 :=
  checked [] seg927 valid927

theorem f928 : RowForcing.Closed 15 s928 :=
  checked [⟨s927,f927⟩] seg928 valid928

theorem f929 : RowForcing.Closed 15 s929 :=
  checked [⟨s926,f926⟩,⟨s928,f928⟩] seg929 valid929

theorem f930 : RowForcing.Closed 15 s930 :=
  checked [⟨s923,f923⟩,⟨s929,f929⟩] seg930 valid930

theorem f931 : RowForcing.Closed 15 s931 :=
  checked [⟨s923,f923⟩,⟨s930,f930⟩] seg931 valid931

theorem f932 : RowForcing.Closed 15 s932 :=
  checked [⟨s931,f931⟩,⟨s881,f881⟩] seg932 valid932

theorem f933 : RowForcing.Closed 15 s933 :=
  checked [] seg933 valid933

theorem f934 : RowForcing.Closed 15 s934 :=
  checked [⟨s933,f933⟩] seg934 valid934

theorem f935 : RowForcing.Closed 15 s935 :=
  checked [] seg935 valid935

theorem f936 : RowForcing.Closed 15 s936 :=
  checked [⟨s935,f935⟩] seg936 valid936

theorem f937 : RowForcing.Closed 15 s937 :=
  checked [] seg937 valid937

theorem f938 : RowForcing.Closed 15 s938 :=
  checked [⟨s937,f937⟩] seg938 valid938

theorem f939 : RowForcing.Closed 15 s939 :=
  checked [⟨s938,f938⟩] seg939 valid939

theorem f940 : RowForcing.Closed 15 s940 :=
  checked [⟨s939,f939⟩] seg940 valid940

theorem f941 : RowForcing.Closed 15 s941 :=
  checked [] seg941 valid941

theorem f942 : RowForcing.Closed 15 s942 :=
  checked [⟨s941,f941⟩] seg942 valid942

theorem f943 : RowForcing.Closed 15 s943 :=
  checked [] seg943 valid943

theorem f944 : RowForcing.Closed 15 s944 :=
  checked [⟨s943,f943⟩] seg944 valid944

theorem f945 : RowForcing.Closed 15 s945 :=
  checked [⟨s942,f942⟩,⟨s944,f944⟩] seg945 valid945

theorem f946 : RowForcing.Closed 15 s946 :=
  checked [⟨s940,f940⟩,⟨s945,f945⟩] seg946 valid946

theorem f947 : RowForcing.Closed 15 s947 :=
  checked [⟨s946,f946⟩] seg947 valid947

theorem f948 : RowForcing.Closed 15 s948 :=
  checked [⟨s947,f947⟩] seg948 valid948

theorem f949 : RowForcing.Closed 15 s949 :=
  checked [⟨s948,f948⟩] seg949 valid949

theorem f950 : RowForcing.Closed 15 s950 :=
  checked [⟨s949,f949⟩] seg950 valid950

theorem f951 : RowForcing.Closed 15 s951 :=
  checked [⟨s950,f950⟩] seg951 valid951

theorem f952 : RowForcing.Closed 15 s952 :=
  checked [] seg952 valid952

theorem f953 : RowForcing.Closed 15 s953 :=
  checked [⟨s952,f952⟩] seg953 valid953

theorem f954 : RowForcing.Closed 15 s954 :=
  checked [⟨s953,f953⟩] seg954 valid954

theorem f955 : RowForcing.Closed 15 s955 :=
  checked [⟨s951,f951⟩,⟨s954,f954⟩] seg955 valid955

theorem f956 : RowForcing.Closed 15 s956 :=
  checked [] seg956 valid956

theorem f957 : RowForcing.Closed 15 s957 :=
  checked [⟨s956,f956⟩] seg957 valid957

theorem f958 : RowForcing.Closed 15 s958 :=
  checked [⟨s957,f957⟩] seg958 valid958

theorem f959 : RowForcing.Closed 15 s959 :=
  checked [] seg959 valid959

theorem f960 : RowForcing.Closed 15 s960 :=
  checked [] seg960 valid960

theorem f961 : RowForcing.Closed 15 s961 :=
  checked [⟨s959,f959⟩,⟨s686,f686⟩,⟨s960,f960⟩] seg961 valid961

theorem f962 : RowForcing.Closed 15 s962 :=
  checked [⟨s958,f958⟩,⟨s961,f961⟩] seg962 valid962

theorem f963 : RowForcing.Closed 15 s963 :=
  checked [⟨s958,f958⟩,⟨s962,f962⟩] seg963 valid963

theorem f964 : RowForcing.Closed 15 s964 :=
  checked [] seg964 valid964

theorem f965 : RowForcing.Closed 15 s965 :=
  checked [⟨s964,f964⟩] seg965 valid965

theorem f966 : RowForcing.Closed 15 s966 :=
  checked [⟨s965,f965⟩] seg966 valid966

theorem f967 : RowForcing.Closed 15 s967 :=
  checked [⟨s963,f963⟩,⟨s966,f966⟩] seg967 valid967

theorem f968 : RowForcing.Closed 15 s968 :=
  checked [] seg968 valid968

theorem f969 : RowForcing.Closed 15 s969 :=
  checked [⟨s968,f968⟩] seg969 valid969

theorem f970 : RowForcing.Closed 15 s970 :=
  checked [⟨s969,f969⟩] seg970 valid970

theorem f971 : RowForcing.Closed 15 s971 :=
  checked [⟨s970,f970⟩] seg971 valid971

theorem f972 : RowForcing.Closed 15 s972 :=
  checked [⟨s971,f971⟩] seg972 valid972

theorem f973 : RowForcing.Closed 15 s973 :=
  checked [⟨s972,f972⟩] seg973 valid973

theorem f974 : RowForcing.Closed 15 s974 :=
  checked [] seg974 valid974

theorem f975 : RowForcing.Closed 15 s975 :=
  checked [⟨s974,f974⟩] seg975 valid975

theorem f976 : RowForcing.Closed 15 s976 :=
  checked [⟨s975,f975⟩] seg976 valid976

theorem f977 : RowForcing.Closed 15 s977 :=
  checked [⟨s976,f976⟩] seg977 valid977

theorem f978 : RowForcing.Closed 15 s978 :=
  checked [⟨s977,f977⟩] seg978 valid978

theorem f979 : RowForcing.Closed 15 s979 :=
  checked [⟨s978,f978⟩] seg979 valid979

theorem f980 : RowForcing.Closed 15 s980 :=
  checked [] seg980 valid980

theorem f981 : RowForcing.Closed 15 s981 :=
  checked [⟨s980,f980⟩] seg981 valid981

theorem f982 : RowForcing.Closed 15 s982 :=
  checked [⟨s981,f981⟩] seg982 valid982

theorem f983 : RowForcing.Closed 15 s983 :=
  checked [⟨s982,f982⟩] seg983 valid983

theorem f984 : RowForcing.Closed 15 s984 :=
  checked [⟨s979,f979⟩,⟨s983,f983⟩] seg984 valid984

theorem f985 : RowForcing.Closed 15 s985 :=
  checked [⟨s973,f973⟩,⟨s984,f984⟩] seg985 valid985

theorem f986 : RowForcing.Closed 15 s986 :=
  checked [] seg986 valid986

theorem f987 : RowForcing.Closed 15 s987 :=
  checked [⟨s986,f986⟩] seg987 valid987

theorem f988 : RowForcing.Closed 15 s988 :=
  checked [⟨s987,f987⟩] seg988 valid988

theorem f989 : RowForcing.Closed 15 s989 :=
  checked [⟨s988,f988⟩] seg989 valid989

theorem f990 : RowForcing.Closed 15 s990 :=
  checked [] seg990 valid990

theorem f991 : RowForcing.Closed 15 s991 :=
  checked [⟨s990,f990⟩] seg991 valid991

theorem f992 : RowForcing.Closed 15 s992 :=
  checked [⟨s991,f991⟩] seg992 valid992

theorem f993 : RowForcing.Closed 15 s993 :=
  checked [⟨s992,f992⟩] seg993 valid993

theorem f994 : RowForcing.Closed 15 s994 :=
  checked [⟨s993,f993⟩] seg994 valid994

theorem f995 : RowForcing.Closed 15 s995 :=
  checked [⟨s994,f994⟩] seg995 valid995

theorem f996 : RowForcing.Closed 15 s996 :=
  checked [] seg996 valid996

theorem f997 : RowForcing.Closed 15 s997 :=
  checked [⟨s996,f996⟩] seg997 valid997

theorem f998 : RowForcing.Closed 15 s998 :=
  checked [⟨s997,f997⟩] seg998 valid998

theorem f999 : RowForcing.Closed 15 s999 :=
  checked [⟨s998,f998⟩] seg999 valid999

theorem f1000 : RowForcing.Closed 15 s1000 :=
  checked [⟨s995,f995⟩,⟨s999,f999⟩] seg1000 valid1000

theorem f1001 : RowForcing.Closed 15 s1001 :=
  checked [⟨s989,f989⟩,⟨s1000,f1000⟩] seg1001 valid1001

theorem f1002 : RowForcing.Closed 15 s1002 :=
  checked [] seg1002 valid1002

theorem f1003 : RowForcing.Closed 15 s1003 :=
  checked [⟨s1002,f1002⟩] seg1003 valid1003

theorem f1004 : RowForcing.Closed 15 s1004 :=
  checked [⟨s1003,f1003⟩] seg1004 valid1004

theorem f1005 : RowForcing.Closed 15 s1005 :=
  checked [⟨s1004,f1004⟩] seg1005 valid1005

theorem f1006 : RowForcing.Closed 15 s1006 :=
  checked [] seg1006 valid1006

theorem f1007 : RowForcing.Closed 15 s1007 :=
  checked [⟨s1006,f1006⟩] seg1007 valid1007

theorem f1008 : RowForcing.Closed 15 s1008 :=
  checked [⟨s1005,f1005⟩,⟨s1007,f1007⟩] seg1008 valid1008

theorem f1009 : RowForcing.Closed 15 s1009 :=
  checked [⟨s1008,f1008⟩] seg1009 valid1009

theorem f1010 : RowForcing.Closed 15 s1010 :=
  checked [⟨s1009,f1009⟩] seg1010 valid1010

theorem f1011 : RowForcing.Closed 15 s1011 :=
  checked [] seg1011 valid1011

theorem f1012 : RowForcing.Closed 15 s1012 :=
  checked [] seg1012 valid1012

theorem f1013 : RowForcing.Closed 15 s1013 :=
  checked [⟨s1012,f1012⟩] seg1013 valid1013

theorem f1014 : RowForcing.Closed 15 s1014 :=
  checked [⟨s1013,f1013⟩] seg1014 valid1014

theorem f1015 : RowForcing.Closed 15 s1015 :=
  checked [⟨s1014,f1014⟩] seg1015 valid1015

theorem f1016 : RowForcing.Closed 15 s1016 :=
  checked [] seg1016 valid1016

theorem f1017 : RowForcing.Closed 15 s1017 :=
  checked [⟨s1016,f1016⟩] seg1017 valid1017

theorem f1018 : RowForcing.Closed 15 s1018 :=
  checked [⟨s1017,f1017⟩] seg1018 valid1018

theorem f1019 : RowForcing.Closed 15 s1019 :=
  checked [] seg1019 valid1019

theorem f1020 : RowForcing.Closed 15 s1020 :=
  checked [⟨s1019,f1019⟩] seg1020 valid1020

theorem f1021 : RowForcing.Closed 15 s1021 :=
  checked [⟨s1018,f1018⟩,⟨s1020,f1020⟩] seg1021 valid1021

theorem f1022 : RowForcing.Closed 15 s1022 :=
  checked [⟨s1015,f1015⟩,⟨s1021,f1021⟩] seg1022 valid1022

theorem f1023 : RowForcing.Closed 15 s1023 :=
  checked [⟨s1011,f1011⟩,⟨s1022,f1022⟩] seg1023 valid1023

theorem f1024 : RowForcing.Closed 15 s1024 :=
  checked [⟨s1023,f1023⟩] seg1024 valid1024

theorem f1025 : RowForcing.Closed 15 s1025 :=
  checked [] seg1025 valid1025

theorem f1026 : RowForcing.Closed 15 s1026 :=
  checked [⟨s1025,f1025⟩] seg1026 valid1026

theorem f1027 : RowForcing.Closed 15 s1027 :=
  checked [⟨s1026,f1026⟩] seg1027 valid1027

theorem f1028 : RowForcing.Closed 15 s1028 :=
  checked [] seg1028 valid1028

theorem f1029 : RowForcing.Closed 15 s1029 :=
  checked [⟨s1028,f1028⟩] seg1029 valid1029

theorem f1030 : RowForcing.Closed 15 s1030 :=
  checked [⟨s1027,f1027⟩,⟨s1029,f1029⟩] seg1030 valid1030

theorem f1031 : RowForcing.Closed 15 s1031 :=
  checked [⟨s1030,f1030⟩] seg1031 valid1031

theorem f1032 : RowForcing.Closed 15 s1032 :=
  checked [⟨s1027,f1027⟩,⟨s1031,f1031⟩] seg1032 valid1032

theorem f1033 : RowForcing.Closed 15 s1033 :=
  checked [⟨s1001,f1001⟩,⟨s1032,f1032⟩] seg1033 valid1033

theorem f1034 : RowForcing.Closed 15 s1034 :=
  checked [] seg1034 valid1034

theorem f1035 : RowForcing.Closed 15 s1035 :=
  checked [⟨s1034,f1034⟩] seg1035 valid1035

theorem f1036 : RowForcing.Closed 15 s1036 :=
  checked [⟨s1035,f1035⟩] seg1036 valid1036

theorem f1037 : RowForcing.Closed 15 s1037 :=
  checked [⟨s1036,f1036⟩] seg1037 valid1037

theorem f1038 : RowForcing.Closed 15 s1038 :=
  checked [⟨s1037,f1037⟩] seg1038 valid1038

theorem f1039 : RowForcing.Closed 15 s1039 :=
  checked [⟨s1038,f1038⟩] seg1039 valid1039

theorem f1040 : RowForcing.Closed 15 s1040 :=
  checked [] seg1040 valid1040

theorem f1041 : RowForcing.Closed 15 s1041 :=
  checked [⟨s1040,f1040⟩] seg1041 valid1041

theorem f1042 : RowForcing.Closed 15 s1042 :=
  checked [⟨s1041,f1041⟩] seg1042 valid1042

theorem f1043 : RowForcing.Closed 15 s1043 :=
  checked [⟨s1042,f1042⟩] seg1043 valid1043

theorem f1044 : RowForcing.Closed 15 s1044 :=
  checked [⟨s1039,f1039⟩,⟨s1043,f1043⟩] seg1044 valid1044

theorem f1045 : RowForcing.Closed 15 s1045 :=
  checked [⟨s1039,f1039⟩,⟨s1044,f1044⟩] seg1045 valid1045

theorem f1046 : RowForcing.Closed 15 s1046 :=
  checked [⟨s1045,f1045⟩] seg1046 valid1046

theorem f1047 : RowForcing.Closed 15 s1047 :=
  checked [] seg1047 valid1047

theorem f1048 : RowForcing.Closed 15 s1048 :=
  checked [⟨s1047,f1047⟩] seg1048 valid1048

theorem f1049 : RowForcing.Closed 15 s1049 :=
  checked [⟨s1048,f1048⟩] seg1049 valid1049

theorem f1050 : RowForcing.Closed 15 s1050 :=
  checked [⟨s1046,f1046⟩,⟨s1049,f1049⟩] seg1050 valid1050

theorem f1051 : RowForcing.Closed 15 s1051 :=
  checked [] seg1051 valid1051

theorem f1052 : RowForcing.Closed 15 s1052 :=
  checked [⟨s1051,f1051⟩,⟨s1033,f1033⟩] seg1052 valid1052

theorem f1053 : RowForcing.Closed 15 s1053 :=
  checked [⟨s1033,f1033⟩,⟨s1052,f1052⟩] seg1053 valid1053

theorem f1054 : RowForcing.Closed 15 s1054 :=
  checked [] seg1054 valid1054

theorem f1055 : RowForcing.Closed 15 s1055 :=
  checked [] seg1055 valid1055

theorem f1056 : RowForcing.Closed 15 s1056 :=
  checked [⟨s1055,f1055⟩] seg1056 valid1056

theorem f1057 : RowForcing.Closed 15 s1057 :=
  checked [] seg1057 valid1057

theorem f1058 : RowForcing.Closed 15 s1058 :=
  checked [⟨s1057,f1057⟩] seg1058 valid1058

theorem f1059 : RowForcing.Closed 15 s1059 :=
  checked [⟨s1058,f1058⟩] seg1059 valid1059

theorem f1060 : RowForcing.Closed 15 s1060 :=
  checked [⟨s1054,f1054⟩,⟨s1033,f1033⟩,⟨s1056,f1056⟩,⟨s1059,f1059⟩] seg1060 valid1060

theorem f1061 : RowForcing.Closed 15 s1061 :=
  checked [⟨s1053,f1053⟩,⟨s1060,f1060⟩] seg1061 valid1061

theorem f1062 : RowForcing.Closed 15 s1062 :=
  checked [⟨s1053,f1053⟩,⟨s1061,f1061⟩] seg1062 valid1062

theorem f1063 : RowForcing.Closed 15 s1063 :=
  checked [] seg1063 valid1063

theorem f1064 : RowForcing.Closed 15 s1064 :=
  checked [⟨s1063,f1063⟩,⟨s1033,f1033⟩] seg1064 valid1064

theorem f1065 : RowForcing.Closed 15 s1065 :=
  checked [] seg1065 valid1065

theorem f1066 : RowForcing.Closed 15 s1066 :=
  checked [⟨s1065,f1065⟩,⟨s1033,f1033⟩] seg1066 valid1066

theorem f1067 : RowForcing.Closed 15 s1067 :=
  checked [⟨s1066,f1066⟩] seg1067 valid1067

theorem f1068 : RowForcing.Closed 15 s1068 :=
  checked [⟨s1067,f1067⟩] seg1068 valid1068

theorem f1069 : RowForcing.Closed 15 s1069 :=
  checked [] seg1069 valid1069

theorem f1070 : RowForcing.Closed 15 s1070 :=
  checked [⟨s1068,f1068⟩] seg1070 valid1070

theorem f1071 : RowForcing.Closed 15 s1071 :=
  checked [⟨s1068,f1068⟩] seg1071 valid1071

theorem f1072 : RowForcing.Closed 15 s1072 :=
  checked [⟨s1069,f1069⟩,⟨s1033,f1033⟩,⟨s1070,f1070⟩,⟨s1071,f1071⟩] seg1072 valid1072

theorem f1073 : RowForcing.Closed 15 s1073 :=
  checked [⟨s1001,f1001⟩,⟨s1062,f1062⟩,⟨s1064,f1064⟩,⟨s1068,f1068⟩,⟨s1072,f1072⟩] seg1073 valid1073

theorem f1074 : RowForcing.Closed 15 s1074 :=
  checked [⟨s1001,f1001⟩,⟨s1062,f1062⟩,⟨s1064,f1064⟩,⟨s1073,f1073⟩] seg1074 valid1074

theorem f1075 : RowForcing.Closed 15 s1075 :=
  checked [⟨s1033,f1033⟩,⟨s1024,f1024⟩,⟨s1001,f1001⟩,⟨s1050,f1050⟩,⟨s1074,f1074⟩] seg1075 valid1075

theorem f1076 : RowForcing.Closed 15 s1076 :=
  checked [⟨s1010,f1010⟩,⟨s1024,f1024⟩,⟨s1075,f1075⟩] seg1076 valid1076

theorem f1077 : RowForcing.Closed 15 s1077 :=
  checked [⟨s985,f985⟩,⟨s1001,f1001⟩,⟨s1076,f1076⟩] seg1077 valid1077

end ErdosGyarfas.Rows.K15
