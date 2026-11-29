import ErdosGyarfas.Rows.K15Data72
import ErdosGyarfas.Rows.K15Proof71

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f15800 : RowForcing.Closed 15 s15800 :=
  checked [] seg15800 valid15800

theorem f15801 : RowForcing.Closed 15 s15801 :=
  checked [⟨s15800,f15800⟩,⟨s14010,f14010⟩] seg15801 valid15801

theorem f15802 : RowForcing.Closed 15 s15802 :=
  checked [⟨s15777,f15777⟩,⟨s15799,f15799⟩,⟨s15801,f15801⟩] seg15802 valid15802

theorem f15803 : RowForcing.Closed 15 s15803 :=
  checked [⟨s15793,f15793⟩,⟨s15796,f15796⟩,⟨s15802,f15802⟩] seg15803 valid15803

theorem f15804 : RowForcing.Closed 15 s15804 :=
  checked [⟨s15785,f15785⟩,⟨s15803,f15803⟩] seg15804 valid15804

theorem f15805 : RowForcing.Closed 15 s15805 :=
  checked [] seg15805 valid15805

theorem f15806 : RowForcing.Closed 15 s15806 :=
  checked [⟨s15805,f15805⟩] seg15806 valid15806

theorem f15807 : RowForcing.Closed 15 s15807 :=
  checked [⟨s14010,f14010⟩] seg15807 valid15807

theorem f15808 : RowForcing.Closed 15 s15808 :=
  checked [⟨s14807,f14807⟩,⟨s15807,f15807⟩,⟨s14010,f14010⟩] seg15808 valid15808

theorem f15809 : RowForcing.Closed 15 s15809 :=
  checked [⟨s15808,f15808⟩] seg15809 valid15809

theorem f15810 : RowForcing.Closed 15 s15810 :=
  checked [⟨s13606,f13606⟩,⟨s15777,f15777⟩,⟨s12258,f12258⟩,⟨s15806,f15806⟩,⟨s15809,f15809⟩,⟨s13764,f13764⟩] seg15810 valid15810

theorem f15811 : RowForcing.Closed 15 s15811 :=
  checked [] seg15811 valid15811

theorem f15812 : RowForcing.Closed 15 s15812 :=
  checked [⟨s12470,f12470⟩] seg15812 valid15812

theorem f15813 : RowForcing.Closed 15 s15813 :=
  checked [⟨s15812,f15812⟩] seg15813 valid15813

theorem f15814 : RowForcing.Closed 15 s15814 :=
  checked [⟨s15813,f15813⟩] seg15814 valid15814

theorem f15815 : RowForcing.Closed 15 s15815 :=
  checked [⟨s6725,f6725⟩,⟨s15814,f15814⟩,⟨s14807,f14807⟩] seg15815 valid15815

theorem f15816 : RowForcing.Closed 15 s15816 :=
  checked [] seg15816 valid15816

theorem f15817 : RowForcing.Closed 15 s15817 :=
  checked [⟨s15816,f15816⟩] seg15817 valid15817

theorem f15818 : RowForcing.Closed 15 s15818 :=
  checked [⟨s15817,f15817⟩] seg15818 valid15818

theorem f15819 : RowForcing.Closed 15 s15819 :=
  checked [] seg15819 valid15819

theorem f15820 : RowForcing.Closed 15 s15820 :=
  checked [⟨s15819,f15819⟩] seg15820 valid15820

theorem f15821 : RowForcing.Closed 15 s15821 :=
  checked [⟨s15818,f15818⟩,⟨s15820,f15820⟩] seg15821 valid15821

theorem f15822 : RowForcing.Closed 15 s15822 :=
  checked [⟨s15821,f15821⟩] seg15822 valid15822

theorem f15823 : RowForcing.Closed 15 s15823 :=
  checked [⟨s15822,f15822⟩] seg15823 valid15823

theorem f15824 : RowForcing.Closed 15 s15824 :=
  checked [⟨s15823,f15823⟩] seg15824 valid15824

theorem f15825 : RowForcing.Closed 15 s15825 :=
  checked [] seg15825 valid15825

theorem f15826 : RowForcing.Closed 15 s15826 :=
  checked [⟨s15825,f15825⟩] seg15826 valid15826

theorem f15827 : RowForcing.Closed 15 s15827 :=
  checked [⟨s15826,f15826⟩] seg15827 valid15827

theorem f15828 : RowForcing.Closed 15 s15828 :=
  checked [] seg15828 valid15828

theorem f15829 : RowForcing.Closed 15 s15829 :=
  checked [⟨s15828,f15828⟩] seg15829 valid15829

theorem f15830 : RowForcing.Closed 15 s15830 :=
  checked [⟨s15827,f15827⟩,⟨s15829,f15829⟩] seg15830 valid15830

theorem f15831 : RowForcing.Closed 15 s15831 :=
  checked [⟨s15824,f15824⟩,⟨s15830,f15830⟩] seg15831 valid15831

theorem f15832 : RowForcing.Closed 15 s15832 :=
  checked [⟨s15824,f15824⟩,⟨s15831,f15831⟩] seg15832 valid15832

theorem f15833 : RowForcing.Closed 15 s15833 :=
  checked [⟨s15824,f15824⟩,⟨s15832,f15832⟩] seg15833 valid15833

theorem f15834 : RowForcing.Closed 15 s15834 :=
  checked [⟨s15833,f15833⟩] seg15834 valid15834

theorem f15835 : RowForcing.Closed 15 s15835 :=
  checked [⟨s15834,f15834⟩] seg15835 valid15835

theorem f15836 : RowForcing.Closed 15 s15836 :=
  checked [⟨s15835,f15835⟩] seg15836 valid15836

theorem f15837 : RowForcing.Closed 15 s15837 :=
  checked [⟨s15835,f15835⟩,⟨s15836,f15836⟩] seg15837 valid15837

theorem f15838 : RowForcing.Closed 15 s15838 :=
  checked [⟨s15815,f15815⟩,⟨s15837,f15837⟩] seg15838 valid15838

theorem f15839 : RowForcing.Closed 15 s15839 :=
  checked [] seg15839 valid15839

theorem f15840 : RowForcing.Closed 15 s15840 :=
  checked [⟨s14356,f14356⟩,⟨s15839,f15839⟩,⟨s12787,f12787⟩] seg15840 valid15840

theorem f15841 : RowForcing.Closed 15 s15841 :=
  checked [] seg15841 valid15841

theorem f15842 : RowForcing.Closed 15 s15842 :=
  checked [⟨s15841,f15841⟩] seg15842 valid15842

theorem f15843 : RowForcing.Closed 15 s15843 :=
  checked [] seg15843 valid15843

theorem f15844 : RowForcing.Closed 15 s15844 :=
  checked [⟨s15843,f15843⟩] seg15844 valid15844

theorem f15845 : RowForcing.Closed 15 s15845 :=
  checked [⟨s15838,f15838⟩,⟨s15842,f15842⟩,⟨s15844,f15844⟩] seg15845 valid15845

theorem f15846 : RowForcing.Closed 15 s15846 :=
  checked [⟨s15840,f15840⟩,⟨s15845,f15845⟩] seg15846 valid15846

theorem f15847 : RowForcing.Closed 15 s15847 :=
  checked [⟨s14807,f14807⟩] seg15847 valid15847

theorem f15848 : RowForcing.Closed 15 s15848 :=
  checked [⟨s15846,f15846⟩,⟨s15714,f15714⟩,⟨s15847,f15847⟩] seg15848 valid15848

theorem f15849 : RowForcing.Closed 15 s15849 :=
  checked [⟨s13606,f13606⟩,⟨s15777,f15777⟩,⟨s6612,f6612⟩,⟨s15804,f15804⟩,⟨s13501,f13501⟩,⟨s15810,f15810⟩,⟨s3994,f3994⟩,⟨s13195,f13195⟩,⟨s12470,f12470⟩,⟨s15811,f15811⟩,⟨s15838,f15838⟩,⟨s12993,f12993⟩,⟨s15846,f15846⟩,⟨s10477,f10477⟩,⟨s6725,f6725⟩,⟨s14807,f14807⟩,⟨s8403,f8403⟩,⟨s15848,f15848⟩] seg15849 valid15849

theorem f15850 : RowForcing.Closed 15 s15850 :=
  checked [⟨s10285,f10285⟩,⟨s15406,f15406⟩,⟨s15412,f15412⟩,⟨s15616,f15616⟩,⟨s15621,f15621⟩,⟨s15714,f15714⟩,⟨s12787,f12787⟩,⟨s15735,f15735⟩,⟨s15849,f15849⟩] seg15850 valid15850

theorem f15851 : RowForcing.Closed 15 s15851 :=
  checked [] seg15851 valid15851

theorem f15852 : RowForcing.Closed 15 s15852 :=
  checked [] seg15852 valid15852

theorem f15853 : RowForcing.Closed 15 s15853 :=
  checked [⟨s8353,f8353⟩,⟨s15852,f15852⟩] seg15853 valid15853

theorem f15854 : RowForcing.Closed 15 s15854 :=
  checked [⟨s15853,f15853⟩] seg15854 valid15854

theorem f15855 : RowForcing.Closed 15 s15855 :=
  checked [⟨s15854,f15854⟩] seg15855 valid15855

theorem f15856 : RowForcing.Closed 15 s15856 :=
  checked [⟨s13195,f13195⟩] seg15856 valid15856

theorem f15857 : RowForcing.Closed 15 s15857 :=
  checked [⟨s12842,f12842⟩,⟨s5776,f5776⟩,⟨s12993,f12993⟩,⟨s13165,f13165⟩,⟨s15856,f15856⟩] seg15857 valid15857

theorem f15858 : RowForcing.Closed 15 s15858 :=
  checked [⟨s12993,f12993⟩,⟨s15855,f15855⟩,⟨s15856,f15856⟩,⟨s15857,f15857⟩] seg15858 valid15858

theorem f15859 : RowForcing.Closed 15 s15859 :=
  checked [⟨s12993,f12993⟩,⟨s15855,f15855⟩,⟨s15858,f15858⟩] seg15859 valid15859

theorem f15860 : RowForcing.Closed 15 s15860 :=
  checked [⟨s13606,f13606⟩,⟨s12943,f12943⟩,⟨s10477,f10477⟩,⟨s15859,f15859⟩] seg15860 valid15860

theorem f15861 : RowForcing.Closed 15 s15861 :=
  checked [⟨s15860,f15860⟩] seg15861 valid15861

theorem f15862 : RowForcing.Closed 15 s15862 :=
  checked [⟨s14649,f14649⟩] seg15862 valid15862

theorem f15863 : RowForcing.Closed 15 s15863 :=
  checked [] seg15863 valid15863

theorem f15864 : RowForcing.Closed 15 s15864 :=
  checked [⟨s15863,f15863⟩] seg15864 valid15864

theorem f15865 : RowForcing.Closed 15 s15865 :=
  checked [⟨s10392,f10392⟩,⟨s15864,f15864⟩] seg15865 valid15865

theorem f15866 : RowForcing.Closed 15 s15866 :=
  checked [⟨s12442,f12442⟩] seg15866 valid15866

theorem f15867 : RowForcing.Closed 15 s15867 :=
  checked [⟨s4843,f4843⟩,⟨s12442,f12442⟩,⟨s15866,f15866⟩] seg15867 valid15867

theorem f15868 : RowForcing.Closed 15 s15868 :=
  checked [⟨s13165,f13165⟩,⟨s15865,f15865⟩,⟨s15867,f15867⟩] seg15868 valid15868

theorem f15869 : RowForcing.Closed 15 s15869 :=
  checked [⟨s15865,f15865⟩,⟨s13606,f13606⟩,⟨s12943,f12943⟩,⟨s15862,f15862⟩,⟨s15868,f15868⟩] seg15869 valid15869

theorem f15870 : RowForcing.Closed 15 s15870 :=
  checked [⟨s15861,f15861⟩,⟨s15862,f15862⟩,⟨s15869,f15869⟩] seg15870 valid15870

theorem f15871 : RowForcing.Closed 15 s15871 :=
  checked [⟨s15861,f15861⟩,⟨s15870,f15870⟩] seg15871 valid15871

theorem f15872 : RowForcing.Closed 15 s15872 :=
  checked [] seg15872 valid15872

theorem f15873 : RowForcing.Closed 15 s15873 :=
  checked [⟨s15872,f15872⟩] seg15873 valid15873

theorem f15874 : RowForcing.Closed 15 s15874 :=
  checked [⟨s15873,f15873⟩] seg15874 valid15874

theorem f15875 : RowForcing.Closed 15 s15875 :=
  checked [] seg15875 valid15875

theorem f15876 : RowForcing.Closed 15 s15876 :=
  checked [⟨s15875,f15875⟩] seg15876 valid15876

theorem f15877 : RowForcing.Closed 15 s15877 :=
  checked [⟨s15874,f15874⟩,⟨s15876,f15876⟩] seg15877 valid15877

theorem f15878 : RowForcing.Closed 15 s15878 :=
  checked [⟨s15877,f15877⟩] seg15878 valid15878

theorem f15879 : RowForcing.Closed 15 s15879 :=
  checked [⟨s15878,f15878⟩] seg15879 valid15879

theorem f15880 : RowForcing.Closed 15 s15880 :=
  checked [⟨s15879,f15879⟩] seg15880 valid15880

theorem f15881 : RowForcing.Closed 15 s15881 :=
  checked [] seg15881 valid15881

theorem f15882 : RowForcing.Closed 15 s15882 :=
  checked [⟨s15881,f15881⟩] seg15882 valid15882

theorem f15883 : RowForcing.Closed 15 s15883 :=
  checked [⟨s15882,f15882⟩] seg15883 valid15883

theorem f15884 : RowForcing.Closed 15 s15884 :=
  checked [] seg15884 valid15884

theorem f15885 : RowForcing.Closed 15 s15885 :=
  checked [⟨s15884,f15884⟩] seg15885 valid15885

theorem f15886 : RowForcing.Closed 15 s15886 :=
  checked [⟨s15883,f15883⟩,⟨s15885,f15885⟩] seg15886 valid15886

theorem f15887 : RowForcing.Closed 15 s15887 :=
  checked [⟨s15880,f15880⟩,⟨s15886,f15886⟩] seg15887 valid15887

theorem f15888 : RowForcing.Closed 15 s15888 :=
  checked [⟨s15880,f15880⟩,⟨s15887,f15887⟩] seg15888 valid15888

theorem f15889 : RowForcing.Closed 15 s15889 :=
  checked [⟨s15880,f15880⟩,⟨s15888,f15888⟩] seg15889 valid15889

theorem f15890 : RowForcing.Closed 15 s15890 :=
  checked [⟨s15889,f15889⟩] seg15890 valid15890

theorem f15891 : RowForcing.Closed 15 s15891 :=
  checked [⟨s15890,f15890⟩] seg15891 valid15891

theorem f15892 : RowForcing.Closed 15 s15892 :=
  checked [⟨s15891,f15891⟩] seg15892 valid15892

theorem f15893 : RowForcing.Closed 15 s15893 :=
  checked [⟨s15891,f15891⟩,⟨s15892,f15892⟩] seg15893 valid15893

theorem f15894 : RowForcing.Closed 15 s15894 :=
  checked [⟨s15893,f15893⟩] seg15894 valid15894

theorem f15895 : RowForcing.Closed 15 s15895 :=
  checked [⟨s15894,f15894⟩] seg15895 valid15895

theorem f15896 : RowForcing.Closed 15 s15896 :=
  checked [] seg15896 valid15896

theorem f15897 : RowForcing.Closed 15 s15897 :=
  checked [⟨s15896,f15896⟩] seg15897 valid15897

theorem f15898 : RowForcing.Closed 15 s15898 :=
  checked [⟨s15897,f15897⟩] seg15898 valid15898

theorem f15899 : RowForcing.Closed 15 s15899 :=
  checked [] seg15899 valid15899

theorem f15900 : RowForcing.Closed 15 s15900 :=
  checked [⟨s15899,f15899⟩] seg15900 valid15900

theorem f15901 : RowForcing.Closed 15 s15901 :=
  checked [] seg15901 valid15901

theorem f15902 : RowForcing.Closed 15 s15902 :=
  checked [⟨s15901,f15901⟩] seg15902 valid15902

theorem f15903 : RowForcing.Closed 15 s15903 :=
  checked [⟨s15902,f15902⟩] seg15903 valid15903

theorem f15904 : RowForcing.Closed 15 s15904 :=
  checked [] seg15904 valid15904

theorem f15905 : RowForcing.Closed 15 s15905 :=
  checked [⟨s15904,f15904⟩] seg15905 valid15905

theorem f15906 : RowForcing.Closed 15 s15906 :=
  checked [⟨s15905,f15905⟩] seg15906 valid15906

theorem f15907 : RowForcing.Closed 15 s15907 :=
  checked [] seg15907 valid15907

theorem f15908 : RowForcing.Closed 15 s15908 :=
  checked [⟨s14356,f14356⟩,⟨s8403,f8403⟩,⟨s15907,f15907⟩] seg15908 valid15908

theorem f15909 : RowForcing.Closed 15 s15909 :=
  checked [⟨s15906,f15906⟩,⟨s14356,f14356⟩,⟨s15908,f15908⟩] seg15909 valid15909

theorem f15910 : RowForcing.Closed 15 s15910 :=
  checked [⟨s13714,f13714⟩,⟨s15903,f15903⟩,⟨s15909,f15909⟩] seg15910 valid15910

theorem f15911 : RowForcing.Closed 15 s15911 :=
  checked [⟨s15910,f15910⟩] seg15911 valid15911

theorem f15912 : RowForcing.Closed 15 s15912 :=
  checked [⟨s15911,f15911⟩] seg15912 valid15912

theorem f15913 : RowForcing.Closed 15 s15913 :=
  checked [] seg15913 valid15913

theorem f15914 : RowForcing.Closed 15 s15914 :=
  checked [⟨s15913,f15913⟩] seg15914 valid15914

theorem f15915 : RowForcing.Closed 15 s15915 :=
  checked [⟨s15914,f15914⟩] seg15915 valid15915

theorem f15916 : RowForcing.Closed 15 s15916 :=
  checked [] seg15916 valid15916

theorem f15917 : RowForcing.Closed 15 s15917 :=
  checked [⟨s15916,f15916⟩] seg15917 valid15917

theorem f15918 : RowForcing.Closed 15 s15918 :=
  checked [⟨s15917,f15917⟩] seg15918 valid15918

theorem f15919 : RowForcing.Closed 15 s15919 :=
  checked [] seg15919 valid15919

theorem f15920 : RowForcing.Closed 15 s15920 :=
  checked [⟨s14356,f14356⟩,⟨s8403,f8403⟩,⟨s15919,f15919⟩] seg15920 valid15920

theorem f15921 : RowForcing.Closed 15 s15921 :=
  checked [⟨s15918,f15918⟩,⟨s14356,f14356⟩,⟨s15920,f15920⟩] seg15921 valid15921

theorem f15922 : RowForcing.Closed 15 s15922 :=
  checked [⟨s15915,f15915⟩,⟨s15921,f15921⟩] seg15922 valid15922

theorem f15923 : RowForcing.Closed 15 s15923 :=
  checked [⟨s15922,f15922⟩] seg15923 valid15923

theorem f15924 : RowForcing.Closed 15 s15924 :=
  checked [⟨s15923,f15923⟩] seg15924 valid15924

theorem f15925 : RowForcing.Closed 15 s15925 :=
  checked [⟨s13165,f13165⟩,⟨s15924,f15924⟩] seg15925 valid15925

theorem f15926 : RowForcing.Closed 15 s15926 :=
  checked [⟨s15925,f15925⟩] seg15926 valid15926

theorem f15927 : RowForcing.Closed 15 s15927 :=
  checked [⟨s13165,f13165⟩,⟨s15926,f15926⟩] seg15927 valid15927

theorem f15928 : RowForcing.Closed 15 s15928 :=
  checked [] seg15928 valid15928

theorem f15929 : RowForcing.Closed 15 s15929 :=
  checked [⟨s15928,f15928⟩] seg15929 valid15929

theorem f15930 : RowForcing.Closed 15 s15930 :=
  checked [⟨s15929,f15929⟩] seg15930 valid15930

theorem f15931 : RowForcing.Closed 15 s15931 :=
  checked [] seg15931 valid15931

theorem f15932 : RowForcing.Closed 15 s15932 :=
  checked [⟨s15931,f15931⟩] seg15932 valid15932

theorem f15933 : RowForcing.Closed 15 s15933 :=
  checked [⟨s15932,f15932⟩] seg15933 valid15933

theorem f15934 : RowForcing.Closed 15 s15934 :=
  checked [] seg15934 valid15934

theorem f15935 : RowForcing.Closed 15 s15935 :=
  checked [⟨s14356,f14356⟩,⟨s8403,f8403⟩,⟨s15934,f15934⟩] seg15935 valid15935

theorem f15936 : RowForcing.Closed 15 s15936 :=
  checked [⟨s15933,f15933⟩,⟨s14356,f14356⟩,⟨s15935,f15935⟩] seg15936 valid15936

theorem f15937 : RowForcing.Closed 15 s15937 :=
  checked [⟨s15924,f15924⟩,⟨s15936,f15936⟩] seg15937 valid15937

theorem f15938 : RowForcing.Closed 15 s15938 :=
  checked [] seg15938 valid15938

theorem f15939 : RowForcing.Closed 15 s15939 :=
  checked [⟨s15938,f15938⟩] seg15939 valid15939

theorem f15940 : RowForcing.Closed 15 s15940 :=
  checked [⟨s15939,f15939⟩] seg15940 valid15940

theorem f15941 : RowForcing.Closed 15 s15941 :=
  checked [] seg15941 valid15941

theorem f15942 : RowForcing.Closed 15 s15942 :=
  checked [⟨s14356,f14356⟩,⟨s8403,f8403⟩,⟨s15941,f15941⟩] seg15942 valid15942

theorem f15943 : RowForcing.Closed 15 s15943 :=
  checked [⟨s15940,f15940⟩,⟨s14356,f14356⟩,⟨s15942,f15942⟩] seg15943 valid15943

theorem f15944 : RowForcing.Closed 15 s15944 :=
  checked [⟨s15927,f15927⟩,⟨s15924,f15924⟩,⟨s15937,f15937⟩,⟨s15943,f15943⟩] seg15944 valid15944

theorem f15945 : RowForcing.Closed 15 s15945 :=
  checked [⟨s15930,f15930⟩,⟨s15944,f15944⟩] seg15945 valid15945

theorem f15946 : RowForcing.Closed 15 s15946 :=
  checked [⟨s15927,f15927⟩,⟨s15924,f15924⟩,⟨s15945,f15945⟩] seg15946 valid15946

theorem f15947 : RowForcing.Closed 15 s15947 :=
  checked [⟨s14649,f14649⟩,⟨s15912,f15912⟩,⟨s13165,f13165⟩,⟨s15924,f15924⟩,⟨s15946,f15946⟩] seg15947 valid15947

theorem f15948 : RowForcing.Closed 15 s15948 :=
  checked [⟨s14649,f14649⟩,⟨s15912,f15912⟩,⟨s13165,f13165⟩,⟨s15947,f15947⟩] seg15948 valid15948

theorem f15949 : RowForcing.Closed 15 s15949 :=
  checked [⟨s15900,f15900⟩,⟨s14709,f14709⟩,⟨s15948,f15948⟩] seg15949 valid15949

theorem f15950 : RowForcing.Closed 15 s15950 :=
  checked [⟨s15898,f15898⟩,⟨s15949,f15949⟩] seg15950 valid15950

theorem f15951 : RowForcing.Closed 15 s15951 :=
  checked [⟨s14356,f14356⟩] seg15951 valid15951

theorem f15952 : RowForcing.Closed 15 s15952 :=
  checked [⟨s15951,f15951⟩,⟨s14356,f14356⟩] seg15952 valid15952

theorem f15953 : RowForcing.Closed 15 s15953 :=
  checked [⟨s15952,f15952⟩] seg15953 valid15953

theorem f15954 : RowForcing.Closed 15 s15954 :=
  checked [⟨s14356,f14356⟩] seg15954 valid15954

theorem f15955 : RowForcing.Closed 15 s15955 :=
  checked [⟨s15954,f15954⟩,⟨s14356,f14356⟩] seg15955 valid15955

theorem f15956 : RowForcing.Closed 15 s15956 :=
  checked [⟨s15953,f15953⟩,⟨s15955,f15955⟩] seg15956 valid15956

theorem f15957 : RowForcing.Closed 15 s15957 :=
  checked [⟨s15956,f15956⟩] seg15957 valid15957

theorem f15958 : RowForcing.Closed 15 s15958 :=
  checked [⟨s15957,f15957⟩] seg15958 valid15958

theorem f15959 : RowForcing.Closed 15 s15959 :=
  checked [] seg15959 valid15959

theorem f15960 : RowForcing.Closed 15 s15960 :=
  checked [⟨s15959,f15959⟩] seg15960 valid15960

theorem f15961 : RowForcing.Closed 15 s15961 :=
  checked [⟨s15960,f15960⟩] seg15961 valid15961

theorem f15962 : RowForcing.Closed 15 s15962 :=
  checked [⟨s15961,f15961⟩] seg15962 valid15962

theorem f15963 : RowForcing.Closed 15 s15963 :=
  checked [] seg15963 valid15963

theorem f15964 : RowForcing.Closed 15 s15964 :=
  checked [⟨s10176,f10176⟩,⟨s15963,f15963⟩] seg15964 valid15964

theorem f15965 : RowForcing.Closed 15 s15965 :=
  checked [⟨s15962,f15962⟩,⟨s15964,f15964⟩] seg15965 valid15965

theorem f15966 : RowForcing.Closed 15 s15966 :=
  checked [⟨s15962,f15962⟩,⟨s15965,f15965⟩] seg15966 valid15966

theorem f15967 : RowForcing.Closed 15 s15967 :=
  checked [⟨s15962,f15962⟩,⟨s15966,f15966⟩] seg15967 valid15967

theorem f15968 : RowForcing.Closed 15 s15968 :=
  checked [⟨s15962,f15962⟩,⟨s15967,f15967⟩] seg15968 valid15968

theorem f15969 : RowForcing.Closed 15 s15969 :=
  checked [⟨s15968,f15968⟩] seg15969 valid15969

theorem f15970 : RowForcing.Closed 15 s15970 :=
  checked [⟨s15969,f15969⟩] seg15970 valid15970

theorem f15971 : RowForcing.Closed 15 s15971 :=
  checked [] seg15971 valid15971

theorem f15972 : RowForcing.Closed 15 s15972 :=
  checked [⟨s15971,f15971⟩] seg15972 valid15972

theorem f15973 : RowForcing.Closed 15 s15973 :=
  checked [⟨s15972,f15972⟩] seg15973 valid15973

theorem f15974 : RowForcing.Closed 15 s15974 :=
  checked [⟨s15973,f15973⟩] seg15974 valid15974

theorem f15975 : RowForcing.Closed 15 s15975 :=
  checked [] seg15975 valid15975

theorem f15976 : RowForcing.Closed 15 s15976 :=
  checked [⟨s10176,f10176⟩,⟨s15975,f15975⟩] seg15976 valid15976

theorem f15977 : RowForcing.Closed 15 s15977 :=
  checked [⟨s15974,f15974⟩,⟨s15976,f15976⟩] seg15977 valid15977

theorem f15978 : RowForcing.Closed 15 s15978 :=
  checked [⟨s15970,f15970⟩,⟨s15974,f15974⟩,⟨s15977,f15977⟩] seg15978 valid15978

theorem f15979 : RowForcing.Closed 15 s15979 :=
  checked [⟨s15974,f15974⟩,⟨s15978,f15978⟩] seg15979 valid15979

theorem f15980 : RowForcing.Closed 15 s15980 :=
  checked [⟨s15970,f15970⟩,⟨s15979,f15979⟩] seg15980 valid15980

theorem f15981 : RowForcing.Closed 15 s15981 :=
  checked [⟨s15980,f15980⟩] seg15981 valid15981

theorem f15982 : RowForcing.Closed 15 s15982 :=
  checked [⟨s15981,f15981⟩] seg15982 valid15982

theorem f15983 : RowForcing.Closed 15 s15983 :=
  checked [] seg15983 valid15983

theorem f15984 : RowForcing.Closed 15 s15984 :=
  checked [⟨s15983,f15983⟩] seg15984 valid15984

theorem f15985 : RowForcing.Closed 15 s15985 :=
  checked [⟨s15984,f15984⟩] seg15985 valid15985

theorem f15986 : RowForcing.Closed 15 s15986 :=
  checked [⟨s15985,f15985⟩] seg15986 valid15986

theorem f15987 : RowForcing.Closed 15 s15987 :=
  checked [] seg15987 valid15987

theorem f15988 : RowForcing.Closed 15 s15988 :=
  checked [⟨s10176,f10176⟩,⟨s15987,f15987⟩] seg15988 valid15988

theorem f15989 : RowForcing.Closed 15 s15989 :=
  checked [⟨s15986,f15986⟩,⟨s15988,f15988⟩] seg15989 valid15989

theorem f15990 : RowForcing.Closed 15 s15990 :=
  checked [⟨s15982,f15982⟩,⟨s15986,f15986⟩,⟨s15989,f15989⟩] seg15990 valid15990

theorem f15991 : RowForcing.Closed 15 s15991 :=
  checked [⟨s15986,f15986⟩,⟨s15990,f15990⟩] seg15991 valid15991

theorem f15992 : RowForcing.Closed 15 s15992 :=
  checked [⟨s15982,f15982⟩,⟨s15986,f15986⟩,⟨s15991,f15991⟩] seg15992 valid15992

theorem f15993 : RowForcing.Closed 15 s15993 :=
  checked [⟨s15986,f15986⟩,⟨s15992,f15992⟩] seg15993 valid15993

theorem f15994 : RowForcing.Closed 15 s15994 :=
  checked [⟨s15986,f15986⟩,⟨s15993,f15993⟩] seg15994 valid15994

theorem f15995 : RowForcing.Closed 15 s15995 :=
  checked [⟨s15982,f15982⟩,⟨s15994,f15994⟩] seg15995 valid15995

theorem f15996 : RowForcing.Closed 15 s15996 :=
  checked [⟨s15982,f15982⟩,⟨s15995,f15995⟩] seg15996 valid15996

theorem f15997 : RowForcing.Closed 15 s15997 :=
  checked [⟨s15950,f15950⟩,⟨s15958,f15958⟩,⟨s15996,f15996⟩] seg15997 valid15997

theorem f15998 : RowForcing.Closed 15 s15998 :=
  checked [⟨s15871,f15871⟩,⟨s15997,f15997⟩] seg15998 valid15998

theorem f15999 : RowForcing.Closed 15 s15999 :=
  checked [] seg15999 valid15999

theorem f16000 : RowForcing.Closed 15 s16000 :=
  checked [⟨s15998,f15998⟩,⟨s14356,f14356⟩,⟨s15999,f15999⟩] seg16000 valid16000

theorem f16001 : RowForcing.Closed 15 s16001 :=
  checked [⟨s14356,f14356⟩,⟨s16000,f16000⟩] seg16001 valid16001

theorem f16002 : RowForcing.Closed 15 s16002 :=
  checked [⟨s15998,f15998⟩,⟨s16001,f16001⟩] seg16002 valid16002

theorem f16003 : RowForcing.Closed 15 s16003 :=
  checked [] seg16003 valid16003

theorem f16004 : RowForcing.Closed 15 s16004 :=
  checked [⟨s16003,f16003⟩] seg16004 valid16004

theorem f16005 : RowForcing.Closed 15 s16005 :=
  checked [] seg16005 valid16005

theorem f16006 : RowForcing.Closed 15 s16006 :=
  checked [⟨s16005,f16005⟩,⟨s14356,f14356⟩] seg16006 valid16006

theorem f16007 : RowForcing.Closed 15 s16007 :=
  checked [] seg16007 valid16007

theorem f16008 : RowForcing.Closed 15 s16008 :=
  checked [⟨s16007,f16007⟩,⟨s14356,f14356⟩] seg16008 valid16008

theorem f16009 : RowForcing.Closed 15 s16009 :=
  checked [] seg16009 valid16009

theorem f16010 : RowForcing.Closed 15 s16010 :=
  checked [⟨s16009,f16009⟩] seg16010 valid16010

theorem f16011 : RowForcing.Closed 15 s16011 :=
  checked [] seg16011 valid16011

theorem f16012 : RowForcing.Closed 15 s16012 :=
  checked [⟨s16010,f16010⟩,⟨s14356,f14356⟩,⟨s13165,f13165⟩,⟨s16011,f16011⟩] seg16012 valid16012

theorem f16013 : RowForcing.Closed 15 s16013 :=
  checked [⟨s13165,f13165⟩,⟨s16012,f16012⟩] seg16013 valid16013

theorem f16014 : RowForcing.Closed 15 s16014 :=
  checked [⟨s13165,f13165⟩,⟨s16013,f16013⟩] seg16014 valid16014

theorem f16015 : RowForcing.Closed 15 s16015 :=
  checked [] seg16015 valid16015

theorem f16016 : RowForcing.Closed 15 s16016 :=
  checked [⟨s16015,f16015⟩] seg16016 valid16016

theorem f16017 : RowForcing.Closed 15 s16017 :=
  checked [] seg16017 valid16017

theorem f16018 : RowForcing.Closed 15 s16018 :=
  checked [⟨s16016,f16016⟩,⟨s14356,f14356⟩,⟨s13165,f13165⟩,⟨s12993,f12993⟩,⟨s16017,f16017⟩] seg16018 valid16018

theorem f16019 : RowForcing.Closed 15 s16019 :=
  checked [⟨s14649,f14649⟩,⟨s6690,f6690⟩,⟨s16014,f16014⟩,⟨s13165,f13165⟩,⟨s13281,f13281⟩,⟨s16018,f16018⟩] seg16019 valid16019

theorem f16020 : RowForcing.Closed 15 s16020 :=
  checked [⟨s16006,f16006⟩,⟨s10776,f10776⟩,⟨s16008,f16008⟩,⟨s13281,f13281⟩,⟨s16019,f16019⟩] seg16020 valid16020

theorem f16021 : RowForcing.Closed 15 s16021 :=
  checked [⟨s15958,f15958⟩,⟨s16002,f16002⟩,⟨s16004,f16004⟩,⟨s16020,f16020⟩] seg16021 valid16021

theorem f16022 : RowForcing.Closed 15 s16022 :=
  checked [⟨s13714,f13714⟩,⟨s15950,f15950⟩,⟨s15958,f15958⟩,⟨s16021,f16021⟩] seg16022 valid16022

theorem f16023 : RowForcing.Closed 15 s16023 :=
  checked [⟨s15895,f15895⟩,⟨s16022,f16022⟩] seg16023 valid16023

theorem f16024 : RowForcing.Closed 15 s16024 :=
  checked [⟨s16023,f16023⟩] seg16024 valid16024

theorem f16025 : RowForcing.Closed 15 s16025 :=
  checked [⟨s16024,f16024⟩] seg16025 valid16025

theorem f16026 : RowForcing.Closed 15 s16026 :=
  checked [⟨s13606,f13606⟩] seg16026 valid16026

theorem f16027 : RowForcing.Closed 15 s16027 :=
  checked [⟨s16026,f16026⟩,⟨s13606,f13606⟩] seg16027 valid16027

theorem f16028 : RowForcing.Closed 15 s16028 :=
  checked [⟨s15871,f15871⟩,⟨s12993,f12993⟩,⟨s16027,f16027⟩] seg16028 valid16028

theorem f16029 : RowForcing.Closed 15 s16029 :=
  checked [⟨s16028,f16028⟩] seg16029 valid16029

theorem f16030 : RowForcing.Closed 15 s16030 :=
  checked [⟨s13501,f13501⟩,⟨s16029,f16029⟩] seg16030 valid16030

theorem f16031 : RowForcing.Closed 15 s16031 :=
  checked [⟨s13195,f13195⟩,⟨s12993,f12993⟩,⟨s13606,f13606⟩,⟨s12943,f12943⟩,⟨s16030,f16030⟩,⟨s10392,f10392⟩,⟨s16025,f16025⟩] seg16031 valid16031

theorem f16032 : RowForcing.Closed 15 s16032 :=
  checked [⟨s16025,f16025⟩,⟨s16031,f16031⟩] seg16032 valid16032

theorem f16033 : RowForcing.Closed 15 s16033 :=
  checked [⟨s13764,f13764⟩] seg16033 valid16033

theorem f16034 : RowForcing.Closed 15 s16034 :=
  checked [⟨s6201,f6201⟩,⟨s16033,f16033⟩,⟨s13764,f13764⟩] seg16034 valid16034

theorem f16035 : RowForcing.Closed 15 s16035 :=
  checked [⟨s16034,f16034⟩] seg16035 valid16035

theorem f16036 : RowForcing.Closed 15 s16036 :=
  checked [⟨s16035,f16035⟩] seg16036 valid16036

theorem f16037 : RowForcing.Closed 15 s16037 :=
  checked [⟨s13764,f13764⟩] seg16037 valid16037

end ErdosGyarfas.Rows.K15
