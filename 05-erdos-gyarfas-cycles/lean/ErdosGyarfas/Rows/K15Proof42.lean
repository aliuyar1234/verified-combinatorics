import ErdosGyarfas.Rows.K15Data42
import ErdosGyarfas.Rows.K15Proof41

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f8884 : RowForcing.Closed 15 s8884 :=
  checked [⟨s8883,f8883⟩] seg8884 valid8884

theorem f8885 : RowForcing.Closed 15 s8885 :=
  checked [] seg8885 valid8885

theorem f8886 : RowForcing.Closed 15 s8886 :=
  checked [] seg8886 valid8886

theorem f8887 : RowForcing.Closed 15 s8887 :=
  checked [⟨s8886,f8886⟩] seg8887 valid8887

theorem f8888 : RowForcing.Closed 15 s8888 :=
  checked [⟨s8884,f8884⟩,⟨s8887,f8887⟩] seg8888 valid8888

theorem f8889 : RowForcing.Closed 15 s8889 :=
  checked [⟨s8884,f8884⟩,⟨s8888,f8888⟩] seg8889 valid8889

theorem f8890 : RowForcing.Closed 15 s8890 :=
  checked [⟨s8879,f8879⟩,⟨s8889,f8889⟩] seg8890 valid8890

theorem f8891 : RowForcing.Closed 15 s8891 :=
  checked [⟨s8890,f8890⟩] seg8891 valid8891

theorem f8892 : RowForcing.Closed 15 s8892 :=
  checked [⟨s8879,f8879⟩,⟨s8891,f8891⟩] seg8892 valid8892

theorem f8893 : RowForcing.Closed 15 s8893 :=
  checked [⟨s8885,f8885⟩,⟨s8892,f8892⟩] seg8893 valid8893

theorem f8894 : RowForcing.Closed 15 s8894 :=
  checked [⟨s8893,f8893⟩] seg8894 valid8894

theorem f8895 : RowForcing.Closed 15 s8895 :=
  checked [⟨s8884,f8884⟩,⟨s8893,f8893⟩,⟨s8894,f8894⟩] seg8895 valid8895

theorem f8896 : RowForcing.Closed 15 s8896 :=
  checked [⟨s8884,f8884⟩,⟨s8895,f8895⟩] seg8896 valid8896

theorem f8897 : RowForcing.Closed 15 s8897 :=
  checked [⟨s8884,f8884⟩,⟨s8896,f8896⟩] seg8897 valid8897

theorem f8898 : RowForcing.Closed 15 s8898 :=
  checked [⟨s8879,f8879⟩,⟨s8884,f8884⟩,⟨s8897,f8897⟩] seg8898 valid8898

theorem f8899 : RowForcing.Closed 15 s8899 :=
  checked [⟨s8898,f8898⟩] seg8899 valid8899

theorem f8900 : RowForcing.Closed 15 s8900 :=
  checked [⟨s8899,f8899⟩] seg8900 valid8900

theorem f8901 : RowForcing.Closed 15 s8901 :=
  checked [] seg8901 valid8901

theorem f8902 : RowForcing.Closed 15 s8902 :=
  checked [⟨s8901,f8901⟩] seg8902 valid8902

theorem f8903 : RowForcing.Closed 15 s8903 :=
  checked [⟨s8902,f8902⟩] seg8903 valid8903

theorem f8904 : RowForcing.Closed 15 s8904 :=
  checked [⟨s8900,f8900⟩,⟨s8902,f8902⟩,⟨s8903,f8903⟩] seg8904 valid8904

theorem f8905 : RowForcing.Closed 15 s8905 :=
  checked [⟨s8904,f8904⟩] seg8905 valid8905

theorem f8906 : RowForcing.Closed 15 s8906 :=
  checked [⟨s8900,f8900⟩,⟨s8904,f8904⟩,⟨s8905,f8905⟩] seg8906 valid8906

theorem f8907 : RowForcing.Closed 15 s8907 :=
  checked [⟨s8906,f8906⟩] seg8907 valid8907

theorem f8908 : RowForcing.Closed 15 s8908 :=
  checked [⟨s8900,f8900⟩,⟨s8906,f8906⟩,⟨s8907,f8907⟩] seg8908 valid8908

theorem f8909 : RowForcing.Closed 15 s8909 :=
  checked [⟨s8900,f8900⟩,⟨s8908,f8908⟩] seg8909 valid8909

theorem f8910 : RowForcing.Closed 15 s8910 :=
  checked [⟨s8879,f8879⟩,⟨s8900,f8900⟩,⟨s8909,f8909⟩] seg8910 valid8910

theorem f8911 : RowForcing.Closed 15 s8911 :=
  checked [⟨s8900,f8900⟩,⟨s8910,f8910⟩] seg8911 valid8911

theorem f8912 : RowForcing.Closed 15 s8912 :=
  checked [⟨s8879,f8879⟩,⟨s8900,f8900⟩,⟨s8911,f8911⟩] seg8912 valid8912

theorem f8913 : RowForcing.Closed 15 s8913 :=
  checked [⟨s8900,f8900⟩,⟨s8912,f8912⟩] seg8913 valid8913

theorem f8914 : RowForcing.Closed 15 s8914 :=
  checked [⟨s8900,f8900⟩,⟨s8913,f8913⟩] seg8914 valid8914

theorem f8915 : RowForcing.Closed 15 s8915 :=
  checked [⟨s8879,f8879⟩,⟨s8914,f8914⟩] seg8915 valid8915

theorem f8916 : RowForcing.Closed 15 s8916 :=
  checked [⟨s8879,f8879⟩,⟨s8915,f8915⟩] seg8916 valid8916

theorem f8917 : RowForcing.Closed 15 s8917 :=
  checked [⟨s8916,f8916⟩] seg8917 valid8917

theorem f8918 : RowForcing.Closed 15 s8918 :=
  checked [] seg8918 valid8918

theorem f8919 : RowForcing.Closed 15 s8919 :=
  checked [⟨s8918,f8918⟩] seg8919 valid8919

theorem f8920 : RowForcing.Closed 15 s8920 :=
  checked [⟨s8917,f8917⟩,⟨s8919,f8919⟩] seg8920 valid8920

theorem f8921 : RowForcing.Closed 15 s8921 :=
  checked [⟨s8920,f8920⟩] seg8921 valid8921

theorem f8922 : RowForcing.Closed 15 s8922 :=
  checked [] seg8922 valid8922

theorem f8923 : RowForcing.Closed 15 s8923 :=
  checked [] seg8923 valid8923

theorem f8924 : RowForcing.Closed 15 s8924 :=
  checked [⟨s8923,f8923⟩] seg8924 valid8924

theorem f8925 : RowForcing.Closed 15 s8925 :=
  checked [⟨s8921,f8921⟩,⟨s8924,f8924⟩] seg8925 valid8925

theorem f8926 : RowForcing.Closed 15 s8926 :=
  checked [⟨s8921,f8921⟩,⟨s8922,f8922⟩,⟨s8925,f8925⟩] seg8926 valid8926

theorem f8927 : RowForcing.Closed 15 s8927 :=
  checked [⟨s8824,f8824⟩,⟨s8825,f8825⟩,⟨s8926,f8926⟩] seg8927 valid8927

theorem f8928 : RowForcing.Closed 15 s8928 :=
  checked [] seg8928 valid8928

theorem f8929 : RowForcing.Closed 15 s8929 :=
  checked [] seg8929 valid8929

theorem f8930 : RowForcing.Closed 15 s8930 :=
  checked [] seg8930 valid8930

theorem f8931 : RowForcing.Closed 15 s8931 :=
  checked [] seg8931 valid8931

theorem f8932 : RowForcing.Closed 15 s8932 :=
  checked [⟨s8931,f8931⟩] seg8932 valid8932

theorem f8933 : RowForcing.Closed 15 s8933 :=
  checked [⟨s8932,f8932⟩] seg8933 valid8933

theorem f8934 : RowForcing.Closed 15 s8934 :=
  checked [] seg8934 valid8934

theorem f8935 : RowForcing.Closed 15 s8935 :=
  checked [⟨s8934,f8934⟩] seg8935 valid8935

theorem f8936 : RowForcing.Closed 15 s8936 :=
  checked [⟨s8933,f8933⟩,⟨s8935,f8935⟩] seg8936 valid8936

theorem f8937 : RowForcing.Closed 15 s8937 :=
  checked [⟨s8933,f8933⟩,⟨s8930,f8930⟩,⟨s8936,f8936⟩] seg8937 valid8937

theorem f8938 : RowForcing.Closed 15 s8938 :=
  checked [⟨s8930,f8930⟩,⟨s8937,f8937⟩] seg8938 valid8938

theorem f8939 : RowForcing.Closed 15 s8939 :=
  checked [⟨s8938,f8938⟩] seg8939 valid8939

theorem f8940 : RowForcing.Closed 15 s8940 :=
  checked [⟨s8939,f8939⟩] seg8940 valid8940

theorem f8941 : RowForcing.Closed 15 s8941 :=
  checked [] seg8941 valid8941

theorem f8942 : RowForcing.Closed 15 s8942 :=
  checked [⟨s8941,f8941⟩] seg8942 valid8942

theorem f8943 : RowForcing.Closed 15 s8943 :=
  checked [⟨s8942,f8942⟩] seg8943 valid8943

theorem f8944 : RowForcing.Closed 15 s8944 :=
  checked [⟨s8943,f8943⟩] seg8944 valid8944

theorem f8945 : RowForcing.Closed 15 s8945 :=
  checked [⟨s8939,f8939⟩,⟨s8940,f8940⟩,⟨s8944,f8944⟩] seg8945 valid8945

theorem f8946 : RowForcing.Closed 15 s8946 :=
  checked [⟨s8928,f8928⟩,⟨s8929,f8929⟩,⟨s8945,f8945⟩] seg8946 valid8946

theorem f8947 : RowForcing.Closed 15 s8947 :=
  checked [⟨s8823,f8823⟩,⟨s8927,f8927⟩,⟨s8946,f8946⟩] seg8947 valid8947

theorem f8948 : RowForcing.Closed 15 s8948 :=
  checked [⟨s8823,f8823⟩,⟨s8947,f8947⟩] seg8948 valid8948

theorem f8949 : RowForcing.Closed 15 s8949 :=
  checked [⟨s8948,f8948⟩] seg8949 valid8949

theorem f8950 : RowForcing.Closed 15 s8950 :=
  checked [⟨s8949,f8949⟩] seg8950 valid8950

theorem f8951 : RowForcing.Closed 15 s8951 :=
  checked [] seg8951 valid8951

theorem f8952 : RowForcing.Closed 15 s8952 :=
  checked [⟨s8950,f8950⟩,⟨s8951,f8951⟩] seg8952 valid8952

theorem f8953 : RowForcing.Closed 15 s8953 :=
  checked [] seg8953 valid8953

theorem f8954 : RowForcing.Closed 15 s8954 :=
  checked [⟨s8953,f8953⟩] seg8954 valid8954

theorem f8955 : RowForcing.Closed 15 s8955 :=
  checked [⟨s8954,f8954⟩] seg8955 valid8955

theorem f8956 : RowForcing.Closed 15 s8956 :=
  checked [⟨s8955,f8955⟩] seg8956 valid8956

theorem f8957 : RowForcing.Closed 15 s8957 :=
  checked [] seg8957 valid8957

theorem f8958 : RowForcing.Closed 15 s8958 :=
  checked [⟨s8957,f8957⟩] seg8958 valid8958

theorem f8959 : RowForcing.Closed 15 s8959 :=
  checked [⟨s8958,f8958⟩] seg8959 valid8959

theorem f8960 : RowForcing.Closed 15 s8960 :=
  checked [] seg8960 valid8960

theorem f8961 : RowForcing.Closed 15 s8961 :=
  checked [⟨s8960,f8960⟩] seg8961 valid8961

theorem f8962 : RowForcing.Closed 15 s8962 :=
  checked [⟨s8959,f8959⟩,⟨s8961,f8961⟩] seg8962 valid8962

theorem f8963 : RowForcing.Closed 15 s8963 :=
  checked [⟨s8962,f8962⟩] seg8963 valid8963

theorem f8964 : RowForcing.Closed 15 s8964 :=
  checked [⟨s8963,f8963⟩] seg8964 valid8964

theorem f8965 : RowForcing.Closed 15 s8965 :=
  checked [⟨s8964,f8964⟩] seg8965 valid8965

theorem f8966 : RowForcing.Closed 15 s8966 :=
  checked [⟨s8965,f8965⟩] seg8966 valid8966

theorem f8967 : RowForcing.Closed 15 s8967 :=
  checked [⟨s8966,f8966⟩] seg8967 valid8967

theorem f8968 : RowForcing.Closed 15 s8968 :=
  checked [⟨s8956,f8956⟩,⟨s8966,f8966⟩,⟨s8967,f8967⟩] seg8968 valid8968

theorem f8969 : RowForcing.Closed 15 s8969 :=
  checked [⟨s8956,f8956⟩,⟨s8968,f8968⟩] seg8969 valid8969

theorem f8970 : RowForcing.Closed 15 s8970 :=
  checked [⟨s8956,f8956⟩,⟨s8969,f8969⟩] seg8970 valid8970

theorem f8971 : RowForcing.Closed 15 s8971 :=
  checked [⟨s8956,f8956⟩,⟨s8970,f8970⟩] seg8971 valid8971

theorem f8972 : RowForcing.Closed 15 s8972 :=
  checked [⟨s8956,f8956⟩,⟨s8971,f8971⟩] seg8972 valid8972

theorem f8973 : RowForcing.Closed 15 s8973 :=
  checked [⟨s8972,f8972⟩] seg8973 valid8973

theorem f8974 : RowForcing.Closed 15 s8974 :=
  checked [⟨s8973,f8973⟩] seg8974 valid8974

theorem f8975 : RowForcing.Closed 15 s8975 :=
  checked [] seg8975 valid8975

theorem f8976 : RowForcing.Closed 15 s8976 :=
  checked [⟨s8975,f8975⟩] seg8976 valid8976

theorem f8977 : RowForcing.Closed 15 s8977 :=
  checked [⟨s8976,f8976⟩] seg8977 valid8977

theorem f8978 : RowForcing.Closed 15 s8978 :=
  checked [⟨s8977,f8977⟩] seg8978 valid8978

theorem f8979 : RowForcing.Closed 15 s8979 :=
  checked [] seg8979 valid8979

theorem f8980 : RowForcing.Closed 15 s8980 :=
  checked [⟨s8979,f8979⟩] seg8980 valid8980

theorem f8981 : RowForcing.Closed 15 s8981 :=
  checked [⟨s8980,f8980⟩] seg8981 valid8981

theorem f8982 : RowForcing.Closed 15 s8982 :=
  checked [⟨s8981,f8981⟩] seg8982 valid8982

theorem f8983 : RowForcing.Closed 15 s8983 :=
  checked [] seg8983 valid8983

theorem f8984 : RowForcing.Closed 15 s8984 :=
  checked [⟨s8983,f8983⟩] seg8984 valid8984

theorem f8985 : RowForcing.Closed 15 s8985 :=
  checked [⟨s8984,f8984⟩] seg8985 valid8985

theorem f8986 : RowForcing.Closed 15 s8986 :=
  checked [] seg8986 valid8986

theorem f8987 : RowForcing.Closed 15 s8987 :=
  checked [⟨s8986,f8986⟩] seg8987 valid8987

theorem f8988 : RowForcing.Closed 15 s8988 :=
  checked [⟨s8985,f8985⟩,⟨s8987,f8987⟩] seg8988 valid8988

theorem f8989 : RowForcing.Closed 15 s8989 :=
  checked [⟨s8988,f8988⟩] seg8989 valid8989

theorem f8990 : RowForcing.Closed 15 s8990 :=
  checked [⟨s8989,f8989⟩] seg8990 valid8990

theorem f8991 : RowForcing.Closed 15 s8991 :=
  checked [⟨s8990,f8990⟩] seg8991 valid8991

theorem f8992 : RowForcing.Closed 15 s8992 :=
  checked [⟨s8991,f8991⟩] seg8992 valid8992

theorem f8993 : RowForcing.Closed 15 s8993 :=
  checked [⟨s8992,f8992⟩] seg8993 valid8993

theorem f8994 : RowForcing.Closed 15 s8994 :=
  checked [⟨s8982,f8982⟩,⟨s8992,f8992⟩,⟨s8993,f8993⟩] seg8994 valid8994

theorem f8995 : RowForcing.Closed 15 s8995 :=
  checked [⟨s8982,f8982⟩,⟨s8994,f8994⟩] seg8995 valid8995

theorem f8996 : RowForcing.Closed 15 s8996 :=
  checked [⟨s8982,f8982⟩,⟨s8995,f8995⟩] seg8996 valid8996

theorem f8997 : RowForcing.Closed 15 s8997 :=
  checked [⟨s8978,f8978⟩,⟨s8996,f8996⟩] seg8997 valid8997

theorem f8998 : RowForcing.Closed 15 s8998 :=
  checked [⟨s8978,f8978⟩,⟨s8997,f8997⟩] seg8998 valid8998

theorem f8999 : RowForcing.Closed 15 s8999 :=
  checked [⟨s8974,f8974⟩,⟨s8978,f8978⟩,⟨s8998,f8998⟩] seg8999 valid8999

theorem f9000 : RowForcing.Closed 15 s9000 :=
  checked [⟨s8974,f8974⟩,⟨s8999,f8999⟩] seg9000 valid9000

theorem f9001 : RowForcing.Closed 15 s9001 :=
  checked [⟨s9000,f9000⟩] seg9001 valid9001

theorem f9002 : RowForcing.Closed 15 s9002 :=
  checked [⟨s9001,f9001⟩] seg9002 valid9002

theorem f9003 : RowForcing.Closed 15 s9003 :=
  checked [] seg9003 valid9003

theorem f9004 : RowForcing.Closed 15 s9004 :=
  checked [⟨s9003,f9003⟩] seg9004 valid9004

theorem f9005 : RowForcing.Closed 15 s9005 :=
  checked [⟨s9004,f9004⟩] seg9005 valid9005

theorem f9006 : RowForcing.Closed 15 s9006 :=
  checked [⟨s9005,f9005⟩] seg9006 valid9006

theorem f9007 : RowForcing.Closed 15 s9007 :=
  checked [] seg9007 valid9007

theorem f9008 : RowForcing.Closed 15 s9008 :=
  checked [⟨s9007,f9007⟩] seg9008 valid9008

theorem f9009 : RowForcing.Closed 15 s9009 :=
  checked [⟨s9008,f9008⟩] seg9009 valid9009

theorem f9010 : RowForcing.Closed 15 s9010 :=
  checked [] seg9010 valid9010

theorem f9011 : RowForcing.Closed 15 s9011 :=
  checked [⟨s9010,f9010⟩] seg9011 valid9011

theorem f9012 : RowForcing.Closed 15 s9012 :=
  checked [⟨s9009,f9009⟩,⟨s9011,f9011⟩] seg9012 valid9012

theorem f9013 : RowForcing.Closed 15 s9013 :=
  checked [⟨s9012,f9012⟩] seg9013 valid9013

theorem f9014 : RowForcing.Closed 15 s9014 :=
  checked [⟨s9013,f9013⟩] seg9014 valid9014

theorem f9015 : RowForcing.Closed 15 s9015 :=
  checked [⟨s9014,f9014⟩] seg9015 valid9015

theorem f9016 : RowForcing.Closed 15 s9016 :=
  checked [⟨s9015,f9015⟩] seg9016 valid9016

theorem f9017 : RowForcing.Closed 15 s9017 :=
  checked [⟨s9016,f9016⟩] seg9017 valid9017

theorem f9018 : RowForcing.Closed 15 s9018 :=
  checked [⟨s8956,f8956⟩,⟨s9016,f9016⟩,⟨s9017,f9017⟩] seg9018 valid9018

theorem f9019 : RowForcing.Closed 15 s9019 :=
  checked [⟨s9006,f9006⟩,⟨s9018,f9018⟩] seg9019 valid9019

theorem f9020 : RowForcing.Closed 15 s9020 :=
  checked [⟨s9006,f9006⟩,⟨s9019,f9019⟩] seg9020 valid9020

theorem f9021 : RowForcing.Closed 15 s9021 :=
  checked [⟨s9006,f9006⟩,⟨s9020,f9020⟩] seg9021 valid9021

theorem f9022 : RowForcing.Closed 15 s9022 :=
  checked [⟨s9006,f9006⟩,⟨s9021,f9021⟩] seg9022 valid9022

theorem f9023 : RowForcing.Closed 15 s9023 :=
  checked [⟨s9002,f9002⟩,⟨s9006,f9006⟩,⟨s9022,f9022⟩] seg9023 valid9023

theorem f9024 : RowForcing.Closed 15 s9024 :=
  checked [⟨s9002,f9002⟩,⟨s9006,f9006⟩,⟨s9023,f9023⟩] seg9024 valid9024

theorem f9025 : RowForcing.Closed 15 s9025 :=
  checked [⟨s9002,f9002⟩,⟨s9024,f9024⟩] seg9025 valid9025

theorem f9026 : RowForcing.Closed 15 s9026 :=
  checked [⟨s9002,f9002⟩,⟨s9025,f9025⟩] seg9026 valid9026

end ErdosGyarfas.Rows.K15
