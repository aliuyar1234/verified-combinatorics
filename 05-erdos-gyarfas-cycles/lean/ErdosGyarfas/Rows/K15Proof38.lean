import ErdosGyarfas.Rows.K15Data38
import ErdosGyarfas.Rows.K15Proof37

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f7972 : RowForcing.Closed 15 s7972 :=
  checked [⟨s7971,f7971⟩] seg7972 valid7972

theorem f7973 : RowForcing.Closed 15 s7973 :=
  checked [⟨s7971,f7971⟩,⟨s7972,f7972⟩] seg7973 valid7973

theorem f7974 : RowForcing.Closed 15 s7974 :=
  checked [⟨s7962,f7962⟩,⟨s7969,f7969⟩,⟨s7973,f7973⟩] seg7974 valid7974

theorem f7975 : RowForcing.Closed 15 s7975 :=
  checked [⟨s7962,f7962⟩,⟨s7969,f7969⟩,⟨s7974,f7974⟩] seg7975 valid7975

theorem f7976 : RowForcing.Closed 15 s7976 :=
  checked [] seg7976 valid7976

theorem f7977 : RowForcing.Closed 15 s7977 :=
  checked [⟨s7976,f7976⟩] seg7977 valid7977

theorem f7978 : RowForcing.Closed 15 s7978 :=
  checked [⟨s7962,f7962⟩,⟨s7977,f7977⟩] seg7978 valid7978

theorem f7979 : RowForcing.Closed 15 s7979 :=
  checked [⟨s7978,f7978⟩] seg7979 valid7979

theorem f7980 : RowForcing.Closed 15 s7980 :=
  checked [] seg7980 valid7980

theorem f7981 : RowForcing.Closed 15 s7981 :=
  checked [⟨s7980,f7980⟩] seg7981 valid7981

theorem f7982 : RowForcing.Closed 15 s7982 :=
  checked [⟨s7979,f7979⟩,⟨s7981,f7981⟩] seg7982 valid7982

theorem f7983 : RowForcing.Closed 15 s7983 :=
  checked [] seg7983 valid7983

theorem f7984 : RowForcing.Closed 15 s7984 :=
  checked [⟨s7983,f7983⟩] seg7984 valid7984

theorem f7985 : RowForcing.Closed 15 s7985 :=
  checked [⟨s7984,f7984⟩] seg7985 valid7985

theorem f7986 : RowForcing.Closed 15 s7986 :=
  checked [⟨s7359,f7359⟩,⟨s7962,f7962⟩,⟨s7985,f7985⟩] seg7986 valid7986

theorem f7987 : RowForcing.Closed 15 s7987 :=
  checked [⟨s7986,f7986⟩] seg7987 valid7987

theorem f7988 : RowForcing.Closed 15 s7988 :=
  checked [] seg7988 valid7988

theorem f7989 : RowForcing.Closed 15 s7989 :=
  checked [⟨s7988,f7988⟩] seg7989 valid7989

theorem f7990 : RowForcing.Closed 15 s7990 :=
  checked [⟨s7987,f7987⟩,⟨s7989,f7989⟩] seg7990 valid7990

theorem f7991 : RowForcing.Closed 15 s7991 :=
  checked [⟨s7987,f7987⟩,⟨s7990,f7990⟩] seg7991 valid7991

theorem f7992 : RowForcing.Closed 15 s7992 :=
  checked [⟨s7987,f7987⟩,⟨s7991,f7991⟩] seg7992 valid7992

theorem f7993 : RowForcing.Closed 15 s7993 :=
  checked [⟨s7987,f7987⟩,⟨s7992,f7992⟩] seg7993 valid7993

theorem f7994 : RowForcing.Closed 15 s7994 :=
  checked [⟨s7365,f7365⟩,⟨s7993,f7993⟩] seg7994 valid7994

theorem f7995 : RowForcing.Closed 15 s7995 :=
  checked [⟨s7994,f7994⟩] seg7995 valid7995

theorem f7996 : RowForcing.Closed 15 s7996 :=
  checked [⟨s7994,f7994⟩,⟨s7995,f7995⟩] seg7996 valid7996

theorem f7997 : RowForcing.Closed 15 s7997 :=
  checked [⟨s7975,f7975⟩,⟨s7962,f7962⟩,⟨s7993,f7993⟩,⟨s7996,f7996⟩] seg7997 valid7997

theorem f7998 : RowForcing.Closed 15 s7998 :=
  checked [⟨s7365,f7365⟩,⟨s7962,f7962⟩,⟨s7982,f7982⟩,⟨s7997,f7997⟩] seg7998 valid7998

theorem f7999 : RowForcing.Closed 15 s7999 :=
  checked [⟨s7975,f7975⟩,⟨s7962,f7962⟩,⟨s7998,f7998⟩] seg7999 valid7999

theorem f8000 : RowForcing.Closed 15 s8000 :=
  checked [] seg8000 valid8000

theorem f8001 : RowForcing.Closed 15 s8001 :=
  checked [⟨s8000,f8000⟩] seg8001 valid8001

theorem f8002 : RowForcing.Closed 15 s8002 :=
  checked [⟨s7962,f7962⟩,⟨s8001,f8001⟩] seg8002 valid8002

theorem f8003 : RowForcing.Closed 15 s8003 :=
  checked [⟨s8002,f8002⟩] seg8003 valid8003

theorem f8004 : RowForcing.Closed 15 s8004 :=
  checked [] seg8004 valid8004

theorem f8005 : RowForcing.Closed 15 s8005 :=
  checked [⟨s8004,f8004⟩] seg8005 valid8005

theorem f8006 : RowForcing.Closed 15 s8006 :=
  checked [⟨s8003,f8003⟩,⟨s8005,f8005⟩] seg8006 valid8006

theorem f8007 : RowForcing.Closed 15 s8007 :=
  checked [⟨s7975,f7975⟩,⟨s7999,f7999⟩] seg8007 valid8007

theorem f8008 : RowForcing.Closed 15 s8008 :=
  checked [⟨s8007,f8007⟩] seg8008 valid8008

theorem f8009 : RowForcing.Closed 15 s8009 :=
  checked [⟨s8007,f8007⟩,⟨s8008,f8008⟩] seg8009 valid8009

theorem f8010 : RowForcing.Closed 15 s8010 :=
  checked [⟨s7365,f7365⟩,⟨s7962,f7962⟩,⟨s8006,f8006⟩,⟨s8009,f8009⟩] seg8010 valid8010

theorem f8011 : RowForcing.Closed 15 s8011 :=
  checked [⟨s7975,f7975⟩,⟨s7365,f7365⟩,⟨s7962,f7962⟩,⟨s7999,f7999⟩,⟨s8010,f8010⟩] seg8011 valid8011

theorem f8012 : RowForcing.Closed 15 s8012 :=
  checked [⟨s7975,f7975⟩,⟨s7365,f7365⟩,⟨s7962,f7962⟩,⟨s8011,f8011⟩] seg8012 valid8012

theorem f8013 : RowForcing.Closed 15 s8013 :=
  checked [] seg8013 valid8013

theorem f8014 : RowForcing.Closed 15 s8014 :=
  checked [] seg8014 valid8014

theorem f8015 : RowForcing.Closed 15 s8015 :=
  checked [⟨s8014,f8014⟩] seg8015 valid8015

theorem f8016 : RowForcing.Closed 15 s8016 :=
  checked [⟨s7359,f7359⟩,⟨s8015,f8015⟩] seg8016 valid8016

theorem f8017 : RowForcing.Closed 15 s8017 :=
  checked [⟨s8016,f8016⟩] seg8017 valid8017

theorem f8018 : RowForcing.Closed 15 s8018 :=
  checked [⟨s7359,f7359⟩,⟨s8017,f8017⟩] seg8018 valid8018

theorem f8019 : RowForcing.Closed 15 s8019 :=
  checked [⟨s8013,f8013⟩,⟨s8018,f8018⟩] seg8019 valid8019

theorem f8020 : RowForcing.Closed 15 s8020 :=
  checked [⟨s7962,f7962⟩,⟨s8019,f8019⟩] seg8020 valid8020

theorem f8021 : RowForcing.Closed 15 s8021 :=
  checked [⟨s7962,f7962⟩,⟨s8020,f8020⟩] seg8021 valid8021

theorem f8022 : RowForcing.Closed 15 s8022 :=
  checked [⟨s7359,f7359⟩,⟨s8021,f8021⟩] seg8022 valid8022

theorem f8023 : RowForcing.Closed 15 s8023 :=
  checked [⟨s8022,f8022⟩] seg8023 valid8023

theorem f8024 : RowForcing.Closed 15 s8024 :=
  checked [⟨s7359,f7359⟩,⟨s8023,f8023⟩] seg8024 valid8024

theorem f8025 : RowForcing.Closed 15 s8025 :=
  checked [⟨s8013,f8013⟩,⟨s8024,f8024⟩] seg8025 valid8025

theorem f8026 : RowForcing.Closed 15 s8026 :=
  checked [⟨s8025,f8025⟩] seg8026 valid8026

theorem f8027 : RowForcing.Closed 15 s8027 :=
  checked [⟨s8025,f8025⟩,⟨s8026,f8026⟩] seg8027 valid8027

theorem f8028 : RowForcing.Closed 15 s8028 :=
  checked [⟨s8012,f8012⟩,⟨s7962,f7962⟩,⟨s8027,f8027⟩] seg8028 valid8028

theorem f8029 : RowForcing.Closed 15 s8029 :=
  checked [⟨s8012,f8012⟩,⟨s8028,f8028⟩] seg8029 valid8029

theorem f8030 : RowForcing.Closed 15 s8030 :=
  checked [⟨s8029,f8029⟩] seg8030 valid8030

theorem f8031 : RowForcing.Closed 15 s8031 :=
  checked [⟨s8029,f8029⟩,⟨s8030,f8030⟩] seg8031 valid8031

theorem f8032 : RowForcing.Closed 15 s8032 :=
  checked [⟨s8012,f8012⟩,⟨s7365,f7365⟩,⟨s7962,f7962⟩,⟨s8028,f8028⟩,⟨s8031,f8031⟩] seg8032 valid8032

theorem f8033 : RowForcing.Closed 15 s8033 :=
  checked [⟨s8012,f8012⟩,⟨s7962,f7962⟩,⟨s8032,f8032⟩] seg8033 valid8033

theorem f8034 : RowForcing.Closed 15 s8034 :=
  checked [⟨s7338,f7338⟩,⟨s8012,f8012⟩,⟨s8033,f8033⟩] seg8034 valid8034

theorem f8035 : RowForcing.Closed 15 s8035 :=
  checked [⟨s8034,f8034⟩] seg8035 valid8035

theorem f8036 : RowForcing.Closed 15 s8036 :=
  checked [⟨s8034,f8034⟩,⟨s8035,f8035⟩] seg8036 valid8036

theorem f8037 : RowForcing.Closed 15 s8037 :=
  checked [⟨s8012,f8012⟩,⟨s7365,f7365⟩,⟨s7962,f7962⟩,⟨s8033,f8033⟩,⟨s8036,f8036⟩] seg8037 valid8037

theorem f8038 : RowForcing.Closed 15 s8038 :=
  checked [⟨s8012,f8012⟩,⟨s7365,f7365⟩,⟨s7962,f7962⟩,⟨s8033,f8033⟩,⟨s8037,f8037⟩] seg8038 valid8038

theorem f8039 : RowForcing.Closed 15 s8039 :=
  checked [⟨s8012,f8012⟩,⟨s7365,f7365⟩,⟨s7962,f7962⟩,⟨s8038,f8038⟩] seg8039 valid8039

theorem f8040 : RowForcing.Closed 15 s8040 :=
  checked [⟨s8012,f8012⟩,⟨s7365,f7365⟩,⟨s7962,f7962⟩,⟨s8039,f8039⟩] seg8040 valid8040

theorem f8041 : RowForcing.Closed 15 s8041 :=
  checked [⟨s6201,f6201⟩,⟨s7359,f7359⟩,⟨s7365,f7365⟩,⟨s7962,f7962⟩,⟨s8040,f8040⟩] seg8041 valid8041

theorem f8042 : RowForcing.Closed 15 s8042 :=
  checked [⟨s7359,f7359⟩,⟨s7365,f7365⟩,⟨s7366,f7366⟩,⟨s7962,f7962⟩,⟨s8041,f8041⟩] seg8042 valid8042

theorem f8043 : RowForcing.Closed 15 s8043 :=
  checked [⟨s7359,f7359⟩,⟨s7365,f7365⟩,⟨s7366,f7366⟩,⟨s8042,f8042⟩] seg8043 valid8043

theorem f8044 : RowForcing.Closed 15 s8044 :=
  checked [⟨s6201,f6201⟩,⟨s7359,f7359⟩,⟨s7365,f7365⟩,⟨s8043,f8043⟩] seg8044 valid8044

theorem f8045 : RowForcing.Closed 15 s8045 :=
  checked [⟨s8044,f8044⟩] seg8045 valid8045

theorem f8046 : RowForcing.Closed 15 s8046 :=
  checked [⟨s8045,f8045⟩] seg8046 valid8046

theorem f8047 : RowForcing.Closed 15 s8047 :=
  checked [] seg8047 valid8047

theorem f8048 : RowForcing.Closed 15 s8048 :=
  checked [⟨s8047,f8047⟩] seg8048 valid8048

theorem f8049 : RowForcing.Closed 15 s8049 :=
  checked [⟨s8048,f8048⟩] seg8049 valid8049

theorem f8050 : RowForcing.Closed 15 s8050 :=
  checked [] seg8050 valid8050

theorem f8051 : RowForcing.Closed 15 s8051 :=
  checked [⟨s8049,f8049⟩,⟨s8050,f8050⟩] seg8051 valid8051

theorem f8052 : RowForcing.Closed 15 s8052 :=
  checked [⟨s8051,f8051⟩] seg8052 valid8052

theorem f8053 : RowForcing.Closed 15 s8053 :=
  checked [⟨s8051,f8051⟩,⟨s8052,f8052⟩] seg8053 valid8053

theorem f8054 : RowForcing.Closed 15 s8054 :=
  checked [⟨s8053,f8053⟩] seg8054 valid8054

theorem f8055 : RowForcing.Closed 15 s8055 :=
  checked [⟨s8054,f8054⟩] seg8055 valid8055

theorem f8056 : RowForcing.Closed 15 s8056 :=
  checked [] seg8056 valid8056

theorem f8057 : RowForcing.Closed 15 s8057 :=
  checked [⟨s8056,f8056⟩] seg8057 valid8057

theorem f8058 : RowForcing.Closed 15 s8058 :=
  checked [⟨s8057,f8057⟩] seg8058 valid8058

theorem f8059 : RowForcing.Closed 15 s8059 :=
  checked [⟨s8058,f8058⟩] seg8059 valid8059

theorem f8060 : RowForcing.Closed 15 s8060 :=
  checked [] seg8060 valid8060

theorem f8061 : RowForcing.Closed 15 s8061 :=
  checked [] seg8061 valid8061

theorem f8062 : RowForcing.Closed 15 s8062 :=
  checked [⟨s8061,f8061⟩] seg8062 valid8062

theorem f8063 : RowForcing.Closed 15 s8063 :=
  checked [⟨s8055,f8055⟩,⟨s8062,f8062⟩] seg8063 valid8063

theorem f8064 : RowForcing.Closed 15 s8064 :=
  checked [⟨s8046,f8046⟩,⟨s8063,f8063⟩] seg8064 valid8064

theorem f8065 : RowForcing.Closed 15 s8065 :=
  checked [⟨s8064,f8064⟩] seg8065 valid8065

theorem f8066 : RowForcing.Closed 15 s8066 :=
  checked [⟨s8046,f8046⟩,⟨s8065,f8065⟩] seg8066 valid8066

theorem f8067 : RowForcing.Closed 15 s8067 :=
  checked [⟨s8060,f8060⟩,⟨s8066,f8066⟩] seg8067 valid8067

theorem f8068 : RowForcing.Closed 15 s8068 :=
  checked [⟨s8067,f8067⟩] seg8068 valid8068

theorem f8069 : RowForcing.Closed 15 s8069 :=
  checked [⟨s8055,f8055⟩,⟨s8067,f8067⟩,⟨s8068,f8068⟩] seg8069 valid8069

theorem f8070 : RowForcing.Closed 15 s8070 :=
  checked [⟨s8055,f8055⟩,⟨s8069,f8069⟩] seg8070 valid8070

theorem f8071 : RowForcing.Closed 15 s8071 :=
  checked [⟨s8070,f8070⟩] seg8071 valid8071

theorem f8072 : RowForcing.Closed 15 s8072 :=
  checked [] seg8072 valid8072

theorem f8073 : RowForcing.Closed 15 s8073 :=
  checked [⟨s8071,f8071⟩,⟨s8072,f8072⟩] seg8073 valid8073

theorem f8074 : RowForcing.Closed 15 s8074 :=
  checked [⟨s8073,f8073⟩] seg8074 valid8074

theorem f8075 : RowForcing.Closed 15 s8075 :=
  checked [⟨s8073,f8073⟩,⟨s8074,f8074⟩] seg8075 valid8075

theorem f8076 : RowForcing.Closed 15 s8076 :=
  checked [⟨s8059,f8059⟩,⟨s8055,f8055⟩,⟨s8075,f8075⟩] seg8076 valid8076

theorem f8077 : RowForcing.Closed 15 s8077 :=
  checked [⟨s7323,f7323⟩,⟨s7338,f7338⟩,⟨s8046,f8046⟩,⟨s8055,f8055⟩,⟨s8076,f8076⟩] seg8077 valid8077

theorem f8078 : RowForcing.Closed 15 s8078 :=
  checked [⟨s7323,f7323⟩,⟨s7338,f7338⟩,⟨s7320,f7320⟩,⟨s8046,f8046⟩,⟨s8077,f8077⟩] seg8078 valid8078

theorem f8079 : RowForcing.Closed 15 s8079 :=
  checked [⟨s7323,f7323⟩,⟨s7326,f7326⟩,⟨s7338,f7338⟩,⟨s8078,f8078⟩] seg8079 valid8079

theorem f8080 : RowForcing.Closed 15 s8080 :=
  checked [⟨s7320,f7320⟩,⟨s8079,f8079⟩] seg8080 valid8080

theorem f8081 : RowForcing.Closed 15 s8081 :=
  checked [] seg8081 valid8081

theorem f8082 : RowForcing.Closed 15 s8082 :=
  checked [] seg8082 valid8082

theorem f8083 : RowForcing.Closed 15 s8083 :=
  checked [⟨s8082,f8082⟩] seg8083 valid8083

theorem f8084 : RowForcing.Closed 15 s8084 :=
  checked [⟨s8083,f8083⟩] seg8084 valid8084

theorem f8085 : RowForcing.Closed 15 s8085 :=
  checked [] seg8085 valid8085

theorem f8086 : RowForcing.Closed 15 s8086 :=
  checked [⟨s8085,f8085⟩] seg8086 valid8086

theorem f8087 : RowForcing.Closed 15 s8087 :=
  checked [⟨s8084,f8084⟩,⟨s8086,f8086⟩] seg8087 valid8087

theorem f8088 : RowForcing.Closed 15 s8088 :=
  checked [⟨s8087,f8087⟩] seg8088 valid8088

theorem f8089 : RowForcing.Closed 15 s8089 :=
  checked [⟨s8088,f8088⟩] seg8089 valid8089

theorem f8090 : RowForcing.Closed 15 s8090 :=
  checked [⟨s8089,f8089⟩] seg8090 valid8090

theorem f8091 : RowForcing.Closed 15 s8091 :=
  checked [⟨s8090,f8090⟩] seg8091 valid8091

theorem f8092 : RowForcing.Closed 15 s8092 :=
  checked [⟨s8091,f8091⟩] seg8092 valid8092

theorem f8093 : RowForcing.Closed 15 s8093 :=
  checked [⟨s8080,f8080⟩,⟨s8092,f8092⟩] seg8093 valid8093

theorem f8094 : RowForcing.Closed 15 s8094 :=
  checked [] seg8094 valid8094

theorem f8095 : RowForcing.Closed 15 s8095 :=
  checked [] seg8095 valid8095

theorem f8096 : RowForcing.Closed 15 s8096 :=
  checked [⟨s8095,f8095⟩] seg8096 valid8096

theorem f8097 : RowForcing.Closed 15 s8097 :=
  checked [⟨s8096,f8096⟩] seg8097 valid8097

theorem f8098 : RowForcing.Closed 15 s8098 :=
  checked [] seg8098 valid8098

theorem f8099 : RowForcing.Closed 15 s8099 :=
  checked [⟨s8098,f8098⟩] seg8099 valid8099

theorem f8100 : RowForcing.Closed 15 s8100 :=
  checked [⟨s8097,f8097⟩,⟨s8094,f8094⟩,⟨s8099,f8099⟩] seg8100 valid8100

theorem f8101 : RowForcing.Closed 15 s8101 :=
  checked [⟨s8094,f8094⟩,⟨s8100,f8100⟩] seg8101 valid8101

theorem f8102 : RowForcing.Closed 15 s8102 :=
  checked [⟨s8101,f8101⟩] seg8102 valid8102

theorem f8103 : RowForcing.Closed 15 s8103 :=
  checked [⟨s8102,f8102⟩] seg8103 valid8103

theorem f8104 : RowForcing.Closed 15 s8104 :=
  checked [] seg8104 valid8104

theorem f8105 : RowForcing.Closed 15 s8105 :=
  checked [⟨s8104,f8104⟩] seg8105 valid8105

theorem f8106 : RowForcing.Closed 15 s8106 :=
  checked [⟨s3336,f3336⟩,⟨s8105,f8105⟩] seg8106 valid8106

theorem f8107 : RowForcing.Closed 15 s8107 :=
  checked [] seg8107 valid8107

theorem f8108 : RowForcing.Closed 15 s8108 :=
  checked [⟨s8107,f8107⟩] seg8108 valid8108

theorem f8109 : RowForcing.Closed 15 s8109 :=
  checked [⟨s3336,f3336⟩,⟨s8108,f8108⟩] seg8109 valid8109

theorem f8110 : RowForcing.Closed 15 s8110 :=
  checked [⟨s8106,f8106⟩,⟨s8109,f8109⟩] seg8110 valid8110

theorem f8111 : RowForcing.Closed 15 s8111 :=
  checked [⟨s8110,f8110⟩] seg8111 valid8111

theorem f8112 : RowForcing.Closed 15 s8112 :=
  checked [] seg8112 valid8112

theorem f8113 : RowForcing.Closed 15 s8113 :=
  checked [⟨s8112,f8112⟩] seg8113 valid8113

theorem f8114 : RowForcing.Closed 15 s8114 :=
  checked [] seg8114 valid8114

theorem f8115 : RowForcing.Closed 15 s8115 :=
  checked [⟨s8114,f8114⟩] seg8115 valid8115

theorem f8116 : RowForcing.Closed 15 s8116 :=
  checked [⟨s8103,f8103⟩,⟨s8113,f8113⟩,⟨s8115,f8115⟩] seg8116 valid8116

theorem f8117 : RowForcing.Closed 15 s8117 :=
  checked [⟨s8103,f8103⟩,⟨s8111,f8111⟩,⟨s8116,f8116⟩] seg8117 valid8117

theorem f8118 : RowForcing.Closed 15 s8118 :=
  checked [⟨s8117,f8117⟩] seg8118 valid8118

theorem f8119 : RowForcing.Closed 15 s8119 :=
  checked [⟨s8118,f8118⟩] seg8119 valid8119

theorem f8120 : RowForcing.Closed 15 s8120 :=
  checked [] seg8120 valid8120

theorem f8121 : RowForcing.Closed 15 s8121 :=
  checked [⟨s8120,f8120⟩] seg8121 valid8121

theorem f8122 : RowForcing.Closed 15 s8122 :=
  checked [⟨s8121,f8121⟩] seg8122 valid8122

theorem f8123 : RowForcing.Closed 15 s8123 :=
  checked [⟨s8122,f8122⟩] seg8123 valid8123

theorem f8124 : RowForcing.Closed 15 s8124 :=
  checked [⟨s8123,f8123⟩] seg8124 valid8124

theorem f8125 : RowForcing.Closed 15 s8125 :=
  checked [⟨s8124,f8124⟩] seg8125 valid8125

theorem f8126 : RowForcing.Closed 15 s8126 :=
  checked [⟨s8125,f8125⟩] seg8126 valid8126

theorem f8127 : RowForcing.Closed 15 s8127 :=
  checked [] seg8127 valid8127

theorem f8128 : RowForcing.Closed 15 s8128 :=
  checked [] seg8128 valid8128

theorem f8129 : RowForcing.Closed 15 s8129 :=
  checked [⟨s8128,f8128⟩] seg8129 valid8129

theorem f8130 : RowForcing.Closed 15 s8130 :=
  checked [⟨s8127,f8127⟩,⟨s8129,f8129⟩] seg8130 valid8130

theorem f8131 : RowForcing.Closed 15 s8131 :=
  checked [⟨s8126,f8126⟩,⟨s8130,f8130⟩] seg8131 valid8131

theorem f8132 : RowForcing.Closed 15 s8132 :=
  checked [⟨s8126,f8126⟩,⟨s8131,f8131⟩] seg8132 valid8132

theorem f8133 : RowForcing.Closed 15 s8133 :=
  checked [⟨s8132,f8132⟩] seg8133 valid8133

theorem f8134 : RowForcing.Closed 15 s8134 :=
  checked [⟨s8133,f8133⟩] seg8134 valid8134

theorem f8135 : RowForcing.Closed 15 s8135 :=
  checked [] seg8135 valid8135

theorem f8136 : RowForcing.Closed 15 s8136 :=
  checked [⟨s8126,f8126⟩,⟨s8135,f8135⟩] seg8136 valid8136

theorem f8137 : RowForcing.Closed 15 s8137 :=
  checked [⟨s8136,f8136⟩] seg8137 valid8137

theorem f8138 : RowForcing.Closed 15 s8138 :=
  checked [⟨s8126,f8126⟩] seg8138 valid8138

theorem f8139 : RowForcing.Closed 15 s8139 :=
  checked [⟨s8126,f8126⟩] seg8139 valid8139

theorem f8140 : RowForcing.Closed 15 s8140 :=
  checked [⟨s8134,f8134⟩,⟨s8138,f8138⟩,⟨s8139,f8139⟩] seg8140 valid8140

theorem f8141 : RowForcing.Closed 15 s8141 :=
  checked [⟨s8134,f8134⟩,⟨s8137,f8137⟩,⟨s8140,f8140⟩] seg8141 valid8141

theorem f8142 : RowForcing.Closed 15 s8142 :=
  checked [⟨s8119,f8119⟩,⟨s8126,f8126⟩,⟨s8141,f8141⟩] seg8142 valid8142

theorem f8143 : RowForcing.Closed 15 s8143 :=
  checked [⟨s8119,f8119⟩,⟨s8142,f8142⟩] seg8143 valid8143

theorem f8144 : RowForcing.Closed 15 s8144 :=
  checked [⟨s8080,f8080⟩,⟨s8093,f8093⟩,⟨s8143,f8143⟩] seg8144 valid8144

theorem f8145 : RowForcing.Closed 15 s8145 :=
  checked [⟨s8081,f8081⟩,⟨s8144,f8144⟩] seg8145 valid8145

theorem f8146 : RowForcing.Closed 15 s8146 :=
  checked [] seg8146 valid8146

theorem f8147 : RowForcing.Closed 15 s8147 :=
  checked [⟨s8146,f8146⟩] seg8147 valid8147

theorem f8148 : RowForcing.Closed 15 s8148 :=
  checked [⟨s8147,f8147⟩] seg8148 valid8148

theorem f8149 : RowForcing.Closed 15 s8149 :=
  checked [] seg8149 valid8149

theorem f8150 : RowForcing.Closed 15 s8150 :=
  checked [⟨s8149,f8149⟩] seg8150 valid8150

theorem f8151 : RowForcing.Closed 15 s8151 :=
  checked [⟨s8148,f8148⟩,⟨s8150,f8150⟩] seg8151 valid8151

theorem f8152 : RowForcing.Closed 15 s8152 :=
  checked [⟨s8151,f8151⟩] seg8152 valid8152

theorem f8153 : RowForcing.Closed 15 s8153 :=
  checked [⟨s8152,f8152⟩] seg8153 valid8153

theorem f8154 : RowForcing.Closed 15 s8154 :=
  checked [⟨s8153,f8153⟩] seg8154 valid8154

theorem f8155 : RowForcing.Closed 15 s8155 :=
  checked [⟨s8154,f8154⟩] seg8155 valid8155

theorem f8156 : RowForcing.Closed 15 s8156 :=
  checked [⟨s8155,f8155⟩] seg8156 valid8156

theorem f8157 : RowForcing.Closed 15 s8157 :=
  checked [⟨s4086,f4086⟩,⟨s8156,f8156⟩] seg8157 valid8157

theorem f8158 : RowForcing.Closed 15 s8158 :=
  checked [⟨s8157,f8157⟩,⟨s2821,f2821⟩] seg8158 valid8158

theorem f8159 : RowForcing.Closed 15 s8159 :=
  checked [⟨s4086,f4086⟩,⟨s8158,f8158⟩] seg8159 valid8159

theorem f8160 : RowForcing.Closed 15 s8160 :=
  checked [⟨s8159,f8159⟩] seg8160 valid8160

theorem f8161 : RowForcing.Closed 15 s8161 :=
  checked [] seg8161 valid8161

theorem f8162 : RowForcing.Closed 15 s8162 :=
  checked [⟨s8161,f8161⟩] seg8162 valid8162

theorem f8163 : RowForcing.Closed 15 s8163 :=
  checked [⟨s8162,f8162⟩] seg8163 valid8163

theorem f8164 : RowForcing.Closed 15 s8164 :=
  checked [⟨s8160,f8160⟩,⟨s8163,f8163⟩] seg8164 valid8164

theorem f8165 : RowForcing.Closed 15 s8165 :=
  checked [] seg8165 valid8165

theorem f8166 : RowForcing.Closed 15 s8166 :=
  checked [] seg8166 valid8166

theorem f8167 : RowForcing.Closed 15 s8167 :=
  checked [⟨s8166,f8166⟩] seg8167 valid8167

theorem f8168 : RowForcing.Closed 15 s8168 :=
  checked [⟨s3994,f3994⟩,⟨s8167,f8167⟩] seg8168 valid8168

theorem f8169 : RowForcing.Closed 15 s8169 :=
  checked [] seg8169 valid8169

theorem f8170 : RowForcing.Closed 15 s8170 :=
  checked [] seg8170 valid8170

theorem f8171 : RowForcing.Closed 15 s8171 :=
  checked [⟨s8168,f8168⟩,⟨s8169,f8169⟩,⟨s8170,f8170⟩] seg8171 valid8171

theorem f8172 : RowForcing.Closed 15 s8172 :=
  checked [⟨s8168,f8168⟩,⟨s8165,f8165⟩,⟨s8171,f8171⟩] seg8172 valid8172

theorem f8173 : RowForcing.Closed 15 s8173 :=
  checked [⟨s8165,f8165⟩,⟨s8172,f8172⟩] seg8173 valid8173

theorem f8174 : RowForcing.Closed 15 s8174 :=
  checked [] seg8174 valid8174

theorem f8175 : RowForcing.Closed 15 s8175 :=
  checked [] seg8175 valid8175

theorem f8176 : RowForcing.Closed 15 s8176 :=
  checked [⟨s8175,f8175⟩] seg8176 valid8176

theorem f8177 : RowForcing.Closed 15 s8177 :=
  checked [⟨s8176,f8176⟩] seg8177 valid8177

theorem f8178 : RowForcing.Closed 15 s8178 :=
  checked [⟨s8177,f8177⟩] seg8178 valid8178

theorem f8179 : RowForcing.Closed 15 s8179 :=
  checked [] seg8179 valid8179

theorem f8180 : RowForcing.Closed 15 s8180 :=
  checked [⟨s8179,f8179⟩] seg8180 valid8180

theorem f8181 : RowForcing.Closed 15 s8181 :=
  checked [⟨s8178,f8178⟩,⟨s8174,f8174⟩,⟨s8180,f8180⟩] seg8181 valid8181

theorem f8182 : RowForcing.Closed 15 s8182 :=
  checked [⟨s8174,f8174⟩,⟨s8181,f8181⟩] seg8182 valid8182

theorem f8183 : RowForcing.Closed 15 s8183 :=
  checked [⟨s8182,f8182⟩] seg8183 valid8183

theorem f8184 : RowForcing.Closed 15 s8184 :=
  checked [] seg8184 valid8184

theorem f8185 : RowForcing.Closed 15 s8185 :=
  checked [⟨s8183,f8183⟩,⟨s8184,f8184⟩] seg8185 valid8185

theorem f8186 : RowForcing.Closed 15 s8186 :=
  checked [] seg8186 valid8186

theorem f8187 : RowForcing.Closed 15 s8187 :=
  checked [⟨s8186,f8186⟩] seg8187 valid8187

theorem f8188 : RowForcing.Closed 15 s8188 :=
  checked [⟨s8187,f8187⟩] seg8188 valid8188

theorem f8189 : RowForcing.Closed 15 s8189 :=
  checked [⟨s8188,f8188⟩] seg8189 valid8189

theorem f8190 : RowForcing.Closed 15 s8190 :=
  checked [] seg8190 valid8190

theorem f8191 : RowForcing.Closed 15 s8191 :=
  checked [⟨s8190,f8190⟩] seg8191 valid8191

theorem f8192 : RowForcing.Closed 15 s8192 :=
  checked [⟨s8191,f8191⟩] seg8192 valid8192

end ErdosGyarfas.Rows.K15
