import ErdosGyarfas.Rows.K15Data28
import ErdosGyarfas.Rows.K15Proof27

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f6000 : RowForcing.Closed 15 s6000 :=
  checked [⟨s5999,f5999⟩] seg6000 valid6000

theorem f6001 : RowForcing.Closed 15 s6001 :=
  checked [⟨s6000,f6000⟩] seg6001 valid6001

theorem f6002 : RowForcing.Closed 15 s6002 :=
  checked [] seg6002 valid6002

theorem f6003 : RowForcing.Closed 15 s6003 :=
  checked [⟨s6002,f6002⟩] seg6003 valid6003

theorem f6004 : RowForcing.Closed 15 s6004 :=
  checked [⟨s6003,f6003⟩] seg6004 valid6004

theorem f6005 : RowForcing.Closed 15 s6005 :=
  checked [] seg6005 valid6005

theorem f6006 : RowForcing.Closed 15 s6006 :=
  checked [⟨s6005,f6005⟩] seg6006 valid6006

theorem f6007 : RowForcing.Closed 15 s6007 :=
  checked [⟨s6004,f6004⟩,⟨s6006,f6006⟩] seg6007 valid6007

theorem f6008 : RowForcing.Closed 15 s6008 :=
  checked [⟨s6007,f6007⟩] seg6008 valid6008

theorem f6009 : RowForcing.Closed 15 s6009 :=
  checked [⟨s6008,f6008⟩] seg6009 valid6009

theorem f6010 : RowForcing.Closed 15 s6010 :=
  checked [⟨s6009,f6009⟩] seg6010 valid6010

theorem f6011 : RowForcing.Closed 15 s6011 :=
  checked [⟨s6010,f6010⟩] seg6011 valid6011

theorem f6012 : RowForcing.Closed 15 s6012 :=
  checked [⟨s6001,f6001⟩,⟨s6011,f6011⟩] seg6012 valid6012

theorem f6013 : RowForcing.Closed 15 s6013 :=
  checked [] seg6013 valid6013

theorem f6014 : RowForcing.Closed 15 s6014 :=
  checked [⟨s6012,f6012⟩,⟨s5780,f5780⟩,⟨s6013,f6013⟩,⟨s5787,f5787⟩] seg6014 valid6014

theorem f6015 : RowForcing.Closed 15 s6015 :=
  checked [] seg6015 valid6015

theorem f6016 : RowForcing.Closed 15 s6016 :=
  checked [⟨s6012,f6012⟩,⟨s5780,f5780⟩,⟨s6015,f6015⟩,⟨s5787,f5787⟩] seg6016 valid6016

theorem f6017 : RowForcing.Closed 15 s6017 :=
  checked [] seg6017 valid6017

theorem f6018 : RowForcing.Closed 15 s6018 :=
  checked [⟨s6017,f6017⟩] seg6018 valid6018

theorem f6019 : RowForcing.Closed 15 s6019 :=
  checked [⟨s6018,f6018⟩] seg6019 valid6019

theorem f6020 : RowForcing.Closed 15 s6020 :=
  checked [⟨s6019,f6019⟩] seg6020 valid6020

theorem f6021 : RowForcing.Closed 15 s6021 :=
  checked [] seg6021 valid6021

theorem f6022 : RowForcing.Closed 15 s6022 :=
  checked [⟨s6021,f6021⟩] seg6022 valid6022

theorem f6023 : RowForcing.Closed 15 s6023 :=
  checked [⟨s6022,f6022⟩] seg6023 valid6023

theorem f6024 : RowForcing.Closed 15 s6024 :=
  checked [] seg6024 valid6024

theorem f6025 : RowForcing.Closed 15 s6025 :=
  checked [⟨s6024,f6024⟩] seg6025 valid6025

theorem f6026 : RowForcing.Closed 15 s6026 :=
  checked [⟨s6023,f6023⟩,⟨s6025,f6025⟩] seg6026 valid6026

theorem f6027 : RowForcing.Closed 15 s6027 :=
  checked [⟨s6026,f6026⟩] seg6027 valid6027

theorem f6028 : RowForcing.Closed 15 s6028 :=
  checked [⟨s6027,f6027⟩] seg6028 valid6028

theorem f6029 : RowForcing.Closed 15 s6029 :=
  checked [⟨s6028,f6028⟩] seg6029 valid6029

theorem f6030 : RowForcing.Closed 15 s6030 :=
  checked [⟨s6029,f6029⟩] seg6030 valid6030

theorem f6031 : RowForcing.Closed 15 s6031 :=
  checked [⟨s6030,f6030⟩] seg6031 valid6031

theorem f6032 : RowForcing.Closed 15 s6032 :=
  checked [⟨s6020,f6020⟩,⟨s6030,f6030⟩,⟨s6031,f6031⟩] seg6032 valid6032

theorem f6033 : RowForcing.Closed 15 s6033 :=
  checked [⟨s6020,f6020⟩,⟨s6032,f6032⟩] seg6033 valid6033

theorem f6034 : RowForcing.Closed 15 s6034 :=
  checked [⟨s6020,f6020⟩,⟨s6033,f6033⟩] seg6034 valid6034

theorem f6035 : RowForcing.Closed 15 s6035 :=
  checked [⟨s6034,f6034⟩] seg6035 valid6035

theorem f6036 : RowForcing.Closed 15 s6036 :=
  checked [⟨s6035,f6035⟩] seg6036 valid6036

theorem f6037 : RowForcing.Closed 15 s6037 :=
  checked [] seg6037 valid6037

theorem f6038 : RowForcing.Closed 15 s6038 :=
  checked [⟨s6037,f6037⟩] seg6038 valid6038

theorem f6039 : RowForcing.Closed 15 s6039 :=
  checked [⟨s6038,f6038⟩] seg6039 valid6039

theorem f6040 : RowForcing.Closed 15 s6040 :=
  checked [⟨s6039,f6039⟩] seg6040 valid6040

theorem f6041 : RowForcing.Closed 15 s6041 :=
  checked [] seg6041 valid6041

theorem f6042 : RowForcing.Closed 15 s6042 :=
  checked [] seg6042 valid6042

theorem f6043 : RowForcing.Closed 15 s6043 :=
  checked [⟨s6042,f6042⟩] seg6043 valid6043

theorem f6044 : RowForcing.Closed 15 s6044 :=
  checked [⟨s6040,f6040⟩,⟨s6043,f6043⟩] seg6044 valid6044

theorem f6045 : RowForcing.Closed 15 s6045 :=
  checked [⟨s6036,f6036⟩,⟨s6044,f6044⟩] seg6045 valid6045

theorem f6046 : RowForcing.Closed 15 s6046 :=
  checked [⟨s6045,f6045⟩] seg6046 valid6046

theorem f6047 : RowForcing.Closed 15 s6047 :=
  checked [⟨s6036,f6036⟩,⟨s6046,f6046⟩] seg6047 valid6047

theorem f6048 : RowForcing.Closed 15 s6048 :=
  checked [⟨s6041,f6041⟩,⟨s6047,f6047⟩] seg6048 valid6048

theorem f6049 : RowForcing.Closed 15 s6049 :=
  checked [⟨s4209,f4209⟩,⟨s6048,f6048⟩] seg6049 valid6049

theorem f6050 : RowForcing.Closed 15 s6050 :=
  checked [⟨s6040,f6040⟩,⟨s6048,f6048⟩,⟨s6049,f6049⟩] seg6050 valid6050

theorem f6051 : RowForcing.Closed 15 s6051 :=
  checked [⟨s6040,f6040⟩,⟨s6050,f6050⟩] seg6051 valid6051

theorem f6052 : RowForcing.Closed 15 s6052 :=
  checked [⟨s6036,f6036⟩,⟨s6040,f6040⟩,⟨s6051,f6051⟩] seg6052 valid6052

theorem f6053 : RowForcing.Closed 15 s6053 :=
  checked [⟨s6040,f6040⟩,⟨s6052,f6052⟩] seg6053 valid6053

theorem f6054 : RowForcing.Closed 15 s6054 :=
  checked [⟨s6036,f6036⟩,⟨s6040,f6040⟩,⟨s6053,f6053⟩] seg6054 valid6054

theorem f6055 : RowForcing.Closed 15 s6055 :=
  checked [⟨s6040,f6040⟩,⟨s6054,f6054⟩] seg6055 valid6055

theorem f6056 : RowForcing.Closed 15 s6056 :=
  checked [⟨s6040,f6040⟩,⟨s6055,f6055⟩] seg6056 valid6056

theorem f6057 : RowForcing.Closed 15 s6057 :=
  checked [⟨s6036,f6036⟩,⟨s6056,f6056⟩] seg6057 valid6057

theorem f6058 : RowForcing.Closed 15 s6058 :=
  checked [⟨s6036,f6036⟩,⟨s6057,f6057⟩] seg6058 valid6058

theorem f6059 : RowForcing.Closed 15 s6059 :=
  checked [⟨s4707,f4707⟩,⟨s6058,f6058⟩] seg6059 valid6059

theorem f6060 : RowForcing.Closed 15 s6060 :=
  checked [⟨s6059,f6059⟩] seg6060 valid6060

theorem f6061 : RowForcing.Closed 15 s6061 :=
  checked [] seg6061 valid6061

theorem f6062 : RowForcing.Closed 15 s6062 :=
  checked [] seg6062 valid6062

theorem f6063 : RowForcing.Closed 15 s6063 :=
  checked [⟨s6062,f6062⟩] seg6063 valid6063

theorem f6064 : RowForcing.Closed 15 s6064 :=
  checked [⟨s6063,f6063⟩] seg6064 valid6064

theorem f6065 : RowForcing.Closed 15 s6065 :=
  checked [⟨s6064,f6064⟩] seg6065 valid6065

theorem f6066 : RowForcing.Closed 15 s6066 :=
  checked [⟨s6065,f6065⟩] seg6066 valid6066

theorem f6067 : RowForcing.Closed 15 s6067 :=
  checked [] seg6067 valid6067

theorem f6068 : RowForcing.Closed 15 s6068 :=
  checked [⟨s6066,f6066⟩,⟨s6067,f6067⟩] seg6068 valid6068

theorem f6069 : RowForcing.Closed 15 s6069 :=
  checked [⟨s6068,f6068⟩] seg6069 valid6069

theorem f6070 : RowForcing.Closed 15 s6070 :=
  checked [⟨s6066,f6066⟩,⟨s6069,f6069⟩,⟨s6012,f6012⟩] seg6070 valid6070

theorem f6071 : RowForcing.Closed 15 s6071 :=
  checked [⟨s6061,f6061⟩,⟨s6070,f6070⟩] seg6071 valid6071

theorem f6072 : RowForcing.Closed 15 s6072 :=
  checked [⟨s6071,f6071⟩] seg6072 valid6072

theorem f6073 : RowForcing.Closed 15 s6073 :=
  checked [⟨s6072,f6072⟩] seg6073 valid6073

theorem f6074 : RowForcing.Closed 15 s6074 :=
  checked [] seg6074 valid6074

theorem f6075 : RowForcing.Closed 15 s6075 :=
  checked [] seg6075 valid6075

theorem f6076 : RowForcing.Closed 15 s6076 :=
  checked [⟨s6075,f6075⟩] seg6076 valid6076

theorem f6077 : RowForcing.Closed 15 s6077 :=
  checked [⟨s6076,f6076⟩] seg6077 valid6077

theorem f6078 : RowForcing.Closed 15 s6078 :=
  checked [⟨s6077,f6077⟩] seg6078 valid6078

theorem f6079 : RowForcing.Closed 15 s6079 :=
  checked [⟨s6078,f6078⟩] seg6079 valid6079

theorem f6080 : RowForcing.Closed 15 s6080 :=
  checked [⟨s6079,f6079⟩] seg6080 valid6080

theorem f6081 : RowForcing.Closed 15 s6081 :=
  checked [⟨s6080,f6080⟩] seg6081 valid6081

theorem f6082 : RowForcing.Closed 15 s6082 :=
  checked [] seg6082 valid6082

theorem f6083 : RowForcing.Closed 15 s6083 :=
  checked [⟨s6081,f6081⟩,⟨s6082,f6082⟩] seg6083 valid6083

theorem f6084 : RowForcing.Closed 15 s6084 :=
  checked [⟨s6083,f6083⟩] seg6084 valid6084

theorem f6085 : RowForcing.Closed 15 s6085 :=
  checked [⟨s6084,f6084⟩] seg6085 valid6085

theorem f6086 : RowForcing.Closed 15 s6086 :=
  checked [⟨s6085,f6085⟩] seg6086 valid6086

theorem f6087 : RowForcing.Closed 15 s6087 :=
  checked [⟨s6081,f6081⟩,⟨s6086,f6086⟩,⟨s6012,f6012⟩] seg6087 valid6087

theorem f6088 : RowForcing.Closed 15 s6088 :=
  checked [⟨s6074,f6074⟩,⟨s6087,f6087⟩] seg6088 valid6088

theorem f6089 : RowForcing.Closed 15 s6089 :=
  checked [⟨s6088,f6088⟩] seg6089 valid6089

theorem f6090 : RowForcing.Closed 15 s6090 :=
  checked [] seg6090 valid6090

theorem f6091 : RowForcing.Closed 15 s6091 :=
  checked [⟨s6090,f6090⟩] seg6091 valid6091

theorem f6092 : RowForcing.Closed 15 s6092 :=
  checked [⟨s6091,f6091⟩] seg6092 valid6092

theorem f6093 : RowForcing.Closed 15 s6093 :=
  checked [⟨s6092,f6092⟩] seg6093 valid6093

theorem f6094 : RowForcing.Closed 15 s6094 :=
  checked [⟨s6093,f6093⟩] seg6094 valid6094

theorem f6095 : RowForcing.Closed 15 s6095 :=
  checked [] seg6095 valid6095

theorem f6096 : RowForcing.Closed 15 s6096 :=
  checked [⟨s6094,f6094⟩,⟨s6095,f6095⟩] seg6096 valid6096

theorem f6097 : RowForcing.Closed 15 s6097 :=
  checked [⟨s6096,f6096⟩] seg6097 valid6097

theorem f6098 : RowForcing.Closed 15 s6098 :=
  checked [⟨s6094,f6094⟩,⟨s6097,f6097⟩,⟨s6012,f6012⟩] seg6098 valid6098

theorem f6099 : RowForcing.Closed 15 s6099 :=
  checked [⟨s6089,f6089⟩,⟨s6098,f6098⟩] seg6099 valid6099

theorem f6100 : RowForcing.Closed 15 s6100 :=
  checked [⟨s6073,f6073⟩,⟨s6088,f6088⟩,⟨s6099,f6099⟩] seg6100 valid6100

theorem f6101 : RowForcing.Closed 15 s6101 :=
  checked [⟨s6073,f6073⟩,⟨s6100,f6100⟩] seg6101 valid6101

theorem f6102 : RowForcing.Closed 15 s6102 :=
  checked [⟨s6060,f6060⟩,⟨s6101,f6101⟩] seg6102 valid6102

theorem f6103 : RowForcing.Closed 15 s6103 :=
  checked [] seg6103 valid6103

theorem f6104 : RowForcing.Closed 15 s6104 :=
  checked [⟨s6103,f6103⟩] seg6104 valid6104

theorem f6105 : RowForcing.Closed 15 s6105 :=
  checked [⟨s6104,f6104⟩] seg6105 valid6105

theorem f6106 : RowForcing.Closed 15 s6106 :=
  checked [⟨s6105,f6105⟩] seg6106 valid6106

theorem f6107 : RowForcing.Closed 15 s6107 :=
  checked [⟨s6106,f6106⟩] seg6107 valid6107

theorem f6108 : RowForcing.Closed 15 s6108 :=
  checked [⟨s6107,f6107⟩] seg6108 valid6108

theorem f6109 : RowForcing.Closed 15 s6109 :=
  checked [⟨s6108,f6108⟩] seg6109 valid6109

theorem f6110 : RowForcing.Closed 15 s6110 :=
  checked [] seg6110 valid6110

theorem f6111 : RowForcing.Closed 15 s6111 :=
  checked [⟨s6110,f6110⟩] seg6111 valid6111

theorem f6112 : RowForcing.Closed 15 s6112 :=
  checked [⟨s6111,f6111⟩] seg6112 valid6112

theorem f6113 : RowForcing.Closed 15 s6113 :=
  checked [] seg6113 valid6113

theorem f6114 : RowForcing.Closed 15 s6114 :=
  checked [⟨s6113,f6113⟩] seg6114 valid6114

theorem f6115 : RowForcing.Closed 15 s6115 :=
  checked [⟨s6112,f6112⟩,⟨s6114,f6114⟩] seg6115 valid6115

theorem f6116 : RowForcing.Closed 15 s6116 :=
  checked [⟨s6109,f6109⟩,⟨s6115,f6115⟩] seg6116 valid6116

theorem f6117 : RowForcing.Closed 15 s6117 :=
  checked [⟨s6116,f6116⟩] seg6117 valid6117

theorem f6118 : RowForcing.Closed 15 s6118 :=
  checked [⟨s6109,f6109⟩,⟨s6117,f6117⟩] seg6118 valid6118

theorem f6119 : RowForcing.Closed 15 s6119 :=
  checked [⟨s6118,f6118⟩] seg6119 valid6119

theorem f6120 : RowForcing.Closed 15 s6120 :=
  checked [⟨s6119,f6119⟩] seg6120 valid6120

theorem f6121 : RowForcing.Closed 15 s6121 :=
  checked [] seg6121 valid6121

theorem f6122 : RowForcing.Closed 15 s6122 :=
  checked [⟨s6121,f6121⟩] seg6122 valid6122

theorem f6123 : RowForcing.Closed 15 s6123 :=
  checked [⟨s6122,f6122⟩] seg6123 valid6123

theorem f6124 : RowForcing.Closed 15 s6124 :=
  checked [⟨s6123,f6123⟩] seg6124 valid6124

theorem f6125 : RowForcing.Closed 15 s6125 :=
  checked [⟨s6124,f6124⟩] seg6125 valid6125

theorem f6126 : RowForcing.Closed 15 s6126 :=
  checked [⟨s6125,f6125⟩] seg6126 valid6126

theorem f6127 : RowForcing.Closed 15 s6127 :=
  checked [⟨s6126,f6126⟩] seg6127 valid6127

theorem f6128 : RowForcing.Closed 15 s6128 :=
  checked [] seg6128 valid6128

theorem f6129 : RowForcing.Closed 15 s6129 :=
  checked [⟨s6128,f6128⟩] seg6129 valid6129

theorem f6130 : RowForcing.Closed 15 s6130 :=
  checked [⟨s6129,f6129⟩] seg6130 valid6130

theorem f6131 : RowForcing.Closed 15 s6131 :=
  checked [] seg6131 valid6131

theorem f6132 : RowForcing.Closed 15 s6132 :=
  checked [⟨s6131,f6131⟩] seg6132 valid6132

theorem f6133 : RowForcing.Closed 15 s6133 :=
  checked [⟨s6130,f6130⟩,⟨s6132,f6132⟩] seg6133 valid6133

theorem f6134 : RowForcing.Closed 15 s6134 :=
  checked [⟨s6127,f6127⟩,⟨s6133,f6133⟩] seg6134 valid6134

theorem f6135 : RowForcing.Closed 15 s6135 :=
  checked [⟨s6134,f6134⟩] seg6135 valid6135

theorem f6136 : RowForcing.Closed 15 s6136 :=
  checked [⟨s6127,f6127⟩,⟨s6135,f6135⟩] seg6136 valid6136

theorem f6137 : RowForcing.Closed 15 s6137 :=
  checked [⟨s6120,f6120⟩,⟨s6136,f6136⟩] seg6137 valid6137

theorem f6138 : RowForcing.Closed 15 s6138 :=
  checked [⟨s6137,f6137⟩] seg6138 valid6138

theorem f6139 : RowForcing.Closed 15 s6139 :=
  checked [⟨s6138,f6138⟩] seg6139 valid6139

theorem f6140 : RowForcing.Closed 15 s6140 :=
  checked [⟨s6139,f6139⟩] seg6140 valid6140

theorem f6141 : RowForcing.Closed 15 s6141 :=
  checked [] seg6141 valid6141

theorem f6142 : RowForcing.Closed 15 s6142 :=
  checked [⟨s6141,f6141⟩] seg6142 valid6142

theorem f6143 : RowForcing.Closed 15 s6143 :=
  checked [⟨s6142,f6142⟩] seg6143 valid6143

theorem f6144 : RowForcing.Closed 15 s6144 :=
  checked [] seg6144 valid6144

theorem f6145 : RowForcing.Closed 15 s6145 :=
  checked [⟨s6144,f6144⟩] seg6145 valid6145

theorem f6146 : RowForcing.Closed 15 s6146 :=
  checked [⟨s6143,f6143⟩,⟨s6145,f6145⟩] seg6146 valid6146

theorem f6147 : RowForcing.Closed 15 s6147 :=
  checked [⟨s6146,f6146⟩] seg6147 valid6147

theorem f6148 : RowForcing.Closed 15 s6148 :=
  checked [⟨s6147,f6147⟩] seg6148 valid6148

theorem f6149 : RowForcing.Closed 15 s6149 :=
  checked [] seg6149 valid6149

theorem f6150 : RowForcing.Closed 15 s6150 :=
  checked [⟨s6149,f6149⟩] seg6150 valid6150

theorem f6151 : RowForcing.Closed 15 s6151 :=
  checked [⟨s6150,f6150⟩] seg6151 valid6151

theorem f6152 : RowForcing.Closed 15 s6152 :=
  checked [] seg6152 valid6152

theorem f6153 : RowForcing.Closed 15 s6153 :=
  checked [⟨s6152,f6152⟩] seg6153 valid6153

theorem f6154 : RowForcing.Closed 15 s6154 :=
  checked [⟨s6151,f6151⟩,⟨s6153,f6153⟩] seg6154 valid6154

theorem f6155 : RowForcing.Closed 15 s6155 :=
  checked [⟨s6148,f6148⟩,⟨s6154,f6154⟩] seg6155 valid6155

theorem f6156 : RowForcing.Closed 15 s6156 :=
  checked [⟨s6148,f6148⟩,⟨s6155,f6155⟩] seg6156 valid6156

theorem f6157 : RowForcing.Closed 15 s6157 :=
  checked [] seg6157 valid6157

theorem f6158 : RowForcing.Closed 15 s6158 :=
  checked [⟨s6156,f6156⟩,⟨s6157,f6157⟩] seg6158 valid6158

theorem f6159 : RowForcing.Closed 15 s6159 :=
  checked [⟨s6140,f6140⟩,⟨s6158,f6158⟩] seg6159 valid6159

theorem f6160 : RowForcing.Closed 15 s6160 :=
  checked [] seg6160 valid6160

theorem f6161 : RowForcing.Closed 15 s6161 :=
  checked [⟨s6160,f6160⟩] seg6161 valid6161

theorem f6162 : RowForcing.Closed 15 s6162 :=
  checked [⟨s6161,f6161⟩] seg6162 valid6162

theorem f6163 : RowForcing.Closed 15 s6163 :=
  checked [⟨s6162,f6162⟩] seg6163 valid6163

theorem f6164 : RowForcing.Closed 15 s6164 :=
  checked [] seg6164 valid6164

theorem f6165 : RowForcing.Closed 15 s6165 :=
  checked [⟨s4843,f4843⟩,⟨s3861,f3861⟩,⟨s6164,f6164⟩] seg6165 valid6165

theorem f6166 : RowForcing.Closed 15 s6166 :=
  checked [] seg6166 valid6166

theorem f6167 : RowForcing.Closed 15 s6167 :=
  checked [⟨s6166,f6166⟩] seg6167 valid6167

theorem f6168 : RowForcing.Closed 15 s6168 :=
  checked [] seg6168 valid6168

theorem f6169 : RowForcing.Closed 15 s6169 :=
  checked [] seg6169 valid6169

theorem f6170 : RowForcing.Closed 15 s6170 :=
  checked [⟨s6163,f6163⟩,⟨s6169,f6169⟩,⟨s4311,f4311⟩] seg6170 valid6170

theorem f6171 : RowForcing.Closed 15 s6171 :=
  checked [⟨s6170,f6170⟩] seg6171 valid6171

theorem f6172 : RowForcing.Closed 15 s6172 :=
  checked [⟨s6171,f6171⟩] seg6172 valid6172

theorem f6173 : RowForcing.Closed 15 s6173 :=
  checked [] seg6173 valid6173

theorem f6174 : RowForcing.Closed 15 s6174 :=
  checked [⟨s6163,f6163⟩,⟨s6173,f6173⟩] seg6174 valid6174

theorem f6175 : RowForcing.Closed 15 s6175 :=
  checked [⟨s6163,f6163⟩,⟨s6172,f6172⟩,⟨s6174,f6174⟩] seg6175 valid6175

theorem f6176 : RowForcing.Closed 15 s6176 :=
  checked [⟨s6163,f6163⟩,⟨s6167,f6167⟩,⟨s6175,f6175⟩] seg6176 valid6176

theorem f6177 : RowForcing.Closed 15 s6177 :=
  checked [⟨s6167,f6167⟩,⟨s6163,f6163⟩,⟨s6168,f6168⟩,⟨s6176,f6176⟩] seg6177 valid6177

theorem f6178 : RowForcing.Closed 15 s6178 :=
  checked [⟨s6165,f6165⟩,⟨s6177,f6177⟩] seg6178 valid6178

theorem f6179 : RowForcing.Closed 15 s6179 :=
  checked [⟨s6163,f6163⟩,⟨s6178,f6178⟩] seg6179 valid6179

theorem f6180 : RowForcing.Closed 15 s6180 :=
  checked [⟨s6163,f6163⟩,⟨s6179,f6179⟩] seg6180 valid6180

theorem f6181 : RowForcing.Closed 15 s6181 :=
  checked [⟨s6159,f6159⟩,⟨s6180,f6180⟩,⟨s4843,f4843⟩] seg6181 valid6181

theorem f6182 : RowForcing.Closed 15 s6182 :=
  checked [] seg6182 valid6182

theorem f6183 : RowForcing.Closed 15 s6183 :=
  checked [⟨s6182,f6182⟩] seg6183 valid6183

theorem f6184 : RowForcing.Closed 15 s6184 :=
  checked [⟨s6183,f6183⟩] seg6184 valid6184

theorem f6185 : RowForcing.Closed 15 s6185 :=
  checked [] seg6185 valid6185

theorem f6186 : RowForcing.Closed 15 s6186 :=
  checked [⟨s6185,f6185⟩] seg6186 valid6186

theorem f6187 : RowForcing.Closed 15 s6187 :=
  checked [⟨s6184,f6184⟩,⟨s6186,f6186⟩] seg6187 valid6187

theorem f6188 : RowForcing.Closed 15 s6188 :=
  checked [⟨s6187,f6187⟩] seg6188 valid6188

theorem f6189 : RowForcing.Closed 15 s6189 :=
  checked [⟨s6188,f6188⟩] seg6189 valid6189

theorem f6190 : RowForcing.Closed 15 s6190 :=
  checked [] seg6190 valid6190

theorem f6191 : RowForcing.Closed 15 s6191 :=
  checked [⟨s6190,f6190⟩] seg6191 valid6191

theorem f6192 : RowForcing.Closed 15 s6192 :=
  checked [⟨s6191,f6191⟩] seg6192 valid6192

theorem f6193 : RowForcing.Closed 15 s6193 :=
  checked [] seg6193 valid6193

theorem f6194 : RowForcing.Closed 15 s6194 :=
  checked [⟨s6193,f6193⟩] seg6194 valid6194

theorem f6195 : RowForcing.Closed 15 s6195 :=
  checked [⟨s6192,f6192⟩,⟨s6194,f6194⟩] seg6195 valid6195

theorem f6196 : RowForcing.Closed 15 s6196 :=
  checked [⟨s6189,f6189⟩,⟨s6195,f6195⟩] seg6196 valid6196

theorem f6197 : RowForcing.Closed 15 s6197 :=
  checked [⟨s6189,f6189⟩,⟨s6196,f6196⟩] seg6197 valid6197

theorem f6198 : RowForcing.Closed 15 s6198 :=
  checked [⟨s5322,f5322⟩] seg6198 valid6198

theorem f6199 : RowForcing.Closed 15 s6199 :=
  checked [⟨s5776,f5776⟩,⟨s5322,f5322⟩,⟨s6198,f6198⟩] seg6199 valid6199

theorem f6200 : RowForcing.Closed 15 s6200 :=
  checked [⟨s6199,f6199⟩] seg6200 valid6200

theorem f6201 : RowForcing.Closed 15 s6201 :=
  checked [⟨s6197,f6197⟩,⟨s5776,f5776⟩,⟨s6200,f6200⟩] seg6201 valid6201

theorem f6202 : RowForcing.Closed 15 s6202 :=
  checked [] seg6202 valid6202

theorem f6203 : RowForcing.Closed 15 s6203 :=
  checked [] seg6203 valid6203

theorem f6204 : RowForcing.Closed 15 s6204 :=
  checked [] seg6204 valid6204

theorem f6205 : RowForcing.Closed 15 s6205 :=
  checked [⟨s6204,f6204⟩] seg6205 valid6205

theorem f6206 : RowForcing.Closed 15 s6206 :=
  checked [⟨s6203,f6203⟩,⟨s6205,f6205⟩] seg6206 valid6206

theorem f6207 : RowForcing.Closed 15 s6207 :=
  checked [⟨s6202,f6202⟩,⟨s6206,f6206⟩] seg6207 valid6207

theorem f6208 : RowForcing.Closed 15 s6208 :=
  checked [⟨s4209,f4209⟩,⟨s6207,f6207⟩] seg6208 valid6208

theorem f6209 : RowForcing.Closed 15 s6209 :=
  checked [] seg6209 valid6209

theorem f6210 : RowForcing.Closed 15 s6210 :=
  checked [] seg6210 valid6210

theorem f6211 : RowForcing.Closed 15 s6211 :=
  checked [⟨s6210,f6210⟩] seg6211 valid6211

theorem f6212 : RowForcing.Closed 15 s6212 :=
  checked [⟨s6211,f6211⟩] seg6212 valid6212

theorem f6213 : RowForcing.Closed 15 s6213 :=
  checked [⟨s6212,f6212⟩] seg6213 valid6213

theorem f6214 : RowForcing.Closed 15 s6214 :=
  checked [] seg6214 valid6214

theorem f6215 : RowForcing.Closed 15 s6215 :=
  checked [⟨s6214,f6214⟩] seg6215 valid6215

theorem f6216 : RowForcing.Closed 15 s6216 :=
  checked [⟨s6213,f6213⟩,⟨s6215,f6215⟩] seg6216 valid6216

theorem f6217 : RowForcing.Closed 15 s6217 :=
  checked [⟨s6209,f6209⟩,⟨s6216,f6216⟩] seg6217 valid6217

theorem f6218 : RowForcing.Closed 15 s6218 :=
  checked [] seg6218 valid6218

theorem f6219 : RowForcing.Closed 15 s6219 :=
  checked [⟨s6218,f6218⟩] seg6219 valid6219

theorem f6220 : RowForcing.Closed 15 s6220 :=
  checked [⟨s6219,f6219⟩] seg6220 valid6220

theorem f6221 : RowForcing.Closed 15 s6221 :=
  checked [] seg6221 valid6221

theorem f6222 : RowForcing.Closed 15 s6222 :=
  checked [] seg6222 valid6222

theorem f6223 : RowForcing.Closed 15 s6223 :=
  checked [⟨s6222,f6222⟩] seg6223 valid6223

theorem f6224 : RowForcing.Closed 15 s6224 :=
  checked [⟨s6221,f6221⟩,⟨s6223,f6223⟩] seg6224 valid6224

theorem f6225 : RowForcing.Closed 15 s6225 :=
  checked [⟨s6221,f6221⟩,⟨s6224,f6224⟩] seg6225 valid6225

theorem f6226 : RowForcing.Closed 15 s6226 :=
  checked [] seg6226 valid6226

theorem f6227 : RowForcing.Closed 15 s6227 :=
  checked [⟨s6226,f6226⟩] seg6227 valid6227

theorem f6228 : RowForcing.Closed 15 s6228 :=
  checked [] seg6228 valid6228

theorem f6229 : RowForcing.Closed 15 s6229 :=
  checked [⟨s6227,f6227⟩] seg6229 valid6229

theorem f6230 : RowForcing.Closed 15 s6230 :=
  checked [⟨s6228,f6228⟩,⟨s6229,f6229⟩] seg6230 valid6230

theorem f6231 : RowForcing.Closed 15 s6231 :=
  checked [⟨s6221,f6221⟩,⟨s6225,f6225⟩,⟨s6227,f6227⟩,⟨s6230,f6230⟩] seg6231 valid6231

theorem f6232 : RowForcing.Closed 15 s6232 :=
  checked [⟨s6221,f6221⟩,⟨s6225,f6225⟩,⟨s6231,f6231⟩] seg6232 valid6232

theorem f6233 : RowForcing.Closed 15 s6233 :=
  checked [⟨s6217,f6217⟩,⟨s6220,f6220⟩,⟨s6232,f6232⟩] seg6233 valid6233

theorem f6234 : RowForcing.Closed 15 s6234 :=
  checked [⟨s6233,f6233⟩] seg6234 valid6234

theorem f6235 : RowForcing.Closed 15 s6235 :=
  checked [] seg6235 valid6235

theorem f6236 : RowForcing.Closed 15 s6236 :=
  checked [] seg6236 valid6236

theorem f6237 : RowForcing.Closed 15 s6237 :=
  checked [⟨s6236,f6236⟩] seg6237 valid6237

theorem f6238 : RowForcing.Closed 15 s6238 :=
  checked [] seg6238 valid6238

theorem f6239 : RowForcing.Closed 15 s6239 :=
  checked [⟨s6237,f6237⟩,⟨s6238,f6238⟩] seg6239 valid6239

theorem f6240 : RowForcing.Closed 15 s6240 :=
  checked [⟨s6235,f6235⟩,⟨s6239,f6239⟩] seg6240 valid6240

theorem f6241 : RowForcing.Closed 15 s6241 :=
  checked [] seg6241 valid6241

theorem f6242 : RowForcing.Closed 15 s6242 :=
  checked [⟨s6241,f6241⟩] seg6242 valid6242

theorem f6243 : RowForcing.Closed 15 s6243 :=
  checked [⟨s6242,f6242⟩] seg6243 valid6243

theorem f6244 : RowForcing.Closed 15 s6244 :=
  checked [] seg6244 valid6244

theorem f6245 : RowForcing.Closed 15 s6245 :=
  checked [] seg6245 valid6245

theorem f6246 : RowForcing.Closed 15 s6246 :=
  checked [⟨s6245,f6245⟩] seg6246 valid6246

theorem f6247 : RowForcing.Closed 15 s6247 :=
  checked [] seg6247 valid6247

theorem f6248 : RowForcing.Closed 15 s6248 :=
  checked [⟨s6247,f6247⟩] seg6248 valid6248

theorem f6249 : RowForcing.Closed 15 s6249 :=
  checked [⟨s6244,f6244⟩,⟨s6246,f6246⟩,⟨s6248,f6248⟩] seg6249 valid6249

theorem f6250 : RowForcing.Closed 15 s6250 :=
  checked [⟨s5634,f5634⟩,⟨s4209,f4209⟩,⟨s6249,f6249⟩] seg6250 valid6250

theorem f6251 : RowForcing.Closed 15 s6251 :=
  checked [⟨s6250,f6250⟩] seg6251 valid6251

theorem f6252 : RowForcing.Closed 15 s6252 :=
  checked [⟨s6251,f6251⟩] seg6252 valid6252

theorem f6253 : RowForcing.Closed 15 s6253 :=
  checked [] seg6253 valid6253

theorem f6254 : RowForcing.Closed 15 s6254 :=
  checked [] seg6254 valid6254

end ErdosGyarfas.Rows.K15
