import ErdosGyarfas.Rows.K15Data32
import ErdosGyarfas.Rows.K15Proof31

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f7014 : RowForcing.Closed 15 s7014 :=
  checked [⟨s7013,f7013⟩] seg7014 valid7014

theorem f7015 : RowForcing.Closed 15 s7015 :=
  checked [] seg7015 valid7015

theorem f7016 : RowForcing.Closed 15 s7016 :=
  checked [⟨s7015,f7015⟩] seg7016 valid7016

theorem f7017 : RowForcing.Closed 15 s7017 :=
  checked [⟨s7016,f7016⟩] seg7017 valid7017

theorem f7018 : RowForcing.Closed 15 s7018 :=
  checked [] seg7018 valid7018

theorem f7019 : RowForcing.Closed 15 s7019 :=
  checked [⟨s7018,f7018⟩] seg7019 valid7019

theorem f7020 : RowForcing.Closed 15 s7020 :=
  checked [⟨s7017,f7017⟩,⟨s7019,f7019⟩] seg7020 valid7020

theorem f7021 : RowForcing.Closed 15 s7021 :=
  checked [⟨s7020,f7020⟩] seg7021 valid7021

theorem f7022 : RowForcing.Closed 15 s7022 :=
  checked [⟨s7021,f7021⟩] seg7022 valid7022

theorem f7023 : RowForcing.Closed 15 s7023 :=
  checked [⟨s7022,f7022⟩] seg7023 valid7023

theorem f7024 : RowForcing.Closed 15 s7024 :=
  checked [] seg7024 valid7024

theorem f7025 : RowForcing.Closed 15 s7025 :=
  checked [⟨s7024,f7024⟩] seg7025 valid7025

theorem f7026 : RowForcing.Closed 15 s7026 :=
  checked [⟨s7025,f7025⟩] seg7026 valid7026

theorem f7027 : RowForcing.Closed 15 s7027 :=
  checked [] seg7027 valid7027

theorem f7028 : RowForcing.Closed 15 s7028 :=
  checked [⟨s7027,f7027⟩] seg7028 valid7028

theorem f7029 : RowForcing.Closed 15 s7029 :=
  checked [⟨s7026,f7026⟩,⟨s7028,f7028⟩] seg7029 valid7029

theorem f7030 : RowForcing.Closed 15 s7030 :=
  checked [⟨s7023,f7023⟩,⟨s7029,f7029⟩] seg7030 valid7030

theorem f7031 : RowForcing.Closed 15 s7031 :=
  checked [⟨s7023,f7023⟩,⟨s7030,f7030⟩] seg7031 valid7031

theorem f7032 : RowForcing.Closed 15 s7032 :=
  checked [⟨s7023,f7023⟩,⟨s7031,f7031⟩] seg7032 valid7032

theorem f7033 : RowForcing.Closed 15 s7033 :=
  checked [⟨s7032,f7032⟩] seg7033 valid7033

theorem f7034 : RowForcing.Closed 15 s7034 :=
  checked [⟨s7033,f7033⟩] seg7034 valid7034

theorem f7035 : RowForcing.Closed 15 s7035 :=
  checked [⟨s7034,f7034⟩] seg7035 valid7035

theorem f7036 : RowForcing.Closed 15 s7036 :=
  checked [⟨s7034,f7034⟩,⟨s7035,f7035⟩] seg7036 valid7036

theorem f7037 : RowForcing.Closed 15 s7037 :=
  checked [⟨s7014,f7014⟩,⟨s7036,f7036⟩] seg7037 valid7037

theorem f7038 : RowForcing.Closed 15 s7038 :=
  checked [⟨s7014,f7014⟩,⟨s7037,f7037⟩] seg7038 valid7038

theorem f7039 : RowForcing.Closed 15 s7039 :=
  checked [⟨s6968,f6968⟩,⟨s7014,f7014⟩,⟨s7038,f7038⟩] seg7039 valid7039

theorem f7040 : RowForcing.Closed 15 s7040 :=
  checked [⟨s7039,f7039⟩] seg7040 valid7040

theorem f7041 : RowForcing.Closed 15 s7041 :=
  checked [⟨s7040,f7040⟩] seg7041 valid7041

theorem f7042 : RowForcing.Closed 15 s7042 :=
  checked [] seg7042 valid7042

theorem f7043 : RowForcing.Closed 15 s7043 :=
  checked [⟨s7042,f7042⟩] seg7043 valid7043

theorem f7044 : RowForcing.Closed 15 s7044 :=
  checked [⟨s7043,f7043⟩] seg7044 valid7044

theorem f7045 : RowForcing.Closed 15 s7045 :=
  checked [] seg7045 valid7045

theorem f7046 : RowForcing.Closed 15 s7046 :=
  checked [⟨s7045,f7045⟩] seg7046 valid7046

theorem f7047 : RowForcing.Closed 15 s7047 :=
  checked [⟨s7044,f7044⟩,⟨s7046,f7046⟩] seg7047 valid7047

theorem f7048 : RowForcing.Closed 15 s7048 :=
  checked [⟨s7047,f7047⟩] seg7048 valid7048

theorem f7049 : RowForcing.Closed 15 s7049 :=
  checked [⟨s7048,f7048⟩] seg7049 valid7049

theorem f7050 : RowForcing.Closed 15 s7050 :=
  checked [⟨s7049,f7049⟩] seg7050 valid7050

theorem f7051 : RowForcing.Closed 15 s7051 :=
  checked [] seg7051 valid7051

theorem f7052 : RowForcing.Closed 15 s7052 :=
  checked [⟨s7051,f7051⟩] seg7052 valid7052

theorem f7053 : RowForcing.Closed 15 s7053 :=
  checked [⟨s7052,f7052⟩] seg7053 valid7053

theorem f7054 : RowForcing.Closed 15 s7054 :=
  checked [] seg7054 valid7054

theorem f7055 : RowForcing.Closed 15 s7055 :=
  checked [⟨s7054,f7054⟩] seg7055 valid7055

theorem f7056 : RowForcing.Closed 15 s7056 :=
  checked [⟨s7053,f7053⟩,⟨s7055,f7055⟩] seg7056 valid7056

theorem f7057 : RowForcing.Closed 15 s7057 :=
  checked [⟨s7050,f7050⟩,⟨s7056,f7056⟩] seg7057 valid7057

theorem f7058 : RowForcing.Closed 15 s7058 :=
  checked [⟨s7050,f7050⟩,⟨s7057,f7057⟩] seg7058 valid7058

theorem f7059 : RowForcing.Closed 15 s7059 :=
  checked [⟨s7050,f7050⟩,⟨s7058,f7058⟩] seg7059 valid7059

theorem f7060 : RowForcing.Closed 15 s7060 :=
  checked [⟨s7059,f7059⟩] seg7060 valid7060

theorem f7061 : RowForcing.Closed 15 s7061 :=
  checked [⟨s7060,f7060⟩] seg7061 valid7061

theorem f7062 : RowForcing.Closed 15 s7062 :=
  checked [⟨s7061,f7061⟩] seg7062 valid7062

theorem f7063 : RowForcing.Closed 15 s7063 :=
  checked [⟨s7061,f7061⟩,⟨s7062,f7062⟩] seg7063 valid7063

theorem f7064 : RowForcing.Closed 15 s7064 :=
  checked [⟨s7041,f7041⟩,⟨s7063,f7063⟩] seg7064 valid7064

theorem f7065 : RowForcing.Closed 15 s7065 :=
  checked [⟨s7041,f7041⟩,⟨s7064,f7064⟩] seg7065 valid7065

theorem f7066 : RowForcing.Closed 15 s7066 :=
  checked [⟨s7041,f7041⟩,⟨s7065,f7065⟩] seg7066 valid7066

theorem f7067 : RowForcing.Closed 15 s7067 :=
  checked [⟨s7041,f7041⟩,⟨s7066,f7066⟩] seg7067 valid7067

theorem f7068 : RowForcing.Closed 15 s7068 :=
  checked [⟨s6968,f6968⟩,⟨s7041,f7041⟩,⟨s7067,f7067⟩] seg7068 valid7068

theorem f7069 : RowForcing.Closed 15 s7069 :=
  checked [⟨s6968,f6968⟩,⟨s7041,f7041⟩,⟨s7068,f7068⟩] seg7069 valid7069

theorem f7070 : RowForcing.Closed 15 s7070 :=
  checked [⟨s6968,f6968⟩,⟨s7069,f7069⟩] seg7070 valid7070

theorem f7071 : RowForcing.Closed 15 s7071 :=
  checked [⟨s6968,f6968⟩,⟨s7070,f7070⟩] seg7071 valid7071

theorem f7072 : RowForcing.Closed 15 s7072 :=
  checked [⟨s6918,f6918⟩,⟨s6968,f6968⟩,⟨s7071,f7071⟩] seg7072 valid7072

theorem f7073 : RowForcing.Closed 15 s7073 :=
  checked [] seg7073 valid7073

theorem f7074 : RowForcing.Closed 15 s7074 :=
  checked [] seg7074 valid7074

theorem f7075 : RowForcing.Closed 15 s7075 :=
  checked [⟨s7072,f7072⟩,⟨s7073,f7073⟩,⟨s7074,f7074⟩] seg7075 valid7075

theorem f7076 : RowForcing.Closed 15 s7076 :=
  checked [⟨s7072,f7072⟩,⟨s7075,f7075⟩] seg7076 valid7076

theorem f7077 : RowForcing.Closed 15 s7077 :=
  checked [⟨s7076,f7076⟩] seg7077 valid7077

theorem f7078 : RowForcing.Closed 15 s7078 :=
  checked [⟨s6918,f6918⟩,⟨s6968,f6968⟩,⟨s7077,f7077⟩] seg7078 valid7078

theorem f7079 : RowForcing.Closed 15 s7079 :=
  checked [⟨s7078,f7078⟩] seg7079 valid7079

theorem f7080 : RowForcing.Closed 15 s7080 :=
  checked [] seg7080 valid7080

theorem f7081 : RowForcing.Closed 15 s7081 :=
  checked [] seg7081 valid7081

theorem f7082 : RowForcing.Closed 15 s7082 :=
  checked [⟨s6918,f6918⟩,⟨s7079,f7079⟩,⟨s7080,f7080⟩,⟨s7081,f7081⟩] seg7082 valid7082

theorem f7083 : RowForcing.Closed 15 s7083 :=
  checked [⟨s7079,f7079⟩,⟨s7082,f7082⟩] seg7083 valid7083

theorem f7084 : RowForcing.Closed 15 s7084 :=
  checked [⟨s7079,f7079⟩,⟨s7083,f7083⟩] seg7084 valid7084

theorem f7085 : RowForcing.Closed 15 s7085 :=
  checked [⟨s7079,f7079⟩,⟨s7084,f7084⟩] seg7085 valid7085

theorem f7086 : RowForcing.Closed 15 s7086 :=
  checked [⟨s7079,f7079⟩,⟨s7085,f7085⟩] seg7086 valid7086

theorem f7087 : RowForcing.Closed 15 s7087 :=
  checked [⟨s7086,f7086⟩] seg7087 valid7087

theorem f7088 : RowForcing.Closed 15 s7088 :=
  checked [] seg7088 valid7088

theorem f7089 : RowForcing.Closed 15 s7089 :=
  checked [⟨s7088,f7088⟩] seg7089 valid7089

theorem f7090 : RowForcing.Closed 15 s7090 :=
  checked [⟨s7089,f7089⟩] seg7090 valid7090

theorem f7091 : RowForcing.Closed 15 s7091 :=
  checked [] seg7091 valid7091

theorem f7092 : RowForcing.Closed 15 s7092 :=
  checked [⟨s7091,f7091⟩] seg7092 valid7092

theorem f7093 : RowForcing.Closed 15 s7093 :=
  checked [⟨s7090,f7090⟩,⟨s7092,f7092⟩] seg7093 valid7093

theorem f7094 : RowForcing.Closed 15 s7094 :=
  checked [⟨s7093,f7093⟩] seg7094 valid7094

theorem f7095 : RowForcing.Closed 15 s7095 :=
  checked [⟨s7094,f7094⟩] seg7095 valid7095

theorem f7096 : RowForcing.Closed 15 s7096 :=
  checked [⟨s7095,f7095⟩] seg7096 valid7096

theorem f7097 : RowForcing.Closed 15 s7097 :=
  checked [] seg7097 valid7097

theorem f7098 : RowForcing.Closed 15 s7098 :=
  checked [⟨s7097,f7097⟩] seg7098 valid7098

theorem f7099 : RowForcing.Closed 15 s7099 :=
  checked [⟨s7098,f7098⟩] seg7099 valid7099

theorem f7100 : RowForcing.Closed 15 s7100 :=
  checked [] seg7100 valid7100

theorem f7101 : RowForcing.Closed 15 s7101 :=
  checked [⟨s7100,f7100⟩] seg7101 valid7101

theorem f7102 : RowForcing.Closed 15 s7102 :=
  checked [⟨s7099,f7099⟩,⟨s7101,f7101⟩] seg7102 valid7102

theorem f7103 : RowForcing.Closed 15 s7103 :=
  checked [⟨s7096,f7096⟩,⟨s7102,f7102⟩] seg7103 valid7103

theorem f7104 : RowForcing.Closed 15 s7104 :=
  checked [⟨s7096,f7096⟩,⟨s7103,f7103⟩] seg7104 valid7104

theorem f7105 : RowForcing.Closed 15 s7105 :=
  checked [⟨s7096,f7096⟩,⟨s7104,f7104⟩] seg7105 valid7105

theorem f7106 : RowForcing.Closed 15 s7106 :=
  checked [⟨s7105,f7105⟩] seg7106 valid7106

theorem f7107 : RowForcing.Closed 15 s7107 :=
  checked [⟨s7106,f7106⟩] seg7107 valid7107

theorem f7108 : RowForcing.Closed 15 s7108 :=
  checked [⟨s7107,f7107⟩] seg7108 valid7108

theorem f7109 : RowForcing.Closed 15 s7109 :=
  checked [⟨s7087,f7087⟩,⟨s7107,f7107⟩,⟨s7108,f7108⟩] seg7109 valid7109

theorem f7110 : RowForcing.Closed 15 s7110 :=
  checked [⟨s6990,f6990⟩,⟨s6968,f6968⟩,⟨s7086,f7086⟩,⟨s7109,f7109⟩] seg7110 valid7110

theorem f7111 : RowForcing.Closed 15 s7111 :=
  checked [⟨s6990,f6990⟩,⟨s6968,f6968⟩,⟨s7110,f7110⟩] seg7111 valid7111

theorem f7112 : RowForcing.Closed 15 s7112 :=
  checked [⟨s7111,f7111⟩] seg7112 valid7112

theorem f7113 : RowForcing.Closed 15 s7113 :=
  checked [] seg7113 valid7113

theorem f7114 : RowForcing.Closed 15 s7114 :=
  checked [⟨s7113,f7113⟩] seg7114 valid7114

theorem f7115 : RowForcing.Closed 15 s7115 :=
  checked [⟨s7114,f7114⟩] seg7115 valid7115

theorem f7116 : RowForcing.Closed 15 s7116 :=
  checked [] seg7116 valid7116

theorem f7117 : RowForcing.Closed 15 s7117 :=
  checked [⟨s7116,f7116⟩] seg7117 valid7117

theorem f7118 : RowForcing.Closed 15 s7118 :=
  checked [⟨s7115,f7115⟩,⟨s7117,f7117⟩] seg7118 valid7118

theorem f7119 : RowForcing.Closed 15 s7119 :=
  checked [⟨s7118,f7118⟩] seg7119 valid7119

theorem f7120 : RowForcing.Closed 15 s7120 :=
  checked [⟨s7119,f7119⟩] seg7120 valid7120

theorem f7121 : RowForcing.Closed 15 s7121 :=
  checked [⟨s7120,f7120⟩] seg7121 valid7121

theorem f7122 : RowForcing.Closed 15 s7122 :=
  checked [] seg7122 valid7122

theorem f7123 : RowForcing.Closed 15 s7123 :=
  checked [⟨s7122,f7122⟩] seg7123 valid7123

theorem f7124 : RowForcing.Closed 15 s7124 :=
  checked [⟨s7123,f7123⟩] seg7124 valid7124

theorem f7125 : RowForcing.Closed 15 s7125 :=
  checked [] seg7125 valid7125

theorem f7126 : RowForcing.Closed 15 s7126 :=
  checked [⟨s7125,f7125⟩] seg7126 valid7126

theorem f7127 : RowForcing.Closed 15 s7127 :=
  checked [⟨s7124,f7124⟩,⟨s7126,f7126⟩] seg7127 valid7127

theorem f7128 : RowForcing.Closed 15 s7128 :=
  checked [⟨s7121,f7121⟩,⟨s7127,f7127⟩] seg7128 valid7128

theorem f7129 : RowForcing.Closed 15 s7129 :=
  checked [⟨s7121,f7121⟩,⟨s7128,f7128⟩] seg7129 valid7129

theorem f7130 : RowForcing.Closed 15 s7130 :=
  checked [⟨s7121,f7121⟩,⟨s7129,f7129⟩] seg7130 valid7130

theorem f7131 : RowForcing.Closed 15 s7131 :=
  checked [⟨s7130,f7130⟩] seg7131 valid7131

theorem f7132 : RowForcing.Closed 15 s7132 :=
  checked [⟨s7131,f7131⟩] seg7132 valid7132

theorem f7133 : RowForcing.Closed 15 s7133 :=
  checked [⟨s7132,f7132⟩] seg7133 valid7133

theorem f7134 : RowForcing.Closed 15 s7134 :=
  checked [⟨s7112,f7112⟩,⟨s7132,f7132⟩,⟨s7133,f7133⟩] seg7134 valid7134

theorem f7135 : RowForcing.Closed 15 s7135 :=
  checked [⟨s6990,f6990⟩,⟨s6968,f6968⟩,⟨s7111,f7111⟩,⟨s7134,f7134⟩] seg7135 valid7135

theorem f7136 : RowForcing.Closed 15 s7136 :=
  checked [⟨s6990,f6990⟩,⟨s6968,f6968⟩,⟨s7135,f7135⟩] seg7136 valid7136

theorem f7137 : RowForcing.Closed 15 s7137 :=
  checked [⟨s6888,f6888⟩,⟨s6892,f6892⟩,⟨s6918,f6918⟩,⟨s6968,f6968⟩,⟨s7136,f7136⟩] seg7137 valid7137

theorem f7138 : RowForcing.Closed 15 s7138 :=
  checked [⟨s6888,f6888⟩,⟨s6892,f6892⟩,⟨s6918,f6918⟩,⟨s7137,f7137⟩] seg7138 valid7138

theorem f7139 : RowForcing.Closed 15 s7139 :=
  checked [⟨s6888,f6888⟩,⟨s7138,f7138⟩] seg7139 valid7139

theorem f7140 : RowForcing.Closed 15 s7140 :=
  checked [] seg7140 valid7140

theorem f7141 : RowForcing.Closed 15 s7141 :=
  checked [] seg7141 valid7141

theorem f7142 : RowForcing.Closed 15 s7142 :=
  checked [⟨s7141,f7141⟩] seg7142 valid7142

theorem f7143 : RowForcing.Closed 15 s7143 :=
  checked [⟨s7142,f7142⟩] seg7143 valid7143

theorem f7144 : RowForcing.Closed 15 s7144 :=
  checked [⟨s7143,f7143⟩] seg7144 valid7144

theorem f7145 : RowForcing.Closed 15 s7145 :=
  checked [] seg7145 valid7145

theorem f7146 : RowForcing.Closed 15 s7146 :=
  checked [⟨s7145,f7145⟩] seg7146 valid7146

theorem f7147 : RowForcing.Closed 15 s7147 :=
  checked [⟨s7140,f7140⟩,⟨s7144,f7144⟩,⟨s7146,f7146⟩] seg7147 valid7147

theorem f7148 : RowForcing.Closed 15 s7148 :=
  checked [⟨s7144,f7144⟩,⟨s7140,f7140⟩,⟨s7147,f7147⟩] seg7148 valid7148

theorem f7149 : RowForcing.Closed 15 s7149 :=
  checked [⟨s7140,f7140⟩,⟨s7148,f7148⟩] seg7149 valid7149

theorem f7150 : RowForcing.Closed 15 s7150 :=
  checked [⟨s7149,f7149⟩] seg7150 valid7150

theorem f7151 : RowForcing.Closed 15 s7151 :=
  checked [⟨s7150,f7150⟩,⟨s6725,f6725⟩] seg7151 valid7151

theorem f7152 : RowForcing.Closed 15 s7152 :=
  checked [] seg7152 valid7152

theorem f7153 : RowForcing.Closed 15 s7153 :=
  checked [] seg7153 valid7153

theorem f7154 : RowForcing.Closed 15 s7154 :=
  checked [] seg7154 valid7154

theorem f7155 : RowForcing.Closed 15 s7155 :=
  checked [⟨s7153,f7153⟩,⟨s3614,f3614⟩,⟨s7154,f7154⟩] seg7155 valid7155

theorem f7156 : RowForcing.Closed 15 s7156 :=
  checked [⟨s7150,f7150⟩,⟨s7151,f7151⟩,⟨s7152,f7152⟩,⟨s6725,f6725⟩,⟨s7155,f7155⟩] seg7156 valid7156

theorem f7157 : RowForcing.Closed 15 s7157 :=
  checked [] seg7157 valid7157

theorem f7158 : RowForcing.Closed 15 s7158 :=
  checked [⟨s7157,f7157⟩] seg7158 valid7158

theorem f7159 : RowForcing.Closed 15 s7159 :=
  checked [⟨s7158,f7158⟩] seg7159 valid7159

theorem f7160 : RowForcing.Closed 15 s7160 :=
  checked [] seg7160 valid7160

theorem f7161 : RowForcing.Closed 15 s7161 :=
  checked [] seg7161 valid7161

theorem f7162 : RowForcing.Closed 15 s7162 :=
  checked [⟨s7161,f7161⟩] seg7162 valid7162

theorem f7163 : RowForcing.Closed 15 s7163 :=
  checked [⟨s7160,f7160⟩,⟨s7162,f7162⟩] seg7163 valid7163

theorem f7164 : RowForcing.Closed 15 s7164 :=
  checked [⟨s7160,f7160⟩,⟨s7163,f7163⟩] seg7164 valid7164

theorem f7165 : RowForcing.Closed 15 s7165 :=
  checked [⟨s7164,f7164⟩] seg7165 valid7165

theorem f7166 : RowForcing.Closed 15 s7166 :=
  checked [⟨s7165,f7165⟩] seg7166 valid7166

theorem f7167 : RowForcing.Closed 15 s7167 :=
  checked [] seg7167 valid7167

theorem f7168 : RowForcing.Closed 15 s7168 :=
  checked [⟨s7167,f7167⟩] seg7168 valid7168

theorem f7169 : RowForcing.Closed 15 s7169 :=
  checked [⟨s7168,f7168⟩] seg7169 valid7169

theorem f7170 : RowForcing.Closed 15 s7170 :=
  checked [⟨s7169,f7169⟩] seg7170 valid7170

theorem f7171 : RowForcing.Closed 15 s7171 :=
  checked [] seg7171 valid7171

theorem f7172 : RowForcing.Closed 15 s7172 :=
  checked [⟨s7170,f7170⟩] seg7172 valid7172

theorem f7173 : RowForcing.Closed 15 s7173 :=
  checked [⟨s7171,f7171⟩,⟨s7172,f7172⟩] seg7173 valid7173

theorem f7174 : RowForcing.Closed 15 s7174 :=
  checked [⟨s7171,f7171⟩,⟨s7173,f7173⟩] seg7174 valid7174

theorem f7175 : RowForcing.Closed 15 s7175 :=
  checked [⟨s7166,f7166⟩,⟨s7170,f7170⟩,⟨s7174,f7174⟩] seg7175 valid7175

theorem f7176 : RowForcing.Closed 15 s7176 :=
  checked [⟨s7166,f7166⟩,⟨s7175,f7175⟩] seg7176 valid7176

theorem f7177 : RowForcing.Closed 15 s7177 :=
  checked [⟨s7159,f7159⟩,⟨s7176,f7176⟩] seg7177 valid7177

theorem f7178 : RowForcing.Closed 15 s7178 :=
  checked [] seg7178 valid7178

theorem f7179 : RowForcing.Closed 15 s7179 :=
  checked [] seg7179 valid7179

theorem f7180 : RowForcing.Closed 15 s7180 :=
  checked [⟨s7179,f7179⟩] seg7180 valid7180

theorem f7181 : RowForcing.Closed 15 s7181 :=
  checked [⟨s7179,f7179⟩,⟨s7180,f7180⟩] seg7181 valid7181

theorem f7182 : RowForcing.Closed 15 s7182 :=
  checked [⟨s7181,f7181⟩] seg7182 valid7182

theorem f7183 : RowForcing.Closed 15 s7183 :=
  checked [⟨s7182,f7182⟩] seg7183 valid7183

theorem f7184 : RowForcing.Closed 15 s7184 :=
  checked [] seg7184 valid7184

theorem f7185 : RowForcing.Closed 15 s7185 :=
  checked [⟨s7184,f7184⟩] seg7185 valid7185

theorem f7186 : RowForcing.Closed 15 s7186 :=
  checked [⟨s7185,f7185⟩] seg7186 valid7186

theorem f7187 : RowForcing.Closed 15 s7187 :=
  checked [⟨s7186,f7186⟩] seg7187 valid7187

theorem f7188 : RowForcing.Closed 15 s7188 :=
  checked [] seg7188 valid7188

theorem f7189 : RowForcing.Closed 15 s7189 :=
  checked [⟨s7188,f7188⟩] seg7189 valid7189

theorem f7190 : RowForcing.Closed 15 s7190 :=
  checked [⟨s7183,f7183⟩,⟨s7187,f7187⟩,⟨s7189,f7189⟩] seg7190 valid7190

theorem f7191 : RowForcing.Closed 15 s7191 :=
  checked [⟨s7187,f7187⟩,⟨s7190,f7190⟩] seg7191 valid7191

theorem f7192 : RowForcing.Closed 15 s7192 :=
  checked [⟨s7183,f7183⟩,⟨s7191,f7191⟩] seg7192 valid7192

theorem f7193 : RowForcing.Closed 15 s7193 :=
  checked [⟨s7192,f7192⟩] seg7193 valid7193

theorem f7194 : RowForcing.Closed 15 s7194 :=
  checked [⟨s7193,f7193⟩] seg7194 valid7194

theorem f7195 : RowForcing.Closed 15 s7195 :=
  checked [] seg7195 valid7195

theorem f7196 : RowForcing.Closed 15 s7196 :=
  checked [⟨s7195,f7195⟩] seg7196 valid7196

theorem f7197 : RowForcing.Closed 15 s7197 :=
  checked [⟨s7196,f7196⟩] seg7197 valid7197

theorem f7198 : RowForcing.Closed 15 s7198 :=
  checked [⟨s7197,f7197⟩] seg7198 valid7198

theorem f7199 : RowForcing.Closed 15 s7199 :=
  checked [] seg7199 valid7199

theorem f7200 : RowForcing.Closed 15 s7200 :=
  checked [⟨s7199,f7199⟩] seg7200 valid7200

theorem f7201 : RowForcing.Closed 15 s7201 :=
  checked [⟨s7194,f7194⟩,⟨s7198,f7198⟩,⟨s7200,f7200⟩] seg7201 valid7201

theorem f7202 : RowForcing.Closed 15 s7202 :=
  checked [⟨s7194,f7194⟩,⟨s7198,f7198⟩,⟨s7201,f7201⟩] seg7202 valid7202

theorem f7203 : RowForcing.Closed 15 s7203 :=
  checked [⟨s7198,f7198⟩,⟨s7202,f7202⟩] seg7203 valid7203

theorem f7204 : RowForcing.Closed 15 s7204 :=
  checked [⟨s7198,f7198⟩,⟨s7203,f7203⟩] seg7204 valid7204

theorem f7205 : RowForcing.Closed 15 s7205 :=
  checked [⟨s7194,f7194⟩,⟨s7204,f7204⟩] seg7205 valid7205

theorem f7206 : RowForcing.Closed 15 s7206 :=
  checked [⟨s7194,f7194⟩,⟨s7205,f7205⟩] seg7206 valid7206

theorem f7207 : RowForcing.Closed 15 s7207 :=
  checked [⟨s7178,f7178⟩,⟨s7206,f7206⟩] seg7207 valid7207

theorem f7208 : RowForcing.Closed 15 s7208 :=
  checked [⟨s7207,f7207⟩] seg7208 valid7208

theorem f7209 : RowForcing.Closed 15 s7209 :=
  checked [⟨s7208,f7208⟩] seg7209 valid7209

theorem f7210 : RowForcing.Closed 15 s7210 :=
  checked [] seg7210 valid7210

theorem f7211 : RowForcing.Closed 15 s7211 :=
  checked [⟨s7210,f7210⟩] seg7211 valid7211

theorem f7212 : RowForcing.Closed 15 s7212 :=
  checked [⟨s7211,f7211⟩] seg7212 valid7212

theorem f7213 : RowForcing.Closed 15 s7213 :=
  checked [⟨s7212,f7212⟩] seg7213 valid7213

theorem f7214 : RowForcing.Closed 15 s7214 :=
  checked [] seg7214 valid7214

end ErdosGyarfas.Rows.K15
