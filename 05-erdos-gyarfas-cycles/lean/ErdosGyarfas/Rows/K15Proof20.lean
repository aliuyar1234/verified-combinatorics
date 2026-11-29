import ErdosGyarfas.Rows.K15Data20
import ErdosGyarfas.Rows.K15Proof19

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f4052 : RowForcing.Closed 15 s4052 :=
  checked [] seg4052 valid4052

theorem f4053 : RowForcing.Closed 15 s4053 :=
  checked [⟨s4052,f4052⟩] seg4053 valid4053

theorem f4054 : RowForcing.Closed 15 s4054 :=
  checked [⟨s4053,f4053⟩] seg4054 valid4054

theorem f4055 : RowForcing.Closed 15 s4055 :=
  checked [⟨s4054,f4054⟩] seg4055 valid4055

theorem f4056 : RowForcing.Closed 15 s4056 :=
  checked [] seg4056 valid4056

theorem f4057 : RowForcing.Closed 15 s4057 :=
  checked [⟨s4056,f4056⟩] seg4057 valid4057

theorem f4058 : RowForcing.Closed 15 s4058 :=
  checked [⟨s4055,f4055⟩,⟨s4057,f4057⟩] seg4058 valid4058

theorem f4059 : RowForcing.Closed 15 s4059 :=
  checked [⟨s4051,f4051⟩,⟨s4055,f4055⟩,⟨s4058,f4058⟩] seg4059 valid4059

theorem f4060 : RowForcing.Closed 15 s4060 :=
  checked [⟨s4055,f4055⟩,⟨s4059,f4059⟩] seg4060 valid4060

theorem f4061 : RowForcing.Closed 15 s4061 :=
  checked [⟨s4055,f4055⟩,⟨s4060,f4060⟩] seg4061 valid4061

theorem f4062 : RowForcing.Closed 15 s4062 :=
  checked [⟨s4037,f4037⟩,⟨s4061,f4061⟩] seg4062 valid4062

theorem f4063 : RowForcing.Closed 15 s4063 :=
  checked [⟨s4051,f4051⟩,⟨s4062,f4062⟩] seg4063 valid4063

theorem f4064 : RowForcing.Closed 15 s4064 :=
  checked [⟨s4051,f4051⟩,⟨s4063,f4063⟩] seg4064 valid4064

theorem f4065 : RowForcing.Closed 15 s4065 :=
  checked [⟨s4064,f4064⟩] seg4065 valid4065

theorem f4066 : RowForcing.Closed 15 s4066 :=
  checked [⟨s4042,f4042⟩,⟨s4065,f4065⟩] seg4066 valid4066

theorem f4067 : RowForcing.Closed 15 s4067 :=
  checked [⟨s4066,f4066⟩] seg4067 valid4067

theorem f4068 : RowForcing.Closed 15 s4068 :=
  checked [⟨s4037,f4037⟩,⟨s4067,f4067⟩] seg4068 valid4068

theorem f4069 : RowForcing.Closed 15 s4069 :=
  checked [⟨s4068,f4068⟩] seg4069 valid4069

theorem f4070 : RowForcing.Closed 15 s4070 :=
  checked [] seg4070 valid4070

theorem f4071 : RowForcing.Closed 15 s4071 :=
  checked [⟨s4070,f4070⟩] seg4071 valid4071

theorem f4072 : RowForcing.Closed 15 s4072 :=
  checked [] seg4072 valid4072

theorem f4073 : RowForcing.Closed 15 s4073 :=
  checked [] seg4073 valid4073

theorem f4074 : RowForcing.Closed 15 s4074 :=
  checked [⟨s4029,f4029⟩,⟨s4072,f4072⟩,⟨s4073,f4073⟩] seg4074 valid4074

theorem f4075 : RowForcing.Closed 15 s4075 :=
  checked [⟨s4029,f4029⟩] seg4075 valid4075

theorem f4076 : RowForcing.Closed 15 s4076 :=
  checked [⟨s4029,f4029⟩,⟨s4074,f4074⟩,⟨s4071,f4071⟩,⟨s4075,f4075⟩] seg4076 valid4076

theorem f4077 : RowForcing.Closed 15 s4077 :=
  checked [] seg4077 valid4077

theorem f4078 : RowForcing.Closed 15 s4078 :=
  checked [] seg4078 valid4078

theorem f4079 : RowForcing.Closed 15 s4079 :=
  checked [⟨s3924,f3924⟩,⟨s4077,f4077⟩,⟨s4078,f4078⟩] seg4079 valid4079

theorem f4080 : RowForcing.Closed 15 s4080 :=
  checked [] seg4080 valid4080

theorem f4081 : RowForcing.Closed 15 s4081 :=
  checked [⟨s4080,f4080⟩] seg4081 valid4081

theorem f4082 : RowForcing.Closed 15 s4082 :=
  checked [] seg4082 valid4082

theorem f4083 : RowForcing.Closed 15 s4083 :=
  checked [⟨s4082,f4082⟩] seg4083 valid4083

theorem f4084 : RowForcing.Closed 15 s4084 :=
  checked [⟨s4071,f4071⟩,⟨s4076,f4076⟩,⟨s4079,f4079⟩,⟨s4081,f4081⟩,⟨s4083,f4083⟩] seg4084 valid4084

theorem f4085 : RowForcing.Closed 15 s4085 :=
  checked [⟨s4020,f4020⟩,⟨s4029,f4029⟩,⟨s4031,f4031⟩,⟨s4036,f4036⟩,⟨s4069,f4069⟩,⟨s4008,f4008⟩,⟨s4084,f4084⟩] seg4085 valid4085

theorem f4086 : RowForcing.Closed 15 s4086 :=
  checked [⟨s4008,f4008⟩,⟨s4014,f4014⟩,⟨s4018,f4018⟩,⟨s4085,f4085⟩] seg4086 valid4086

theorem f4087 : RowForcing.Closed 15 s4087 :=
  checked [⟨s3868,f3868⟩] seg4087 valid4087

theorem f4088 : RowForcing.Closed 15 s4088 :=
  checked [] seg4088 valid4088

theorem f4089 : RowForcing.Closed 15 s4089 :=
  checked [] seg4089 valid4089

theorem f4090 : RowForcing.Closed 15 s4090 :=
  checked [⟨s4087,f4087⟩,⟨s4088,f4088⟩,⟨s3868,f3868⟩,⟨s4089,f4089⟩] seg4090 valid4090

theorem f4091 : RowForcing.Closed 15 s4091 :=
  checked [] seg4091 valid4091

theorem f4092 : RowForcing.Closed 15 s4092 :=
  checked [] seg4092 valid4092

theorem f4093 : RowForcing.Closed 15 s4093 :=
  checked [⟨s4092,f4092⟩] seg4093 valid4093

theorem f4094 : RowForcing.Closed 15 s4094 :=
  checked [] seg4094 valid4094

theorem f4095 : RowForcing.Closed 15 s4095 :=
  checked [⟨s4094,f4094⟩] seg4095 valid4095

theorem f4096 : RowForcing.Closed 15 s4096 :=
  checked [⟨s4095,f4095⟩] seg4096 valid4096

theorem f4097 : RowForcing.Closed 15 s4097 :=
  checked [⟨s4096,f4096⟩] seg4097 valid4097

theorem f4098 : RowForcing.Closed 15 s4098 :=
  checked [] seg4098 valid4098

theorem f4099 : RowForcing.Closed 15 s4099 :=
  checked [⟨s4098,f4098⟩] seg4099 valid4099

theorem f4100 : RowForcing.Closed 15 s4100 :=
  checked [⟨s4099,f4099⟩] seg4100 valid4100

theorem f4101 : RowForcing.Closed 15 s4101 :=
  checked [⟨s4100,f4100⟩] seg4101 valid4101

theorem f4102 : RowForcing.Closed 15 s4102 :=
  checked [] seg4102 valid4102

theorem f4103 : RowForcing.Closed 15 s4103 :=
  checked [⟨s4102,f4102⟩] seg4103 valid4103

theorem f4104 : RowForcing.Closed 15 s4104 :=
  checked [⟨s4103,f4103⟩] seg4104 valid4104

theorem f4105 : RowForcing.Closed 15 s4105 :=
  checked [] seg4105 valid4105

theorem f4106 : RowForcing.Closed 15 s4106 :=
  checked [] seg4106 valid4106

theorem f4107 : RowForcing.Closed 15 s4107 :=
  checked [⟨s4105,f4105⟩,⟨s4106,f4106⟩] seg4107 valid4107

theorem f4108 : RowForcing.Closed 15 s4108 :=
  checked [⟨s4104,f4104⟩,⟨s4107,f4107⟩] seg4108 valid4108

theorem f4109 : RowForcing.Closed 15 s4109 :=
  checked [⟨s4091,f4091⟩,⟨s4108,f4108⟩] seg4109 valid4109

theorem f4110 : RowForcing.Closed 15 s4110 :=
  checked [] seg4110 valid4110

theorem f4111 : RowForcing.Closed 15 s4111 :=
  checked [⟨s4110,f4110⟩] seg4111 valid4111

theorem f4112 : RowForcing.Closed 15 s4112 :=
  checked [] seg4112 valid4112

theorem f4113 : RowForcing.Closed 15 s4113 :=
  checked [⟨s4112,f4112⟩] seg4113 valid4113

theorem f4114 : RowForcing.Closed 15 s4114 :=
  checked [⟨s4109,f4109⟩,⟨s4113,f4113⟩] seg4114 valid4114

theorem f4115 : RowForcing.Closed 15 s4115 :=
  checked [] seg4115 valid4115

theorem f4116 : RowForcing.Closed 15 s4116 :=
  checked [⟨s4115,f4115⟩] seg4116 valid4116

theorem f4117 : RowForcing.Closed 15 s4117 :=
  checked [] seg4117 valid4117

theorem f4118 : RowForcing.Closed 15 s4118 :=
  checked [⟨s4116,f4116⟩,⟨s4117,f4117⟩] seg4118 valid4118

theorem f4119 : RowForcing.Closed 15 s4119 :=
  checked [⟨s4109,f4109⟩,⟨s4118,f4118⟩] seg4119 valid4119

theorem f4120 : RowForcing.Closed 15 s4120 :=
  checked [⟨s4119,f4119⟩] seg4120 valid4120

theorem f4121 : RowForcing.Closed 15 s4121 :=
  checked [] seg4121 valid4121

theorem f4122 : RowForcing.Closed 15 s4122 :=
  checked [⟨s4121,f4121⟩] seg4122 valid4122

theorem f4123 : RowForcing.Closed 15 s4123 :=
  checked [⟨s4122,f4122⟩] seg4123 valid4123

theorem f4124 : RowForcing.Closed 15 s4124 :=
  checked [] seg4124 valid4124

theorem f4125 : RowForcing.Closed 15 s4125 :=
  checked [⟨s4123,f4123⟩,⟨s4124,f4124⟩] seg4125 valid4125

theorem f4126 : RowForcing.Closed 15 s4126 :=
  checked [⟨s4125,f4125⟩] seg4126 valid4126

theorem f4127 : RowForcing.Closed 15 s4127 :=
  checked [⟨s4123,f4123⟩,⟨s4126,f4126⟩] seg4127 valid4127

theorem f4128 : RowForcing.Closed 15 s4128 :=
  checked [] seg4128 valid4128

theorem f4129 : RowForcing.Closed 15 s4129 :=
  checked [⟨s4128,f4128⟩] seg4129 valid4129

theorem f4130 : RowForcing.Closed 15 s4130 :=
  checked [⟨s4129,f4129⟩] seg4130 valid4130

theorem f4131 : RowForcing.Closed 15 s4131 :=
  checked [⟨s4127,f4127⟩,⟨s4130,f4130⟩] seg4131 valid4131

theorem f4132 : RowForcing.Closed 15 s4132 :=
  checked [] seg4132 valid4132

theorem f4133 : RowForcing.Closed 15 s4133 :=
  checked [⟨s4131,f4131⟩,⟨s4132,f4132⟩] seg4133 valid4133

theorem f4134 : RowForcing.Closed 15 s4134 :=
  checked [⟨s4131,f4131⟩,⟨s4127,f4127⟩,⟨s4132,f4132⟩,⟨s4133,f4133⟩] seg4134 valid4134

theorem f4135 : RowForcing.Closed 15 s4135 :=
  checked [⟨s4131,f4131⟩,⟨s4127,f4127⟩,⟨s4134,f4134⟩] seg4135 valid4135

theorem f4136 : RowForcing.Closed 15 s4136 :=
  checked [⟨s4114,f4114⟩,⟨s4127,f4127⟩,⟨s4131,f4131⟩,⟨s4135,f4135⟩] seg4136 valid4136

theorem f4137 : RowForcing.Closed 15 s4137 :=
  checked [⟨s4093,f4093⟩,⟨s4097,f4097⟩,⟨s4101,f4101⟩,⟨s4109,f4109⟩,⟨s4111,f4111⟩,⟨s4114,f4114⟩,⟨s4120,f4120⟩,⟨s4136,f4136⟩] seg4137 valid4137

theorem f4138 : RowForcing.Closed 15 s4138 :=
  checked [⟨s4093,f4093⟩,⟨s4097,f4097⟩,⟨s4101,f4101⟩,⟨s4109,f4109⟩,⟨s4111,f4111⟩,⟨s4114,f4114⟩,⟨s4120,f4120⟩,⟨s4137,f4137⟩] seg4138 valid4138

theorem f4139 : RowForcing.Closed 15 s4139 :=
  checked [] seg4139 valid4139

theorem f4140 : RowForcing.Closed 15 s4140 :=
  checked [⟨s4139,f4139⟩] seg4140 valid4140

theorem f4141 : RowForcing.Closed 15 s4141 :=
  checked [] seg4141 valid4141

theorem f4142 : RowForcing.Closed 15 s4142 :=
  checked [] seg4142 valid4142

theorem f4143 : RowForcing.Closed 15 s4143 :=
  checked [⟨s4142,f4142⟩] seg4143 valid4143

theorem f4144 : RowForcing.Closed 15 s4144 :=
  checked [⟨s4143,f4143⟩] seg4144 valid4144

theorem f4145 : RowForcing.Closed 15 s4145 :=
  checked [⟨s4144,f4144⟩] seg4145 valid4145

theorem f4146 : RowForcing.Closed 15 s4146 :=
  checked [] seg4146 valid4146

theorem f4147 : RowForcing.Closed 15 s4147 :=
  checked [⟨s4146,f4146⟩] seg4147 valid4147

theorem f4148 : RowForcing.Closed 15 s4148 :=
  checked [⟨s4146,f4146⟩,⟨s4147,f4147⟩] seg4148 valid4148

theorem f4149 : RowForcing.Closed 15 s4149 :=
  checked [⟨s4141,f4141⟩,⟨s4145,f4145⟩,⟨s4148,f4148⟩] seg4149 valid4149

theorem f4150 : RowForcing.Closed 15 s4150 :=
  checked [⟨s4091,f4091⟩,⟨s4138,f4138⟩,⟨s4140,f4140⟩,⟨s4149,f4149⟩] seg4150 valid4150

theorem f4151 : RowForcing.Closed 15 s4151 :=
  checked [] seg4151 valid4151

theorem f4152 : RowForcing.Closed 15 s4152 :=
  checked [] seg4152 valid4152

theorem f4153 : RowForcing.Closed 15 s4153 :=
  checked [⟨s4152,f4152⟩] seg4153 valid4153

theorem f4154 : RowForcing.Closed 15 s4154 :=
  checked [⟨s4153,f4153⟩] seg4154 valid4154

theorem f4155 : RowForcing.Closed 15 s4155 :=
  checked [] seg4155 valid4155

theorem f4156 : RowForcing.Closed 15 s4156 :=
  checked [⟨s4155,f4155⟩] seg4156 valid4156

theorem f4157 : RowForcing.Closed 15 s4157 :=
  checked [⟨s4154,f4154⟩,⟨s4156,f4156⟩] seg4157 valid4157

theorem f4158 : RowForcing.Closed 15 s4158 :=
  checked [⟨s4157,f4157⟩] seg4158 valid4158

theorem f4159 : RowForcing.Closed 15 s4159 :=
  checked [⟨s4158,f4158⟩] seg4159 valid4159

theorem f4160 : RowForcing.Closed 15 s4160 :=
  checked [⟨s4159,f4159⟩] seg4160 valid4160

theorem f4161 : RowForcing.Closed 15 s4161 :=
  checked [] seg4161 valid4161

theorem f4162 : RowForcing.Closed 15 s4162 :=
  checked [] seg4162 valid4162

theorem f4163 : RowForcing.Closed 15 s4163 :=
  checked [] seg4163 valid4163

theorem f4164 : RowForcing.Closed 15 s4164 :=
  checked [] seg4164 valid4164

theorem f4165 : RowForcing.Closed 15 s4165 :=
  checked [⟨s4162,f4162⟩,⟨s4163,f4163⟩,⟨s4164,f4164⟩] seg4165 valid4165

theorem f4166 : RowForcing.Closed 15 s4166 :=
  checked [⟨s4165,f4165⟩] seg4166 valid4166

theorem f4167 : RowForcing.Closed 15 s4167 :=
  checked [⟨s4166,f4166⟩] seg4167 valid4167

theorem f4168 : RowForcing.Closed 15 s4168 :=
  checked [] seg4168 valid4168

theorem f4169 : RowForcing.Closed 15 s4169 :=
  checked [] seg4169 valid4169

theorem f4170 : RowForcing.Closed 15 s4170 :=
  checked [⟨s4169,f4169⟩] seg4170 valid4170

theorem f4171 : RowForcing.Closed 15 s4171 :=
  checked [] seg4171 valid4171

theorem f4172 : RowForcing.Closed 15 s4172 :=
  checked [⟨s4170,f4170⟩] seg4172 valid4172

theorem f4173 : RowForcing.Closed 15 s4173 :=
  checked [⟨s4171,f4171⟩,⟨s4172,f4172⟩,⟨s4170,f4170⟩] seg4173 valid4173

theorem f4174 : RowForcing.Closed 15 s4174 :=
  checked [⟨s4167,f4167⟩,⟨s4168,f4168⟩,⟨s4170,f4170⟩,⟨s4173,f4173⟩] seg4174 valid4174

theorem f4175 : RowForcing.Closed 15 s4175 :=
  checked [⟨s4167,f4167⟩,⟨s4168,f4168⟩,⟨s4174,f4174⟩] seg4175 valid4175

theorem f4176 : RowForcing.Closed 15 s4176 :=
  checked [⟨s4161,f4161⟩,⟨s4175,f4175⟩] seg4176 valid4176

theorem f4177 : RowForcing.Closed 15 s4177 :=
  checked [⟨s4151,f4151⟩,⟨s4160,f4160⟩,⟨s4176,f4176⟩] seg4177 valid4177

theorem f4178 : RowForcing.Closed 15 s4178 :=
  checked [⟨s3336,f3336⟩] seg4178 valid4178

theorem f4179 : RowForcing.Closed 15 s4179 :=
  checked [⟨s4178,f4178⟩] seg4179 valid4179

theorem f4180 : RowForcing.Closed 15 s4180 :=
  checked [⟨s4179,f4179⟩] seg4180 valid4180

theorem f4181 : RowForcing.Closed 15 s4181 :=
  checked [⟨s4180,f4180⟩] seg4181 valid4181

theorem f4182 : RowForcing.Closed 15 s4182 :=
  checked [⟨s4181,f4181⟩] seg4182 valid4182

theorem f4183 : RowForcing.Closed 15 s4183 :=
  checked [⟨s4182,f4182⟩] seg4183 valid4183

theorem f4184 : RowForcing.Closed 15 s4184 :=
  checked [⟨s4183,f4183⟩] seg4184 valid4184

theorem f4185 : RowForcing.Closed 15 s4185 :=
  checked [] seg4185 valid4185

theorem f4186 : RowForcing.Closed 15 s4186 :=
  checked [⟨s4185,f4185⟩] seg4186 valid4186

theorem f4187 : RowForcing.Closed 15 s4187 :=
  checked [⟨s4186,f4186⟩] seg4187 valid4187

theorem f4188 : RowForcing.Closed 15 s4188 :=
  checked [] seg4188 valid4188

theorem f4189 : RowForcing.Closed 15 s4189 :=
  checked [⟨s4188,f4188⟩] seg4189 valid4189

theorem f4190 : RowForcing.Closed 15 s4190 :=
  checked [] seg4190 valid4190

theorem f4191 : RowForcing.Closed 15 s4191 :=
  checked [⟨s4190,f4190⟩] seg4191 valid4191

theorem f4192 : RowForcing.Closed 15 s4192 :=
  checked [⟨s4189,f4189⟩,⟨s4191,f4191⟩] seg4192 valid4192

theorem f4193 : RowForcing.Closed 15 s4193 :=
  checked [⟨s4186,f4186⟩,⟨s4187,f4187⟩,⟨s4192,f4192⟩] seg4193 valid4193

theorem f4194 : RowForcing.Closed 15 s4194 :=
  checked [⟨s4193,f4193⟩] seg4194 valid4194

theorem f4195 : RowForcing.Closed 15 s4195 :=
  checked [] seg4195 valid4195

theorem f4196 : RowForcing.Closed 15 s4196 :=
  checked [⟨s4195,f4195⟩] seg4196 valid4196

theorem f4197 : RowForcing.Closed 15 s4197 :=
  checked [⟨s4196,f4196⟩] seg4197 valid4197

theorem f4198 : RowForcing.Closed 15 s4198 :=
  checked [] seg4198 valid4198

theorem f4199 : RowForcing.Closed 15 s4199 :=
  checked [] seg4199 valid4199

theorem f4200 : RowForcing.Closed 15 s4200 :=
  checked [⟨s4198,f4198⟩,⟨s4199,f4199⟩] seg4200 valid4200

theorem f4201 : RowForcing.Closed 15 s4201 :=
  checked [⟨s4197,f4197⟩,⟨s4200,f4200⟩] seg4201 valid4201

theorem f4202 : RowForcing.Closed 15 s4202 :=
  checked [⟨s4201,f4201⟩] seg4202 valid4202

theorem f4203 : RowForcing.Closed 15 s4203 :=
  checked [] seg4203 valid4203

theorem f4204 : RowForcing.Closed 15 s4204 :=
  checked [] seg4204 valid4204

theorem f4205 : RowForcing.Closed 15 s4205 :=
  checked [] seg4205 valid4205

theorem f4206 : RowForcing.Closed 15 s4206 :=
  checked [⟨s4205,f4205⟩] seg4206 valid4206

theorem f4207 : RowForcing.Closed 15 s4207 :=
  checked [⟨s4206,f4206⟩] seg4207 valid4207

theorem f4208 : RowForcing.Closed 15 s4208 :=
  checked [⟨s4203,f4203⟩,⟨s4204,f4204⟩,⟨s4206,f4206⟩,⟨s3949,f3949⟩,⟨s4207,f4207⟩] seg4208 valid4208

theorem f4209 : RowForcing.Closed 15 s4209 :=
  checked [⟨s4177,f4177⟩,⟨s4184,f4184⟩,⟨s4194,f4194⟩,⟨s4202,f4202⟩,⟨s4208,f4208⟩] seg4209 valid4209

theorem f4210 : RowForcing.Closed 15 s4210 :=
  checked [⟨s4209,f4209⟩] seg4210 valid4210

theorem f4211 : RowForcing.Closed 15 s4211 :=
  checked [] seg4211 valid4211

theorem f4212 : RowForcing.Closed 15 s4212 :=
  checked [⟨s4211,f4211⟩] seg4212 valid4212

theorem f4213 : RowForcing.Closed 15 s4213 :=
  checked [⟨s4209,f4209⟩,⟨s4212,f4212⟩] seg4213 valid4213

theorem f4214 : RowForcing.Closed 15 s4214 :=
  checked [⟨s4213,f4213⟩] seg4214 valid4214

theorem f4215 : RowForcing.Closed 15 s4215 :=
  checked [⟨s4213,f4213⟩,⟨s4214,f4214⟩,⟨s4209,f4209⟩] seg4215 valid4215

theorem f4216 : RowForcing.Closed 15 s4216 :=
  checked [⟨s4210,f4210⟩,⟨s4215,f4215⟩] seg4216 valid4216

theorem f4217 : RowForcing.Closed 15 s4217 :=
  checked [⟨s4216,f4216⟩] seg4217 valid4217

theorem f4218 : RowForcing.Closed 15 s4218 :=
  checked [] seg4218 valid4218

theorem f4219 : RowForcing.Closed 15 s4219 :=
  checked [⟨s4218,f4218⟩] seg4219 valid4219

theorem f4220 : RowForcing.Closed 15 s4220 :=
  checked [⟨s4219,f4219⟩] seg4220 valid4220

theorem f4221 : RowForcing.Closed 15 s4221 :=
  checked [] seg4221 valid4221

theorem f4222 : RowForcing.Closed 15 s4222 :=
  checked [⟨s4221,f4221⟩] seg4222 valid4222

theorem f4223 : RowForcing.Closed 15 s4223 :=
  checked [⟨s4222,f4222⟩] seg4223 valid4223

theorem f4224 : RowForcing.Closed 15 s4224 :=
  checked [⟨s4223,f4223⟩] seg4224 valid4224

theorem f4225 : RowForcing.Closed 15 s4225 :=
  checked [⟨s4224,f4224⟩] seg4225 valid4225

theorem f4226 : RowForcing.Closed 15 s4226 :=
  checked [] seg4226 valid4226

theorem f4227 : RowForcing.Closed 15 s4227 :=
  checked [⟨s4226,f4226⟩] seg4227 valid4227

theorem f4228 : RowForcing.Closed 15 s4228 :=
  checked [⟨s4227,f4227⟩] seg4228 valid4228

theorem f4229 : RowForcing.Closed 15 s4229 :=
  checked [⟨s4225,f4225⟩,⟨s4228,f4228⟩] seg4229 valid4229

theorem f4230 : RowForcing.Closed 15 s4230 :=
  checked [⟨s4220,f4220⟩,⟨s4229,f4229⟩] seg4230 valid4230

theorem f4231 : RowForcing.Closed 15 s4231 :=
  checked [⟨s4230,f4230⟩] seg4231 valid4231

theorem f4232 : RowForcing.Closed 15 s4232 :=
  checked [] seg4232 valid4232

theorem f4233 : RowForcing.Closed 15 s4233 :=
  checked [⟨s4231,f4231⟩,⟨s4232,f4232⟩] seg4233 valid4233

theorem f4234 : RowForcing.Closed 15 s4234 :=
  checked [⟨s4231,f4231⟩,⟨s4233,f4233⟩,⟨s4209,f4209⟩] seg4234 valid4234

theorem f4235 : RowForcing.Closed 15 s4235 :=
  checked [⟨s4234,f4234⟩] seg4235 valid4235

theorem f4236 : RowForcing.Closed 15 s4236 :=
  checked [] seg4236 valid4236

theorem f4237 : RowForcing.Closed 15 s4237 :=
  checked [] seg4237 valid4237

theorem f4238 : RowForcing.Closed 15 s4238 :=
  checked [⟨s4237,f4237⟩] seg4238 valid4238

theorem f4239 : RowForcing.Closed 15 s4239 :=
  checked [⟨s4238,f4238⟩] seg4239 valid4239

theorem f4240 : RowForcing.Closed 15 s4240 :=
  checked [⟨s4239,f4239⟩] seg4240 valid4240

theorem f4241 : RowForcing.Closed 15 s4241 :=
  checked [⟨s4239,f4239⟩,⟨s4240,f4240⟩,⟨s4236,f4236⟩] seg4241 valid4241

theorem f4242 : RowForcing.Closed 15 s4242 :=
  checked [⟨s4236,f4236⟩,⟨s4241,f4241⟩] seg4242 valid4242

theorem f4243 : RowForcing.Closed 15 s4243 :=
  checked [] seg4243 valid4243

theorem f4244 : RowForcing.Closed 15 s4244 :=
  checked [⟨s4243,f4243⟩] seg4244 valid4244

theorem f4245 : RowForcing.Closed 15 s4245 :=
  checked [⟨s4244,f4244⟩] seg4245 valid4245

theorem f4246 : RowForcing.Closed 15 s4246 :=
  checked [⟨s4245,f4245⟩] seg4246 valid4246

theorem f4247 : RowForcing.Closed 15 s4247 :=
  checked [⟨s4209,f4209⟩,⟨s4246,f4246⟩] seg4247 valid4247

theorem f4248 : RowForcing.Closed 15 s4248 :=
  checked [⟨s4247,f4247⟩] seg4248 valid4248

theorem f4249 : RowForcing.Closed 15 s4249 :=
  checked [⟨s4248,f4248⟩] seg4249 valid4249

theorem f4250 : RowForcing.Closed 15 s4250 :=
  checked [⟨s4249,f4249⟩,⟨s4209,f4209⟩] seg4250 valid4250

theorem f4251 : RowForcing.Closed 15 s4251 :=
  checked [] seg4251 valid4251

theorem f4252 : RowForcing.Closed 15 s4252 :=
  checked [⟨s4251,f4251⟩] seg4252 valid4252

theorem f4253 : RowForcing.Closed 15 s4253 :=
  checked [⟨s4252,f4252⟩] seg4253 valid4253

theorem f4254 : RowForcing.Closed 15 s4254 :=
  checked [] seg4254 valid4254

theorem f4255 : RowForcing.Closed 15 s4255 :=
  checked [] seg4255 valid4255

theorem f4256 : RowForcing.Closed 15 s4256 :=
  checked [⟨s4255,f4255⟩] seg4256 valid4256

theorem f4257 : RowForcing.Closed 15 s4257 :=
  checked [⟨s4256,f4256⟩] seg4257 valid4257

theorem f4258 : RowForcing.Closed 15 s4258 :=
  checked [] seg4258 valid4258

theorem f4259 : RowForcing.Closed 15 s4259 :=
  checked [⟨s4258,f4258⟩] seg4259 valid4259

theorem f4260 : RowForcing.Closed 15 s4260 :=
  checked [⟨s4257,f4257⟩,⟨s4254,f4254⟩,⟨s4259,f4259⟩] seg4260 valid4260

theorem f4261 : RowForcing.Closed 15 s4261 :=
  checked [⟨s4254,f4254⟩,⟨s4260,f4260⟩] seg4261 valid4261

theorem f4262 : RowForcing.Closed 15 s4262 :=
  checked [⟨s4261,f4261⟩] seg4262 valid4262

theorem f4263 : RowForcing.Closed 15 s4263 :=
  checked [] seg4263 valid4263

theorem f4264 : RowForcing.Closed 15 s4264 :=
  checked [⟨s4262,f4262⟩,⟨s4263,f4263⟩] seg4264 valid4264

theorem f4265 : RowForcing.Closed 15 s4265 :=
  checked [⟨s4253,f4253⟩,⟨s4264,f4264⟩] seg4265 valid4265

theorem f4266 : RowForcing.Closed 15 s4266 :=
  checked [] seg4266 valid4266

theorem f4267 : RowForcing.Closed 15 s4267 :=
  checked [⟨s4266,f4266⟩] seg4267 valid4267

theorem f4268 : RowForcing.Closed 15 s4268 :=
  checked [⟨s4267,f4267⟩] seg4268 valid4268

theorem f4269 : RowForcing.Closed 15 s4269 :=
  checked [] seg4269 valid4269

theorem f4270 : RowForcing.Closed 15 s4270 :=
  checked [⟨s4269,f4269⟩] seg4270 valid4270

theorem f4271 : RowForcing.Closed 15 s4271 :=
  checked [⟨s4270,f4270⟩] seg4271 valid4271

theorem f4272 : RowForcing.Closed 15 s4272 :=
  checked [⟨s4271,f4271⟩] seg4272 valid4272

theorem f4273 : RowForcing.Closed 15 s4273 :=
  checked [⟨s4272,f4272⟩] seg4273 valid4273

theorem f4274 : RowForcing.Closed 15 s4274 :=
  checked [] seg4274 valid4274

theorem f4275 : RowForcing.Closed 15 s4275 :=
  checked [⟨s4274,f4274⟩] seg4275 valid4275

theorem f4276 : RowForcing.Closed 15 s4276 :=
  checked [⟨s4265,f4265⟩,⟨s4273,f4273⟩,⟨s4275,f4275⟩] seg4276 valid4276

theorem f4277 : RowForcing.Closed 15 s4277 :=
  checked [⟨s4276,f4276⟩] seg4277 valid4277

theorem f4278 : RowForcing.Closed 15 s4278 :=
  checked [⟨s4277,f4277⟩] seg4278 valid4278

theorem f4279 : RowForcing.Closed 15 s4279 :=
  checked [] seg4279 valid4279

theorem f4280 : RowForcing.Closed 15 s4280 :=
  checked [⟨s4279,f4279⟩] seg4280 valid4280

theorem f4281 : RowForcing.Closed 15 s4281 :=
  checked [⟨s4250,f4250⟩,⟨s4280,f4280⟩] seg4281 valid4281

theorem f4282 : RowForcing.Closed 15 s4282 :=
  checked [⟨s4250,f4250⟩,⟨s4281,f4281⟩] seg4282 valid4282

theorem f4283 : RowForcing.Closed 15 s4283 :=
  checked [] seg4283 valid4283

theorem f4284 : RowForcing.Closed 15 s4284 :=
  checked [⟨s4283,f4283⟩] seg4284 valid4284

theorem f4285 : RowForcing.Closed 15 s4285 :=
  checked [⟨s4284,f4284⟩] seg4285 valid4285

theorem f4286 : RowForcing.Closed 15 s4286 :=
  checked [⟨s4285,f4285⟩] seg4286 valid4286

theorem f4287 : RowForcing.Closed 15 s4287 :=
  checked [⟨s4286,f4286⟩] seg4287 valid4287

theorem f4288 : RowForcing.Closed 15 s4288 :=
  checked [] seg4288 valid4288

theorem f4289 : RowForcing.Closed 15 s4289 :=
  checked [⟨s4288,f4288⟩] seg4289 valid4289

theorem f4290 : RowForcing.Closed 15 s4290 :=
  checked [⟨s4265,f4265⟩,⟨s4287,f4287⟩,⟨s4289,f4289⟩] seg4290 valid4290

theorem f4291 : RowForcing.Closed 15 s4291 :=
  checked [⟨s4250,f4250⟩,⟨s4282,f4282⟩,⟨s4290,f4290⟩] seg4291 valid4291

theorem f4292 : RowForcing.Closed 15 s4292 :=
  checked [⟨s4250,f4250⟩,⟨s4282,f4282⟩,⟨s4291,f4291⟩] seg4292 valid4292

theorem f4293 : RowForcing.Closed 15 s4293 :=
  checked [⟨s4278,f4278⟩,⟨s4282,f4282⟩,⟨s4292,f4292⟩] seg4293 valid4293

theorem f4294 : RowForcing.Closed 15 s4294 :=
  checked [⟨s4278,f4278⟩,⟨s4293,f4293⟩] seg4294 valid4294

theorem f4295 : RowForcing.Closed 15 s4295 :=
  checked [⟨s4268,f4268⟩,⟨s4294,f4294⟩] seg4295 valid4295

theorem f4296 : RowForcing.Closed 15 s4296 :=
  checked [⟨s4265,f4265⟩] seg4296 valid4296

theorem f4297 : RowForcing.Closed 15 s4297 :=
  checked [⟨s4265,f4265⟩] seg4297 valid4297

theorem f4298 : RowForcing.Closed 15 s4298 :=
  checked [⟨s4296,f4296⟩,⟨s4297,f4297⟩] seg4298 valid4298

theorem f4299 : RowForcing.Closed 15 s4299 :=
  checked [] seg4299 valid4299

theorem f4300 : RowForcing.Closed 15 s4300 :=
  checked [⟨s4299,f4299⟩] seg4300 valid4300

theorem f4301 : RowForcing.Closed 15 s4301 :=
  checked [⟨s4295,f4295⟩,⟨s4300,f4300⟩] seg4301 valid4301

theorem f4302 : RowForcing.Closed 15 s4302 :=
  checked [] seg4302 valid4302

theorem f4303 : RowForcing.Closed 15 s4303 :=
  checked [] seg4303 valid4303

theorem f4304 : RowForcing.Closed 15 s4304 :=
  checked [⟨s4303,f4303⟩] seg4304 valid4304

theorem f4305 : RowForcing.Closed 15 s4305 :=
  checked [⟨s4304,f4304⟩] seg4305 valid4305

theorem f4306 : RowForcing.Closed 15 s4306 :=
  checked [⟨s4302,f4302⟩,⟨s4305,f4305⟩] seg4306 valid4306

theorem f4307 : RowForcing.Closed 15 s4307 :=
  checked [⟨s4302,f4302⟩,⟨s4306,f4306⟩] seg4307 valid4307

theorem f4308 : RowForcing.Closed 15 s4308 :=
  checked [⟨s4301,f4301⟩,⟨s4307,f4307⟩] seg4308 valid4308

theorem f4309 : RowForcing.Closed 15 s4309 :=
  checked [⟨s4265,f4265⟩,⟨s4295,f4295⟩,⟨s4298,f4298⟩,⟨s4308,f4308⟩,⟨s4209,f4209⟩] seg4309 valid4309

theorem f4310 : RowForcing.Closed 15 s4310 :=
  checked [⟨s4242,f4242⟩,⟨s4250,f4250⟩,⟨s4309,f4309⟩] seg4310 valid4310

theorem f4311 : RowForcing.Closed 15 s4311 :=
  checked [⟨s4217,f4217⟩,⟨s4235,f4235⟩,⟨s4310,f4310⟩] seg4311 valid4311

theorem f4312 : RowForcing.Closed 15 s4312 :=
  checked [] seg4312 valid4312

theorem f4313 : RowForcing.Closed 15 s4313 :=
  checked [⟨s4312,f4312⟩] seg4313 valid4313

theorem f4314 : RowForcing.Closed 15 s4314 :=
  checked [⟨s4313,f4313⟩] seg4314 valid4314

theorem f4315 : RowForcing.Closed 15 s4315 :=
  checked [⟨s4314,f4314⟩] seg4315 valid4315

theorem f4316 : RowForcing.Closed 15 s4316 :=
  checked [] seg4316 valid4316

theorem f4317 : RowForcing.Closed 15 s4317 :=
  checked [⟨s4316,f4316⟩] seg4317 valid4317

theorem f4318 : RowForcing.Closed 15 s4318 :=
  checked [⟨s4315,f4315⟩,⟨s4317,f4317⟩] seg4318 valid4318

theorem f4319 : RowForcing.Closed 15 s4319 :=
  checked [⟨s4315,f4315⟩,⟨s4318,f4318⟩] seg4319 valid4319

theorem f4320 : RowForcing.Closed 15 s4320 :=
  checked [⟨s4319,f4319⟩] seg4320 valid4320

theorem f4321 : RowForcing.Closed 15 s4321 :=
  checked [⟨s4320,f4320⟩] seg4321 valid4321

theorem f4322 : RowForcing.Closed 15 s4322 :=
  checked [] seg4322 valid4322

theorem f4323 : RowForcing.Closed 15 s4323 :=
  checked [⟨s4322,f4322⟩] seg4323 valid4323

theorem f4324 : RowForcing.Closed 15 s4324 :=
  checked [⟨s4323,f4323⟩] seg4324 valid4324

theorem f4325 : RowForcing.Closed 15 s4325 :=
  checked [] seg4325 valid4325

theorem f4326 : RowForcing.Closed 15 s4326 :=
  checked [⟨s4325,f4325⟩] seg4326 valid4326

theorem f4327 : RowForcing.Closed 15 s4327 :=
  checked [⟨s4321,f4321⟩,⟨s4324,f4324⟩,⟨s4326,f4326⟩] seg4327 valid4327

theorem f4328 : RowForcing.Closed 15 s4328 :=
  checked [] seg4328 valid4328

theorem f4329 : RowForcing.Closed 15 s4329 :=
  checked [⟨s4328,f4328⟩] seg4329 valid4329

theorem f4330 : RowForcing.Closed 15 s4330 :=
  checked [] seg4330 valid4330

theorem f4331 : RowForcing.Closed 15 s4331 :=
  checked [] seg4331 valid4331

theorem f4332 : RowForcing.Closed 15 s4332 :=
  checked [⟨s4330,f4330⟩,⟨s4331,f4331⟩] seg4332 valid4332

theorem f4333 : RowForcing.Closed 15 s4333 :=
  checked [⟨s4332,f4332⟩] seg4333 valid4333

theorem f4334 : RowForcing.Closed 15 s4334 :=
  checked [⟨s4333,f4333⟩] seg4334 valid4334

theorem f4335 : RowForcing.Closed 15 s4335 :=
  checked [] seg4335 valid4335

theorem f4336 : RowForcing.Closed 15 s4336 :=
  checked [⟨s4335,f4335⟩] seg4336 valid4336

theorem f4337 : RowForcing.Closed 15 s4337 :=
  checked [⟨s4336,f4336⟩] seg4337 valid4337

theorem f4338 : RowForcing.Closed 15 s4338 :=
  checked [⟨s4337,f4337⟩] seg4338 valid4338

theorem f4339 : RowForcing.Closed 15 s4339 :=
  checked [⟨s4338,f4338⟩] seg4339 valid4339

theorem f4340 : RowForcing.Closed 15 s4340 :=
  checked [] seg4340 valid4340

end ErdosGyarfas.Rows.K15
