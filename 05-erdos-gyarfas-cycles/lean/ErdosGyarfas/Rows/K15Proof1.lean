import ErdosGyarfas.Rows.K15Data1

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1 : RowForcing.Closed 15 s1 :=
  checked [] seg1 valid1

theorem f2 : RowForcing.Closed 15 s2 :=
  checked [⟨s1,f1⟩] seg2 valid2

theorem f3 : RowForcing.Closed 15 s3 :=
  checked [⟨s2,f2⟩] seg3 valid3

theorem f4 : RowForcing.Closed 15 s4 :=
  checked [] seg4 valid4

theorem f5 : RowForcing.Closed 15 s5 :=
  checked [⟨s4,f4⟩] seg5 valid5

theorem f6 : RowForcing.Closed 15 s6 :=
  checked [⟨s3,f3⟩,⟨s5,f5⟩] seg6 valid6

theorem f7 : RowForcing.Closed 15 s7 :=
  checked [⟨s6,f6⟩] seg7 valid7

theorem f8 : RowForcing.Closed 15 s8 :=
  checked [⟨s7,f7⟩] seg8 valid8

theorem f9 : RowForcing.Closed 15 s9 :=
  checked [⟨s8,f8⟩] seg9 valid9

theorem f10 : RowForcing.Closed 15 s10 :=
  checked [⟨s9,f9⟩] seg10 valid10

theorem f11 : RowForcing.Closed 15 s11 :=
  checked [⟨s10,f10⟩] seg11 valid11

theorem f12 : RowForcing.Closed 15 s12 :=
  checked [⟨s11,f11⟩] seg12 valid12

theorem f13 : RowForcing.Closed 15 s13 :=
  checked [⟨s12,f12⟩] seg13 valid13

theorem f14 : RowForcing.Closed 15 s14 :=
  checked [⟨s13,f13⟩] seg14 valid14

theorem f15 : RowForcing.Closed 15 s15 :=
  checked [] seg15 valid15

theorem f16 : RowForcing.Closed 15 s16 :=
  checked [⟨s15,f15⟩] seg16 valid16

theorem f17 : RowForcing.Closed 15 s17 :=
  checked [⟨s16,f16⟩] seg17 valid17

theorem f18 : RowForcing.Closed 15 s18 :=
  checked [] seg18 valid18

theorem f19 : RowForcing.Closed 15 s19 :=
  checked [⟨s18,f18⟩] seg19 valid19

theorem f20 : RowForcing.Closed 15 s20 :=
  checked [⟨s17,f17⟩,⟨s19,f19⟩] seg20 valid20

theorem f21 : RowForcing.Closed 15 s21 :=
  checked [⟨s20,f20⟩] seg21 valid21

theorem f22 : RowForcing.Closed 15 s22 :=
  checked [⟨s21,f21⟩] seg22 valid22

theorem f23 : RowForcing.Closed 15 s23 :=
  checked [⟨s22,f22⟩] seg23 valid23

theorem f24 : RowForcing.Closed 15 s24 :=
  checked [⟨s23,f23⟩] seg24 valid24

theorem f25 : RowForcing.Closed 15 s25 :=
  checked [] seg25 valid25

theorem f26 : RowForcing.Closed 15 s26 :=
  checked [⟨s25,f25⟩] seg26 valid26

theorem f27 : RowForcing.Closed 15 s27 :=
  checked [⟨s26,f26⟩] seg27 valid27

theorem f28 : RowForcing.Closed 15 s28 :=
  checked [] seg28 valid28

theorem f29 : RowForcing.Closed 15 s29 :=
  checked [⟨s28,f28⟩] seg29 valid29

theorem f30 : RowForcing.Closed 15 s30 :=
  checked [⟨s27,f27⟩,⟨s29,f29⟩] seg30 valid30

theorem f31 : RowForcing.Closed 15 s31 :=
  checked [⟨s30,f30⟩] seg31 valid31

theorem f32 : RowForcing.Closed 15 s32 :=
  checked [⟨s31,f31⟩,⟨s24,f24⟩] seg32 valid32

theorem f33 : RowForcing.Closed 15 s33 :=
  checked [⟨s32,f32⟩] seg33 valid33

theorem f34 : RowForcing.Closed 15 s34 :=
  checked [⟨s33,f33⟩] seg34 valid34

theorem f35 : RowForcing.Closed 15 s35 :=
  checked [⟨s34,f34⟩] seg35 valid35

theorem f36 : RowForcing.Closed 15 s36 :=
  checked [⟨s24,f24⟩,⟨s35,f35⟩] seg36 valid36

theorem f37 : RowForcing.Closed 15 s37 :=
  checked [⟨s36,f36⟩] seg37 valid37

theorem f38 : RowForcing.Closed 15 s38 :=
  checked [⟨s37,f37⟩] seg38 valid38

theorem f39 : RowForcing.Closed 15 s39 :=
  checked [⟨s38,f38⟩] seg39 valid39

theorem f40 : RowForcing.Closed 15 s40 :=
  checked [] seg40 valid40

theorem f41 : RowForcing.Closed 15 s41 :=
  checked [⟨s40,f40⟩] seg41 valid41

theorem f42 : RowForcing.Closed 15 s42 :=
  checked [⟨s41,f41⟩] seg42 valid42

theorem f43 : RowForcing.Closed 15 s43 :=
  checked [] seg43 valid43

theorem f44 : RowForcing.Closed 15 s44 :=
  checked [⟨s43,f43⟩] seg44 valid44

theorem f45 : RowForcing.Closed 15 s45 :=
  checked [⟨s42,f42⟩,⟨s44,f44⟩] seg45 valid45

theorem f46 : RowForcing.Closed 15 s46 :=
  checked [⟨s45,f45⟩] seg46 valid46

theorem f47 : RowForcing.Closed 15 s47 :=
  checked [⟨s46,f46⟩] seg47 valid47

theorem f48 : RowForcing.Closed 15 s48 :=
  checked [⟨s47,f47⟩] seg48 valid48

theorem f49 : RowForcing.Closed 15 s49 :=
  checked [⟨s48,f48⟩] seg49 valid49

theorem f50 : RowForcing.Closed 15 s50 :=
  checked [⟨s49,f49⟩] seg50 valid50

theorem f51 : RowForcing.Closed 15 s51 :=
  checked [⟨s24,f24⟩,⟨s50,f50⟩] seg51 valid51

theorem f52 : RowForcing.Closed 15 s52 :=
  checked [⟨s51,f51⟩] seg52 valid52

theorem f53 : RowForcing.Closed 15 s53 :=
  checked [⟨s52,f52⟩] seg53 valid53

theorem f54 : RowForcing.Closed 15 s54 :=
  checked [⟨s39,f39⟩] seg54 valid54

theorem f55 : RowForcing.Closed 15 s55 :=
  checked [⟨s24,f24⟩] seg55 valid55

theorem f56 : RowForcing.Closed 15 s56 :=
  checked [] seg56 valid56

theorem f57 : RowForcing.Closed 15 s57 :=
  checked [⟨s56,f56⟩] seg57 valid57

theorem f58 : RowForcing.Closed 15 s58 :=
  checked [] seg58 valid58

theorem f59 : RowForcing.Closed 15 s59 :=
  checked [⟨s58,f58⟩] seg59 valid59

theorem f60 : RowForcing.Closed 15 s60 :=
  checked [⟨s59,f59⟩] seg60 valid60

theorem f61 : RowForcing.Closed 15 s61 :=
  checked [] seg61 valid61

theorem f62 : RowForcing.Closed 15 s62 :=
  checked [⟨s61,f61⟩] seg62 valid62

theorem f63 : RowForcing.Closed 15 s63 :=
  checked [⟨s60,f60⟩,⟨s62,f62⟩] seg63 valid63

theorem f64 : RowForcing.Closed 15 s64 :=
  checked [⟨s63,f63⟩] seg64 valid64

theorem f65 : RowForcing.Closed 15 s65 :=
  checked [] seg65 valid65

theorem f66 : RowForcing.Closed 15 s66 :=
  checked [⟨s65,f65⟩] seg66 valid66

theorem f67 : RowForcing.Closed 15 s67 :=
  checked [⟨s66,f66⟩] seg67 valid67

theorem f68 : RowForcing.Closed 15 s68 :=
  checked [⟨s64,f64⟩,⟨s67,f67⟩] seg68 valid68

theorem f69 : RowForcing.Closed 15 s69 :=
  checked [⟨s64,f64⟩,⟨s68,f68⟩] seg69 valid69

theorem f70 : RowForcing.Closed 15 s70 :=
  checked [⟨s69,f69⟩] seg70 valid70

theorem f71 : RowForcing.Closed 15 s71 :=
  checked [⟨s70,f70⟩] seg71 valid71

theorem f72 : RowForcing.Closed 15 s72 :=
  checked [⟨s71,f71⟩] seg72 valid72

theorem f73 : RowForcing.Closed 15 s73 :=
  checked [] seg73 valid73

theorem f74 : RowForcing.Closed 15 s74 :=
  checked [⟨s73,f73⟩] seg74 valid74

theorem f75 : RowForcing.Closed 15 s75 :=
  checked [⟨s74,f74⟩] seg75 valid75

theorem f76 : RowForcing.Closed 15 s76 :=
  checked [] seg76 valid76

theorem f77 : RowForcing.Closed 15 s77 :=
  checked [⟨s76,f76⟩] seg77 valid77

theorem f78 : RowForcing.Closed 15 s78 :=
  checked [⟨s75,f75⟩,⟨s77,f77⟩] seg78 valid78

theorem f79 : RowForcing.Closed 15 s79 :=
  checked [⟨s78,f78⟩] seg79 valid79

theorem f80 : RowForcing.Closed 15 s80 :=
  checked [⟨s79,f79⟩] seg80 valid80

theorem f81 : RowForcing.Closed 15 s81 :=
  checked [⟨s80,f80⟩] seg81 valid81

theorem f82 : RowForcing.Closed 15 s82 :=
  checked [⟨s81,f81⟩] seg82 valid82

theorem f83 : RowForcing.Closed 15 s83 :=
  checked [] seg83 valid83

theorem f84 : RowForcing.Closed 15 s84 :=
  checked [⟨s83,f83⟩] seg84 valid84

theorem f85 : RowForcing.Closed 15 s85 :=
  checked [⟨s84,f84⟩] seg85 valid85

theorem f86 : RowForcing.Closed 15 s86 :=
  checked [] seg86 valid86

theorem f87 : RowForcing.Closed 15 s87 :=
  checked [⟨s86,f86⟩] seg87 valid87

theorem f88 : RowForcing.Closed 15 s88 :=
  checked [⟨s85,f85⟩,⟨s87,f87⟩] seg88 valid88

theorem f89 : RowForcing.Closed 15 s89 :=
  checked [⟨s88,f88⟩] seg89 valid89

theorem f90 : RowForcing.Closed 15 s90 :=
  checked [⟨s89,f89⟩] seg90 valid90

theorem f91 : RowForcing.Closed 15 s91 :=
  checked [] seg91 valid91

theorem f92 : RowForcing.Closed 15 s92 :=
  checked [⟨s91,f91⟩,⟨s90,f90⟩] seg92 valid92

theorem f93 : RowForcing.Closed 15 s93 :=
  checked [⟨s90,f90⟩,⟨s92,f92⟩] seg93 valid93

theorem f94 : RowForcing.Closed 15 s94 :=
  checked [] seg94 valid94

theorem f95 : RowForcing.Closed 15 s95 :=
  checked [⟨s94,f94⟩] seg95 valid95

theorem f96 : RowForcing.Closed 15 s96 :=
  checked [⟨s95,f95⟩] seg96 valid96

theorem f97 : RowForcing.Closed 15 s97 :=
  checked [⟨s96,f96⟩] seg97 valid97

theorem f98 : RowForcing.Closed 15 s98 :=
  checked [⟨s97,f97⟩] seg98 valid98

theorem f99 : RowForcing.Closed 15 s99 :=
  checked [⟨s98,f98⟩] seg99 valid99

theorem f100 : RowForcing.Closed 15 s100 :=
  checked [⟨s99,f99⟩] seg100 valid100

theorem f101 : RowForcing.Closed 15 s101 :=
  checked [⟨s100,f100⟩] seg101 valid101

theorem f102 : RowForcing.Closed 15 s102 :=
  checked [] seg102 valid102

theorem f103 : RowForcing.Closed 15 s103 :=
  checked [⟨s102,f102⟩] seg103 valid103

theorem f104 : RowForcing.Closed 15 s104 :=
  checked [⟨s103,f103⟩] seg104 valid104

theorem f105 : RowForcing.Closed 15 s105 :=
  checked [] seg105 valid105

theorem f106 : RowForcing.Closed 15 s106 :=
  checked [⟨s105,f105⟩] seg106 valid106

theorem f107 : RowForcing.Closed 15 s107 :=
  checked [⟨s104,f104⟩,⟨s106,f106⟩] seg107 valid107

theorem f108 : RowForcing.Closed 15 s108 :=
  checked [⟨s107,f107⟩] seg108 valid108

theorem f109 : RowForcing.Closed 15 s109 :=
  checked [⟨s108,f108⟩] seg109 valid109

theorem f110 : RowForcing.Closed 15 s110 :=
  checked [⟨s109,f109⟩] seg110 valid110

theorem f111 : RowForcing.Closed 15 s111 :=
  checked [⟨s110,f110⟩] seg111 valid111

theorem f112 : RowForcing.Closed 15 s112 :=
  checked [⟨s111,f111⟩] seg112 valid112

theorem f113 : RowForcing.Closed 15 s113 :=
  checked [] seg113 valid113

theorem f114 : RowForcing.Closed 15 s114 :=
  checked [⟨s113,f113⟩] seg114 valid114

theorem f115 : RowForcing.Closed 15 s115 :=
  checked [⟨s114,f114⟩] seg115 valid115

theorem f116 : RowForcing.Closed 15 s116 :=
  checked [] seg116 valid116

theorem f117 : RowForcing.Closed 15 s117 :=
  checked [⟨s116,f116⟩] seg117 valid117

theorem f118 : RowForcing.Closed 15 s118 :=
  checked [⟨s115,f115⟩,⟨s117,f117⟩] seg118 valid118

theorem f119 : RowForcing.Closed 15 s119 :=
  checked [⟨s118,f118⟩] seg119 valid119

theorem f120 : RowForcing.Closed 15 s120 :=
  checked [⟨s119,f119⟩] seg120 valid120

theorem f121 : RowForcing.Closed 15 s121 :=
  checked [⟨s120,f120⟩] seg121 valid121

theorem f122 : RowForcing.Closed 15 s122 :=
  checked [⟨s121,f121⟩] seg122 valid122

theorem f123 : RowForcing.Closed 15 s123 :=
  checked [⟨s122,f122⟩] seg123 valid123

theorem f124 : RowForcing.Closed 15 s124 :=
  checked [] seg124 valid124

theorem f125 : RowForcing.Closed 15 s125 :=
  checked [⟨s124,f124⟩] seg125 valid125

theorem f126 : RowForcing.Closed 15 s126 :=
  checked [⟨s125,f125⟩] seg126 valid126

theorem f127 : RowForcing.Closed 15 s127 :=
  checked [] seg127 valid127

theorem f128 : RowForcing.Closed 15 s128 :=
  checked [⟨s127,f127⟩] seg128 valid128

theorem f129 : RowForcing.Closed 15 s129 :=
  checked [⟨s126,f126⟩,⟨s128,f128⟩] seg129 valid129

theorem f130 : RowForcing.Closed 15 s130 :=
  checked [⟨s129,f129⟩] seg130 valid130

theorem f131 : RowForcing.Closed 15 s131 :=
  checked [⟨s130,f130⟩] seg131 valid131

theorem f132 : RowForcing.Closed 15 s132 :=
  checked [⟨s131,f131⟩] seg132 valid132

theorem f133 : RowForcing.Closed 15 s133 :=
  checked [⟨s132,f132⟩] seg133 valid133

theorem f134 : RowForcing.Closed 15 s134 :=
  checked [⟨s133,f133⟩] seg134 valid134

theorem f135 : RowForcing.Closed 15 s135 :=
  checked [⟨s82,f82⟩,⟨s134,f134⟩] seg135 valid135

theorem f136 : RowForcing.Closed 15 s136 :=
  checked [] seg136 valid136

theorem f137 : RowForcing.Closed 15 s137 :=
  checked [⟨s136,f136⟩] seg137 valid137

theorem f138 : RowForcing.Closed 15 s138 :=
  checked [⟨s137,f137⟩] seg138 valid138

theorem f139 : RowForcing.Closed 15 s139 :=
  checked [⟨s138,f138⟩] seg139 valid139

theorem f140 : RowForcing.Closed 15 s140 :=
  checked [⟨s139,f139⟩] seg140 valid140

theorem f141 : RowForcing.Closed 15 s141 :=
  checked [] seg141 valid141

theorem f142 : RowForcing.Closed 15 s142 :=
  checked [] seg142 valid142

theorem f143 : RowForcing.Closed 15 s143 :=
  checked [] seg143 valid143

theorem f144 : RowForcing.Closed 15 s144 :=
  checked [⟨s143,f143⟩] seg144 valid144

theorem f145 : RowForcing.Closed 15 s145 :=
  checked [⟨s144,f144⟩] seg145 valid145

theorem f146 : RowForcing.Closed 15 s146 :=
  checked [⟨s145,f145⟩] seg146 valid146

theorem f147 : RowForcing.Closed 15 s147 :=
  checked [⟨s146,f146⟩] seg147 valid147

theorem f148 : RowForcing.Closed 15 s148 :=
  checked [⟨s147,f147⟩] seg148 valid148

theorem f149 : RowForcing.Closed 15 s149 :=
  checked [] seg149 valid149

theorem f150 : RowForcing.Closed 15 s150 :=
  checked [] seg150 valid150

theorem f151 : RowForcing.Closed 15 s151 :=
  checked [⟨s148,f148⟩,⟨s149,f149⟩,⟨s150,f150⟩] seg151 valid151

theorem f152 : RowForcing.Closed 15 s152 :=
  checked [⟨s148,f148⟩,⟨s151,f151⟩] seg152 valid152

theorem f153 : RowForcing.Closed 15 s153 :=
  checked [⟨s142,f142⟩,⟨s152,f152⟩] seg153 valid153

theorem f154 : RowForcing.Closed 15 s154 :=
  checked [⟨s153,f153⟩] seg154 valid154

theorem f155 : RowForcing.Closed 15 s155 :=
  checked [⟨s154,f154⟩] seg155 valid155

theorem f156 : RowForcing.Closed 15 s156 :=
  checked [] seg156 valid156

theorem f157 : RowForcing.Closed 15 s157 :=
  checked [] seg157 valid157

theorem f158 : RowForcing.Closed 15 s158 :=
  checked [⟨s157,f157⟩] seg158 valid158

theorem f159 : RowForcing.Closed 15 s159 :=
  checked [⟨s158,f158⟩] seg159 valid159

theorem f160 : RowForcing.Closed 15 s160 :=
  checked [⟨s159,f159⟩] seg160 valid160

theorem f161 : RowForcing.Closed 15 s161 :=
  checked [] seg161 valid161

theorem f162 : RowForcing.Closed 15 s162 :=
  checked [] seg162 valid162

theorem f163 : RowForcing.Closed 15 s163 :=
  checked [⟨s160,f160⟩,⟨s161,f161⟩,⟨s162,f162⟩] seg163 valid163

theorem f164 : RowForcing.Closed 15 s164 :=
  checked [⟨s160,f160⟩,⟨s163,f163⟩] seg164 valid164

theorem f165 : RowForcing.Closed 15 s165 :=
  checked [⟨s156,f156⟩,⟨s164,f164⟩] seg165 valid165

theorem f166 : RowForcing.Closed 15 s166 :=
  checked [] seg166 valid166

theorem f167 : RowForcing.Closed 15 s167 :=
  checked [] seg167 valid167

theorem f168 : RowForcing.Closed 15 s168 :=
  checked [⟨s167,f167⟩] seg168 valid168

theorem f169 : RowForcing.Closed 15 s169 :=
  checked [⟨s165,f165⟩,⟨s168,f168⟩] seg169 valid169

theorem f170 : RowForcing.Closed 15 s170 :=
  checked [] seg170 valid170

theorem f171 : RowForcing.Closed 15 s171 :=
  checked [⟨s170,f170⟩] seg171 valid171

theorem f172 : RowForcing.Closed 15 s172 :=
  checked [⟨s171,f171⟩] seg172 valid172

theorem f173 : RowForcing.Closed 15 s173 :=
  checked [] seg173 valid173

theorem f174 : RowForcing.Closed 15 s174 :=
  checked [⟨s173,f173⟩] seg174 valid174

theorem f175 : RowForcing.Closed 15 s175 :=
  checked [⟨s141,f141⟩,⟨s172,f172⟩,⟨s174,f174⟩] seg175 valid175

theorem f176 : RowForcing.Closed 15 s176 :=
  checked [⟨s169,f169⟩,⟨s175,f175⟩] seg176 valid176

theorem f177 : RowForcing.Closed 15 s177 :=
  checked [⟨s166,f166⟩,⟨s176,f176⟩] seg177 valid177

theorem f178 : RowForcing.Closed 15 s178 :=
  checked [⟨s155,f155⟩,⟨s165,f165⟩,⟨s177,f177⟩] seg178 valid178

theorem f179 : RowForcing.Closed 15 s179 :=
  checked [⟨s155,f155⟩,⟨s178,f178⟩] seg179 valid179

theorem f180 : RowForcing.Closed 15 s180 :=
  checked [⟨s141,f141⟩,⟨s179,f179⟩] seg180 valid180

theorem f181 : RowForcing.Closed 15 s181 :=
  checked [⟨s140,f140⟩,⟨s180,f180⟩] seg181 valid181

theorem f182 : RowForcing.Closed 15 s182 :=
  checked [⟨s140,f140⟩,⟨s181,f181⟩] seg182 valid182

theorem f183 : RowForcing.Closed 15 s183 :=
  checked [⟨s182,f182⟩] seg183 valid183

theorem f184 : RowForcing.Closed 15 s184 :=
  checked [⟨s183,f183⟩] seg184 valid184

theorem f185 : RowForcing.Closed 15 s185 :=
  checked [] seg185 valid185

theorem f186 : RowForcing.Closed 15 s186 :=
  checked [⟨s185,f185⟩] seg186 valid186

theorem f187 : RowForcing.Closed 15 s187 :=
  checked [⟨s186,f186⟩] seg187 valid187

theorem f188 : RowForcing.Closed 15 s188 :=
  checked [] seg188 valid188

theorem f189 : RowForcing.Closed 15 s189 :=
  checked [⟨s188,f188⟩] seg189 valid189

theorem f190 : RowForcing.Closed 15 s190 :=
  checked [⟨s187,f187⟩,⟨s189,f189⟩] seg190 valid190

theorem f191 : RowForcing.Closed 15 s191 :=
  checked [⟨s190,f190⟩] seg191 valid191

theorem f192 : RowForcing.Closed 15 s192 :=
  checked [⟨s191,f191⟩,⟨s184,f184⟩] seg192 valid192

theorem f193 : RowForcing.Closed 15 s193 :=
  checked [⟨s192,f192⟩] seg193 valid193

theorem f194 : RowForcing.Closed 15 s194 :=
  checked [⟨s184,f184⟩,⟨s193,f193⟩] seg194 valid194

theorem f195 : RowForcing.Closed 15 s195 :=
  checked [⟨s194,f194⟩] seg195 valid195

theorem f196 : RowForcing.Closed 15 s196 :=
  checked [⟨s195,f195⟩] seg196 valid196

theorem f197 : RowForcing.Closed 15 s197 :=
  checked [⟨s196,f196⟩] seg197 valid197

theorem f198 : RowForcing.Closed 15 s198 :=
  checked [⟨s197,f197⟩] seg198 valid198

theorem f199 : RowForcing.Closed 15 s199 :=
  checked [⟨s184,f184⟩] seg199 valid199

theorem f200 : RowForcing.Closed 15 s200 :=
  checked [⟨s123,f123⟩] seg200 valid200

theorem f201 : RowForcing.Closed 15 s201 :=
  checked [⟨s101,f101⟩] seg201 valid201

theorem f202 : RowForcing.Closed 15 s202 :=
  checked [⟨s199,f199⟩] seg202 valid202

theorem f203 : RowForcing.Closed 15 s203 :=
  checked [] seg203 valid203

theorem f204 : RowForcing.Closed 15 s204 :=
  checked [⟨s93,f93⟩,⟨s184,f184⟩,⟨s203,f203⟩] seg204 valid204

theorem f205 : RowForcing.Closed 15 s205 :=
  checked [⟨s184,f184⟩] seg205 valid205

theorem f206 : RowForcing.Closed 15 s206 :=
  checked [⟨s112,f112⟩] seg206 valid206

theorem f207 : RowForcing.Closed 15 s207 :=
  checked [⟨s93,f93⟩] seg207 valid207

theorem f208 : RowForcing.Closed 15 s208 :=
  checked [⟨s82,f82⟩] seg208 valid208

theorem f209 : RowForcing.Closed 15 s209 :=
  checked [] seg209 valid209

theorem f210 : RowForcing.Closed 15 s210 :=
  checked [⟨s209,f209⟩] seg210 valid210

theorem f211 : RowForcing.Closed 15 s211 :=
  checked [] seg211 valid211

theorem f212 : RowForcing.Closed 15 s212 :=
  checked [⟨s211,f211⟩] seg212 valid212

theorem f213 : RowForcing.Closed 15 s213 :=
  checked [] seg213 valid213

theorem f214 : RowForcing.Closed 15 s214 :=
  checked [⟨s213,f213⟩] seg214 valid214

theorem f215 : RowForcing.Closed 15 s215 :=
  checked [⟨s214,f214⟩] seg215 valid215

theorem f216 : RowForcing.Closed 15 s216 :=
  checked [] seg216 valid216

theorem f217 : RowForcing.Closed 15 s217 :=
  checked [⟨s216,f216⟩] seg217 valid217

theorem f218 : RowForcing.Closed 15 s218 :=
  checked [⟨s215,f215⟩,⟨s217,f217⟩] seg218 valid218

theorem f219 : RowForcing.Closed 15 s219 :=
  checked [⟨s218,f218⟩] seg219 valid219

theorem f220 : RowForcing.Closed 15 s220 :=
  checked [⟨s219,f219⟩] seg220 valid220

theorem f221 : RowForcing.Closed 15 s221 :=
  checked [⟨s220,f220⟩] seg221 valid221

theorem f222 : RowForcing.Closed 15 s222 :=
  checked [⟨s221,f221⟩] seg222 valid222

theorem f223 : RowForcing.Closed 15 s223 :=
  checked [⟨s222,f222⟩] seg223 valid223

theorem f224 : RowForcing.Closed 15 s224 :=
  checked [⟨s223,f223⟩] seg224 valid224

theorem f225 : RowForcing.Closed 15 s225 :=
  checked [⟨s224,f224⟩] seg225 valid225

theorem f226 : RowForcing.Closed 15 s226 :=
  checked [] seg226 valid226

theorem f227 : RowForcing.Closed 15 s227 :=
  checked [⟨s226,f226⟩] seg227 valid227

theorem f228 : RowForcing.Closed 15 s228 :=
  checked [⟨s227,f227⟩] seg228 valid228

theorem f229 : RowForcing.Closed 15 s229 :=
  checked [] seg229 valid229

theorem f230 : RowForcing.Closed 15 s230 :=
  checked [⟨s229,f229⟩] seg230 valid230

theorem f231 : RowForcing.Closed 15 s231 :=
  checked [⟨s230,f230⟩] seg231 valid231

theorem f232 : RowForcing.Closed 15 s232 :=
  checked [] seg232 valid232

theorem f233 : RowForcing.Closed 15 s233 :=
  checked [⟨s232,f232⟩] seg233 valid233

theorem f234 : RowForcing.Closed 15 s234 :=
  checked [⟨s231,f231⟩,⟨s233,f233⟩] seg234 valid234

theorem f235 : RowForcing.Closed 15 s235 :=
  checked [⟨s228,f228⟩,⟨s234,f234⟩] seg235 valid235

theorem f236 : RowForcing.Closed 15 s236 :=
  checked [⟨s228,f228⟩,⟨s235,f235⟩] seg236 valid236

theorem f237 : RowForcing.Closed 15 s237 :=
  checked [⟨s236,f236⟩,⟨s210,f210⟩] seg237 valid237

theorem f238 : RowForcing.Closed 15 s238 :=
  checked [] seg238 valid238

theorem f239 : RowForcing.Closed 15 s239 :=
  checked [⟨s238,f238⟩] seg239 valid239

theorem f240 : RowForcing.Closed 15 s240 :=
  checked [] seg240 valid240

theorem f241 : RowForcing.Closed 15 s241 :=
  checked [] seg241 valid241

theorem f242 : RowForcing.Closed 15 s242 :=
  checked [] seg242 valid242

theorem f243 : RowForcing.Closed 15 s243 :=
  checked [] seg243 valid243

theorem f244 : RowForcing.Closed 15 s244 :=
  checked [⟨s241,f241⟩,⟨s242,f242⟩,⟨s243,f243⟩] seg244 valid244

theorem f245 : RowForcing.Closed 15 s245 :=
  checked [⟨s241,f241⟩,⟨s244,f244⟩] seg245 valid245

theorem f246 : RowForcing.Closed 15 s246 :=
  checked [⟨s240,f240⟩,⟨s245,f245⟩] seg246 valid246

theorem f247 : RowForcing.Closed 15 s247 :=
  checked [⟨s246,f246⟩] seg247 valid247

theorem f248 : RowForcing.Closed 15 s248 :=
  checked [] seg248 valid248

theorem f249 : RowForcing.Closed 15 s249 :=
  checked [⟨s248,f248⟩] seg249 valid249

theorem f250 : RowForcing.Closed 15 s250 :=
  checked [⟨s249,f249⟩] seg250 valid250

theorem f251 : RowForcing.Closed 15 s251 :=
  checked [] seg251 valid251

theorem f252 : RowForcing.Closed 15 s252 :=
  checked [⟨s251,f251⟩] seg252 valid252

theorem f253 : RowForcing.Closed 15 s253 :=
  checked [⟨s250,f250⟩,⟨s252,f252⟩] seg253 valid253

theorem f254 : RowForcing.Closed 15 s254 :=
  checked [⟨s253,f253⟩] seg254 valid254

theorem f255 : RowForcing.Closed 15 s255 :=
  checked [] seg255 valid255

theorem f256 : RowForcing.Closed 15 s256 :=
  checked [⟨s255,f255⟩] seg256 valid256

theorem f257 : RowForcing.Closed 15 s257 :=
  checked [⟨s256,f256⟩] seg257 valid257

theorem f258 : RowForcing.Closed 15 s258 :=
  checked [⟨s254,f254⟩,⟨s257,f257⟩] seg258 valid258

theorem f259 : RowForcing.Closed 15 s259 :=
  checked [⟨s258,f258⟩] seg259 valid259

theorem f260 : RowForcing.Closed 15 s260 :=
  checked [⟨s259,f259⟩] seg260 valid260

theorem f261 : RowForcing.Closed 15 s261 :=
  checked [] seg261 valid261

theorem f262 : RowForcing.Closed 15 s262 :=
  checked [⟨s261,f261⟩] seg262 valid262

theorem f263 : RowForcing.Closed 15 s263 :=
  checked [⟨s262,f262⟩] seg263 valid263

theorem f264 : RowForcing.Closed 15 s264 :=
  checked [] seg264 valid264

theorem f265 : RowForcing.Closed 15 s265 :=
  checked [⟨s264,f264⟩] seg265 valid265

theorem f266 : RowForcing.Closed 15 s266 :=
  checked [⟨s263,f263⟩,⟨s265,f265⟩] seg266 valid266

theorem f267 : RowForcing.Closed 15 s267 :=
  checked [⟨s266,f266⟩] seg267 valid267

theorem f268 : RowForcing.Closed 15 s268 :=
  checked [⟨s267,f267⟩] seg268 valid268

theorem f269 : RowForcing.Closed 15 s269 :=
  checked [⟨s268,f268⟩] seg269 valid269

theorem f270 : RowForcing.Closed 15 s270 :=
  checked [⟨s269,f269⟩] seg270 valid270

theorem f271 : RowForcing.Closed 15 s271 :=
  checked [] seg271 valid271

theorem f272 : RowForcing.Closed 15 s272 :=
  checked [⟨s271,f271⟩] seg272 valid272

theorem f273 : RowForcing.Closed 15 s273 :=
  checked [⟨s272,f272⟩] seg273 valid273

theorem f274 : RowForcing.Closed 15 s274 :=
  checked [] seg274 valid274

theorem f275 : RowForcing.Closed 15 s275 :=
  checked [⟨s274,f274⟩] seg275 valid275

theorem f276 : RowForcing.Closed 15 s276 :=
  checked [⟨s273,f273⟩,⟨s275,f275⟩] seg276 valid276

theorem f277 : RowForcing.Closed 15 s277 :=
  checked [⟨s276,f276⟩] seg277 valid277

theorem f278 : RowForcing.Closed 15 s278 :=
  checked [⟨s277,f277⟩] seg278 valid278

theorem f279 : RowForcing.Closed 15 s279 :=
  checked [⟨s260,f260⟩,⟨s270,f270⟩,⟨s278,f278⟩] seg279 valid279

theorem f280 : RowForcing.Closed 15 s280 :=
  checked [⟨s270,f270⟩,⟨s279,f279⟩] seg280 valid280

theorem f281 : RowForcing.Closed 15 s281 :=
  checked [⟨s260,f260⟩,⟨s280,f280⟩] seg281 valid281

theorem f282 : RowForcing.Closed 15 s282 :=
  checked [⟨s281,f281⟩] seg282 valid282

theorem f283 : RowForcing.Closed 15 s283 :=
  checked [⟨s282,f282⟩] seg283 valid283

theorem f284 : RowForcing.Closed 15 s284 :=
  checked [] seg284 valid284

theorem f285 : RowForcing.Closed 15 s285 :=
  checked [⟨s284,f284⟩] seg285 valid285

theorem f286 : RowForcing.Closed 15 s286 :=
  checked [⟨s285,f285⟩] seg286 valid286

theorem f287 : RowForcing.Closed 15 s287 :=
  checked [⟨s286,f286⟩] seg287 valid287

theorem f288 : RowForcing.Closed 15 s288 :=
  checked [⟨s287,f287⟩] seg288 valid288

theorem f289 : RowForcing.Closed 15 s289 :=
  checked [⟨s288,f288⟩] seg289 valid289

theorem f290 : RowForcing.Closed 15 s290 :=
  checked [] seg290 valid290

theorem f291 : RowForcing.Closed 15 s291 :=
  checked [⟨s290,f290⟩] seg291 valid291

theorem f292 : RowForcing.Closed 15 s292 :=
  checked [⟨s291,f291⟩] seg292 valid292

theorem f293 : RowForcing.Closed 15 s293 :=
  checked [] seg293 valid293

theorem f294 : RowForcing.Closed 15 s294 :=
  checked [⟨s293,f293⟩] seg294 valid294

theorem f295 : RowForcing.Closed 15 s295 :=
  checked [⟨s292,f292⟩,⟨s294,f294⟩] seg295 valid295

end ErdosGyarfas.Rows.K15
