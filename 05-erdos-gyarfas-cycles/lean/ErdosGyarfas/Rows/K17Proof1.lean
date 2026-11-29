import ErdosGyarfas.Rows.K17Data1
import ErdosGyarfas.PackedSound

namespace ErdosGyarfas.Rows.K17
open PackedForcing
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1 : PackedForcing.Closed 17 s1 :=
  checked [] seg1 valid1

theorem f2 : PackedForcing.Closed 17 s2 :=
  checked [⟨s1,f1⟩] seg2 valid2

theorem f3 : PackedForcing.Closed 17 s3 :=
  checked [⟨s2,f2⟩] seg3 valid3

theorem f4 : PackedForcing.Closed 17 s4 :=
  checked [] seg4 valid4

theorem f5 : PackedForcing.Closed 17 s5 :=
  checked [⟨s4,f4⟩] seg5 valid5

theorem f6 : PackedForcing.Closed 17 s6 :=
  checked [⟨s3,f3⟩,⟨s5,f5⟩] seg6 valid6

theorem f7 : PackedForcing.Closed 17 s7 :=
  checked [⟨s6,f6⟩] seg7 valid7

theorem f8 : PackedForcing.Closed 17 s8 :=
  checked [⟨s7,f7⟩] seg8 valid8

theorem f9 : PackedForcing.Closed 17 s9 :=
  checked [⟨s8,f8⟩] seg9 valid9

theorem f10 : PackedForcing.Closed 17 s10 :=
  checked [⟨s9,f9⟩] seg10 valid10

theorem f11 : PackedForcing.Closed 17 s11 :=
  checked [⟨s10,f10⟩] seg11 valid11

theorem f12 : PackedForcing.Closed 17 s12 :=
  checked [⟨s11,f11⟩] seg12 valid12

theorem f13 : PackedForcing.Closed 17 s13 :=
  checked [⟨s12,f12⟩] seg13 valid13

theorem f14 : PackedForcing.Closed 17 s14 :=
  checked [⟨s13,f13⟩] seg14 valid14

theorem f15 : PackedForcing.Closed 17 s15 :=
  checked [⟨s14,f14⟩] seg15 valid15

theorem f16 : PackedForcing.Closed 17 s16 :=
  checked [⟨s15,f15⟩] seg16 valid16

theorem f17 : PackedForcing.Closed 17 s17 :=
  checked [⟨s16,f16⟩] seg17 valid17

theorem f18 : PackedForcing.Closed 17 s18 :=
  checked [⟨s17,f17⟩] seg18 valid18

theorem f19 : PackedForcing.Closed 17 s19 :=
  checked [] seg19 valid19

theorem f20 : PackedForcing.Closed 17 s20 :=
  checked [⟨s19,f19⟩] seg20 valid20

theorem f21 : PackedForcing.Closed 17 s21 :=
  checked [⟨s20,f20⟩] seg21 valid21

theorem f22 : PackedForcing.Closed 17 s22 :=
  checked [] seg22 valid22

theorem f23 : PackedForcing.Closed 17 s23 :=
  checked [⟨s22,f22⟩] seg23 valid23

theorem f24 : PackedForcing.Closed 17 s24 :=
  checked [⟨s21,f21⟩,⟨s23,f23⟩] seg24 valid24

theorem f25 : PackedForcing.Closed 17 s25 :=
  checked [⟨s24,f24⟩] seg25 valid25

theorem f26 : PackedForcing.Closed 17 s26 :=
  checked [⟨s25,f25⟩] seg26 valid26

theorem f27 : PackedForcing.Closed 17 s27 :=
  checked [⟨s26,f26⟩] seg27 valid27

theorem f28 : PackedForcing.Closed 17 s28 :=
  checked [⟨s27,f27⟩] seg28 valid28

theorem f29 : PackedForcing.Closed 17 s29 :=
  checked [⟨s28,f28⟩] seg29 valid29

theorem f30 : PackedForcing.Closed 17 s30 :=
  checked [⟨s29,f29⟩] seg30 valid30

theorem f31 : PackedForcing.Closed 17 s31 :=
  checked [] seg31 valid31

theorem f32 : PackedForcing.Closed 17 s32 :=
  checked [⟨s31,f31⟩] seg32 valid32

theorem f33 : PackedForcing.Closed 17 s33 :=
  checked [⟨s32,f32⟩] seg33 valid33

theorem f34 : PackedForcing.Closed 17 s34 :=
  checked [] seg34 valid34

theorem f35 : PackedForcing.Closed 17 s35 :=
  checked [⟨s34,f34⟩] seg35 valid35

theorem f36 : PackedForcing.Closed 17 s36 :=
  checked [⟨s33,f33⟩,⟨s35,f35⟩] seg36 valid36

theorem f37 : PackedForcing.Closed 17 s37 :=
  checked [⟨s36,f36⟩] seg37 valid37

theorem f38 : PackedForcing.Closed 17 s38 :=
  checked [⟨s37,f37⟩] seg38 valid38

theorem f39 : PackedForcing.Closed 17 s39 :=
  checked [⟨s38,f38⟩] seg39 valid39

theorem f40 : PackedForcing.Closed 17 s40 :=
  checked [⟨s39,f39⟩] seg40 valid40

theorem f41 : PackedForcing.Closed 17 s41 :=
  checked [⟨s40,f40⟩] seg41 valid41

theorem f42 : PackedForcing.Closed 17 s42 :=
  checked [] seg42 valid42

theorem f43 : PackedForcing.Closed 17 s43 :=
  checked [⟨s42,f42⟩] seg43 valid43

theorem f44 : PackedForcing.Closed 17 s44 :=
  checked [⟨s43,f43⟩] seg44 valid44

theorem f45 : PackedForcing.Closed 17 s45 :=
  checked [] seg45 valid45

theorem f46 : PackedForcing.Closed 17 s46 :=
  checked [⟨s45,f45⟩] seg46 valid46

theorem f47 : PackedForcing.Closed 17 s47 :=
  checked [⟨s44,f44⟩,⟨s46,f46⟩] seg47 valid47

theorem f48 : PackedForcing.Closed 17 s48 :=
  checked [⟨s47,f47⟩] seg48 valid48

theorem f49 : PackedForcing.Closed 17 s49 :=
  checked [⟨s48,f48⟩] seg49 valid49

theorem f50 : PackedForcing.Closed 17 s50 :=
  checked [⟨s49,f49⟩] seg50 valid50

theorem f51 : PackedForcing.Closed 17 s51 :=
  checked [⟨s50,f50⟩] seg51 valid51

theorem f52 : PackedForcing.Closed 17 s52 :=
  checked [⟨s51,f51⟩] seg52 valid52

theorem f53 : PackedForcing.Closed 17 s53 :=
  checked [⟨s52,f52⟩] seg53 valid53

theorem f54 : PackedForcing.Closed 17 s54 :=
  checked [⟨s53,f53⟩] seg54 valid54

theorem f55 : PackedForcing.Closed 17 s55 :=
  checked [⟨s54,f54⟩] seg55 valid55

theorem f56 : PackedForcing.Closed 17 s56 :=
  checked [] seg56 valid56

theorem f57 : PackedForcing.Closed 17 s57 :=
  checked [⟨s56,f56⟩] seg57 valid57

theorem f58 : PackedForcing.Closed 17 s58 :=
  checked [⟨s57,f57⟩] seg58 valid58

theorem f59 : PackedForcing.Closed 17 s59 :=
  checked [] seg59 valid59

theorem f60 : PackedForcing.Closed 17 s60 :=
  checked [⟨s59,f59⟩] seg60 valid60

theorem f61 : PackedForcing.Closed 17 s61 :=
  checked [⟨s58,f58⟩,⟨s60,f60⟩] seg61 valid61

theorem f62 : PackedForcing.Closed 17 s62 :=
  checked [⟨s61,f61⟩] seg62 valid62

theorem f63 : PackedForcing.Closed 17 s63 :=
  checked [⟨s62,f62⟩] seg63 valid63

theorem f64 : PackedForcing.Closed 17 s64 :=
  checked [⟨s63,f63⟩] seg64 valid64

theorem f65 : PackedForcing.Closed 17 s65 :=
  checked [⟨s64,f64⟩] seg65 valid65

theorem f66 : PackedForcing.Closed 17 s66 :=
  checked [⟨s65,f65⟩] seg66 valid66

theorem f67 : PackedForcing.Closed 17 s67 :=
  checked [⟨s66,f66⟩] seg67 valid67

theorem f68 : PackedForcing.Closed 17 s68 :=
  checked [⟨s67,f67⟩] seg68 valid68

theorem f69 : PackedForcing.Closed 17 s69 :=
  checked [⟨s68,f68⟩] seg69 valid69

theorem f70 : PackedForcing.Closed 17 s70 :=
  checked [⟨s69,f69⟩] seg70 valid70

theorem f71 : PackedForcing.Closed 17 s71 :=
  checked [⟨s41,f41⟩] seg71 valid71

theorem f72 : PackedForcing.Closed 17 s72 :=
  checked [] seg72 valid72

theorem f73 : PackedForcing.Closed 17 s73 :=
  checked [⟨s72,f72⟩] seg73 valid73

theorem f74 : PackedForcing.Closed 17 s74 :=
  checked [⟨s73,f73⟩] seg74 valid74

theorem f75 : PackedForcing.Closed 17 s75 :=
  checked [] seg75 valid75

theorem f76 : PackedForcing.Closed 17 s76 :=
  checked [⟨s75,f75⟩] seg76 valid76

theorem f77 : PackedForcing.Closed 17 s77 :=
  checked [⟨s74,f74⟩,⟨s76,f76⟩] seg77 valid77

theorem f78 : PackedForcing.Closed 17 s78 :=
  checked [⟨s77,f77⟩] seg78 valid78

theorem f79 : PackedForcing.Closed 17 s79 :=
  checked [⟨s78,f78⟩] seg79 valid79

theorem f80 : PackedForcing.Closed 17 s80 :=
  checked [] seg80 valid80

theorem f81 : PackedForcing.Closed 17 s81 :=
  checked [⟨s80,f80⟩] seg81 valid81

theorem f82 : PackedForcing.Closed 17 s82 :=
  checked [⟨s81,f81⟩] seg82 valid82

theorem f83 : PackedForcing.Closed 17 s83 :=
  checked [⟨s82,f82⟩] seg83 valid83

theorem f84 : PackedForcing.Closed 17 s84 :=
  checked [] seg84 valid84

theorem f85 : PackedForcing.Closed 17 s85 :=
  checked [⟨s84,f84⟩] seg85 valid85

theorem f86 : PackedForcing.Closed 17 s86 :=
  checked [⟨s83,f83⟩,⟨s85,f85⟩] seg86 valid86

theorem f87 : PackedForcing.Closed 17 s87 :=
  checked [⟨s79,f79⟩,⟨s83,f83⟩,⟨s86,f86⟩] seg87 valid87

theorem f88 : PackedForcing.Closed 17 s88 :=
  checked [⟨s83,f83⟩,⟨s87,f87⟩] seg88 valid88

theorem f89 : PackedForcing.Closed 17 s89 :=
  checked [⟨s79,f79⟩,⟨s88,f88⟩] seg89 valid89

theorem f90 : PackedForcing.Closed 17 s90 :=
  checked [⟨s89,f89⟩] seg90 valid90

theorem f91 : PackedForcing.Closed 17 s91 :=
  checked [⟨s90,f90⟩] seg91 valid91

theorem f92 : PackedForcing.Closed 17 s92 :=
  checked [⟨s91,f91⟩] seg92 valid92

theorem f93 : PackedForcing.Closed 17 s93 :=
  checked [⟨s92,f92⟩] seg93 valid93

theorem f94 : PackedForcing.Closed 17 s94 :=
  checked [] seg94 valid94

theorem f95 : PackedForcing.Closed 17 s95 :=
  checked [⟨s94,f94⟩] seg95 valid95

theorem f96 : PackedForcing.Closed 17 s96 :=
  checked [⟨s95,f95⟩] seg96 valid96

theorem f97 : PackedForcing.Closed 17 s97 :=
  checked [] seg97 valid97

theorem f98 : PackedForcing.Closed 17 s98 :=
  checked [] seg98 valid98

theorem f99 : PackedForcing.Closed 17 s99 :=
  checked [⟨s98,f98⟩] seg99 valid99

theorem f100 : PackedForcing.Closed 17 s100 :=
  checked [⟨s99,f99⟩] seg100 valid100

theorem f101 : PackedForcing.Closed 17 s101 :=
  checked [⟨s100,f100⟩] seg101 valid101

theorem f102 : PackedForcing.Closed 17 s102 :=
  checked [⟨s101,f101⟩] seg102 valid102

theorem f103 : PackedForcing.Closed 17 s103 :=
  checked [⟨s97,f97⟩,⟨s102,f102⟩,⟨s93,f93⟩] seg103 valid103

theorem f104 : PackedForcing.Closed 17 s104 :=
  checked [⟨s97,f97⟩,⟨s103,f103⟩] seg104 valid104

theorem f105 : PackedForcing.Closed 17 s105 :=
  checked [⟨s96,f96⟩,⟨s104,f104⟩] seg105 valid105

theorem f106 : PackedForcing.Closed 17 s106 :=
  checked [⟨s93,f93⟩,⟨s105,f105⟩] seg106 valid106

theorem f107 : PackedForcing.Closed 17 s107 :=
  checked [⟨s106,f106⟩] seg107 valid107

theorem f108 : PackedForcing.Closed 17 s108 :=
  checked [] seg108 valid108

theorem f109 : PackedForcing.Closed 17 s109 :=
  checked [⟨s108,f108⟩] seg109 valid109

theorem f110 : PackedForcing.Closed 17 s110 :=
  checked [⟨s109,f109⟩] seg110 valid110

theorem f111 : PackedForcing.Closed 17 s111 :=
  checked [] seg111 valid111

theorem f112 : PackedForcing.Closed 17 s112 :=
  checked [⟨s111,f111⟩] seg112 valid112

theorem f113 : PackedForcing.Closed 17 s113 :=
  checked [⟨s110,f110⟩,⟨s112,f112⟩] seg113 valid113

theorem f114 : PackedForcing.Closed 17 s114 :=
  checked [⟨s113,f113⟩] seg114 valid114

theorem f115 : PackedForcing.Closed 17 s115 :=
  checked [⟨s114,f114⟩,⟨s107,f107⟩] seg115 valid115

theorem f116 : PackedForcing.Closed 17 s116 :=
  checked [⟨s115,f115⟩] seg116 valid116

theorem f117 : PackedForcing.Closed 17 s117 :=
  checked [⟨s116,f116⟩] seg117 valid117

theorem f118 : PackedForcing.Closed 17 s118 :=
  checked [⟨s117,f117⟩] seg118 valid118

theorem f119 : PackedForcing.Closed 17 s119 :=
  checked [⟨s107,f107⟩,⟨s118,f118⟩] seg119 valid119

theorem f120 : PackedForcing.Closed 17 s120 :=
  checked [⟨s119,f119⟩] seg120 valid120

theorem f121 : PackedForcing.Closed 17 s121 :=
  checked [] seg121 valid121

theorem f122 : PackedForcing.Closed 17 s122 :=
  checked [⟨s121,f121⟩] seg122 valid122

theorem f123 : PackedForcing.Closed 17 s123 :=
  checked [⟨s122,f122⟩] seg123 valid123

theorem f124 : PackedForcing.Closed 17 s124 :=
  checked [] seg124 valid124

theorem f125 : PackedForcing.Closed 17 s125 :=
  checked [⟨s124,f124⟩] seg125 valid125

theorem f126 : PackedForcing.Closed 17 s126 :=
  checked [⟨s123,f123⟩,⟨s125,f125⟩] seg126 valid126

theorem f127 : PackedForcing.Closed 17 s127 :=
  checked [⟨s126,f126⟩] seg127 valid127

theorem f128 : PackedForcing.Closed 17 s128 :=
  checked [⟨s127,f127⟩] seg128 valid128

theorem f129 : PackedForcing.Closed 17 s129 :=
  checked [⟨s128,f128⟩] seg129 valid129

theorem f130 : PackedForcing.Closed 17 s130 :=
  checked [⟨s129,f129⟩] seg130 valid130

theorem f131 : PackedForcing.Closed 17 s131 :=
  checked [⟨s130,f130⟩] seg131 valid131

theorem f132 : PackedForcing.Closed 17 s132 :=
  checked [] seg132 valid132

theorem f133 : PackedForcing.Closed 17 s133 :=
  checked [⟨s132,f132⟩] seg133 valid133

theorem f134 : PackedForcing.Closed 17 s134 :=
  checked [⟨s133,f133⟩] seg134 valid134

theorem f135 : PackedForcing.Closed 17 s135 :=
  checked [] seg135 valid135

theorem f136 : PackedForcing.Closed 17 s136 :=
  checked [⟨s135,f135⟩] seg136 valid136

theorem f137 : PackedForcing.Closed 17 s137 :=
  checked [⟨s134,f134⟩,⟨s136,f136⟩] seg137 valid137

theorem f138 : PackedForcing.Closed 17 s138 :=
  checked [⟨s137,f137⟩] seg138 valid138

theorem f139 : PackedForcing.Closed 17 s139 :=
  checked [⟨s138,f138⟩] seg139 valid139

theorem f140 : PackedForcing.Closed 17 s140 :=
  checked [⟨s139,f139⟩,⟨s107,f107⟩] seg140 valid140

theorem f141 : PackedForcing.Closed 17 s141 :=
  checked [⟨s140,f140⟩] seg141 valid141

theorem f142 : PackedForcing.Closed 17 s142 :=
  checked [⟨s141,f141⟩] seg142 valid142

theorem f143 : PackedForcing.Closed 17 s143 :=
  checked [⟨s107,f107⟩,⟨s142,f142⟩] seg143 valid143

theorem f144 : PackedForcing.Closed 17 s144 :=
  checked [] seg144 valid144

theorem f145 : PackedForcing.Closed 17 s145 :=
  checked [⟨s144,f144⟩] seg145 valid145

theorem f146 : PackedForcing.Closed 17 s146 :=
  checked [⟨s145,f145⟩] seg146 valid146

theorem f147 : PackedForcing.Closed 17 s147 :=
  checked [] seg147 valid147

theorem f148 : PackedForcing.Closed 17 s148 :=
  checked [⟨s147,f147⟩] seg148 valid148

theorem f149 : PackedForcing.Closed 17 s149 :=
  checked [⟨s146,f146⟩,⟨s148,f148⟩] seg149 valid149

theorem f150 : PackedForcing.Closed 17 s150 :=
  checked [⟨s149,f149⟩] seg150 valid150

theorem f151 : PackedForcing.Closed 17 s151 :=
  checked [⟨s150,f150⟩] seg151 valid151

theorem f152 : PackedForcing.Closed 17 s152 :=
  checked [⟨s151,f151⟩] seg152 valid152

theorem f153 : PackedForcing.Closed 17 s153 :=
  checked [⟨s152,f152⟩] seg153 valid153

theorem f154 : PackedForcing.Closed 17 s154 :=
  checked [⟨s153,f153⟩] seg154 valid154

theorem f155 : PackedForcing.Closed 17 s155 :=
  checked [⟨s154,f154⟩] seg155 valid155

theorem f156 : PackedForcing.Closed 17 s156 :=
  checked [] seg156 valid156

theorem f157 : PackedForcing.Closed 17 s157 :=
  checked [⟨s156,f156⟩] seg157 valid157

theorem f158 : PackedForcing.Closed 17 s158 :=
  checked [⟨s157,f157⟩] seg158 valid158

theorem f159 : PackedForcing.Closed 17 s159 :=
  checked [] seg159 valid159

theorem f160 : PackedForcing.Closed 17 s160 :=
  checked [⟨s159,f159⟩] seg160 valid160

theorem f161 : PackedForcing.Closed 17 s161 :=
  checked [⟨s158,f158⟩,⟨s160,f160⟩] seg161 valid161

theorem f162 : PackedForcing.Closed 17 s162 :=
  checked [⟨s161,f161⟩] seg162 valid162

theorem f163 : PackedForcing.Closed 17 s163 :=
  checked [⟨s162,f162⟩] seg163 valid163

theorem f164 : PackedForcing.Closed 17 s164 :=
  checked [⟨s163,f163⟩] seg164 valid164

theorem f165 : PackedForcing.Closed 17 s165 :=
  checked [⟨s164,f164⟩] seg165 valid165

theorem f166 : PackedForcing.Closed 17 s166 :=
  checked [] seg166 valid166

theorem f167 : PackedForcing.Closed 17 s167 :=
  checked [⟨s166,f166⟩] seg167 valid167

theorem f168 : PackedForcing.Closed 17 s168 :=
  checked [⟨s167,f167⟩] seg168 valid168

theorem f169 : PackedForcing.Closed 17 s169 :=
  checked [] seg169 valid169

theorem f170 : PackedForcing.Closed 17 s170 :=
  checked [⟨s169,f169⟩] seg170 valid170

theorem f171 : PackedForcing.Closed 17 s171 :=
  checked [⟨s168,f168⟩,⟨s170,f170⟩] seg171 valid171

theorem f172 : PackedForcing.Closed 17 s172 :=
  checked [⟨s171,f171⟩] seg172 valid172

theorem f173 : PackedForcing.Closed 17 s173 :=
  checked [⟨s172,f172⟩] seg173 valid173

theorem f174 : PackedForcing.Closed 17 s174 :=
  checked [⟨s173,f173⟩] seg174 valid174

theorem f175 : PackedForcing.Closed 17 s175 :=
  checked [⟨s174,f174⟩] seg175 valid175

theorem f176 : PackedForcing.Closed 17 s176 :=
  checked [⟨s175,f175⟩] seg176 valid176

theorem f177 : PackedForcing.Closed 17 s177 :=
  checked [⟨s176,f176⟩] seg177 valid177

theorem f178 : PackedForcing.Closed 17 s178 :=
  checked [⟨s177,f177⟩] seg178 valid178

theorem f179 : PackedForcing.Closed 17 s179 :=
  checked [] seg179 valid179

theorem f180 : PackedForcing.Closed 17 s180 :=
  checked [⟨s179,f179⟩] seg180 valid180

theorem f181 : PackedForcing.Closed 17 s181 :=
  checked [⟨s180,f180⟩] seg181 valid181

theorem f182 : PackedForcing.Closed 17 s182 :=
  checked [] seg182 valid182

theorem f183 : PackedForcing.Closed 17 s183 :=
  checked [⟨s182,f182⟩] seg183 valid183

theorem f184 : PackedForcing.Closed 17 s184 :=
  checked [⟨s181,f181⟩,⟨s183,f183⟩] seg184 valid184

theorem f185 : PackedForcing.Closed 17 s185 :=
  checked [⟨s184,f184⟩] seg185 valid185

theorem f186 : PackedForcing.Closed 17 s186 :=
  checked [] seg186 valid186

theorem f187 : PackedForcing.Closed 17 s187 :=
  checked [⟨s186,f186⟩] seg187 valid187

theorem f188 : PackedForcing.Closed 17 s188 :=
  checked [⟨s187,f187⟩] seg188 valid188

theorem f189 : PackedForcing.Closed 17 s189 :=
  checked [⟨s185,f185⟩,⟨s188,f188⟩] seg189 valid189

theorem f190 : PackedForcing.Closed 17 s190 :=
  checked [⟨s185,f185⟩,⟨s189,f189⟩] seg190 valid190

theorem f191 : PackedForcing.Closed 17 s191 :=
  checked [⟨s190,f190⟩] seg191 valid191

theorem f192 : PackedForcing.Closed 17 s192 :=
  checked [⟨s191,f191⟩] seg192 valid192

theorem f193 : PackedForcing.Closed 17 s193 :=
  checked [⟨s192,f192⟩] seg193 valid193

theorem f194 : PackedForcing.Closed 17 s194 :=
  checked [] seg194 valid194

theorem f195 : PackedForcing.Closed 17 s195 :=
  checked [⟨s194,f194⟩] seg195 valid195

theorem f196 : PackedForcing.Closed 17 s196 :=
  checked [⟨s195,f195⟩] seg196 valid196

theorem f197 : PackedForcing.Closed 17 s197 :=
  checked [] seg197 valid197

theorem f198 : PackedForcing.Closed 17 s198 :=
  checked [⟨s197,f197⟩] seg198 valid198

theorem f199 : PackedForcing.Closed 17 s199 :=
  checked [⟨s196,f196⟩,⟨s198,f198⟩] seg199 valid199

theorem f200 : PackedForcing.Closed 17 s200 :=
  checked [⟨s199,f199⟩] seg200 valid200

theorem f201 : PackedForcing.Closed 17 s201 :=
  checked [⟨s200,f200⟩] seg201 valid201

theorem f202 : PackedForcing.Closed 17 s202 :=
  checked [⟨s201,f201⟩] seg202 valid202

theorem f203 : PackedForcing.Closed 17 s203 :=
  checked [⟨s202,f202⟩] seg203 valid203

theorem f204 : PackedForcing.Closed 17 s204 :=
  checked [⟨s203,f203⟩] seg204 valid204

theorem f205 : PackedForcing.Closed 17 s205 :=
  checked [] seg205 valid205

theorem f206 : PackedForcing.Closed 17 s206 :=
  checked [] seg206 valid206

theorem f207 : PackedForcing.Closed 17 s207 :=
  checked [⟨s206,f206⟩] seg207 valid207

theorem f208 : PackedForcing.Closed 17 s208 :=
  checked [⟨s207,f207⟩] seg208 valid208

theorem f209 : PackedForcing.Closed 17 s209 :=
  checked [⟨s208,f208⟩] seg209 valid209

theorem f210 : PackedForcing.Closed 17 s210 :=
  checked [⟨s209,f209⟩] seg210 valid210

theorem f211 : PackedForcing.Closed 17 s211 :=
  checked [] seg211 valid211

theorem f212 : PackedForcing.Closed 17 s212 :=
  checked [⟨s210,f210⟩,⟨s211,f211⟩] seg212 valid212

theorem f213 : PackedForcing.Closed 17 s213 :=
  checked [⟨s212,f212⟩] seg213 valid213

theorem f214 : PackedForcing.Closed 17 s214 :=
  checked [⟨s213,f213⟩] seg214 valid214

theorem f215 : PackedForcing.Closed 17 s215 :=
  checked [] seg215 valid215

theorem f216 : PackedForcing.Closed 17 s216 :=
  checked [⟨s215,f215⟩] seg216 valid216

theorem f217 : PackedForcing.Closed 17 s217 :=
  checked [⟨s216,f216⟩] seg217 valid217

theorem f218 : PackedForcing.Closed 17 s218 :=
  checked [⟨s217,f217⟩] seg218 valid218

theorem f219 : PackedForcing.Closed 17 s219 :=
  checked [] seg219 valid219

theorem f220 : PackedForcing.Closed 17 s220 :=
  checked [⟨s219,f219⟩] seg220 valid220

theorem f221 : PackedForcing.Closed 17 s221 :=
  checked [⟨s218,f218⟩,⟨s220,f220⟩] seg221 valid221

theorem f222 : PackedForcing.Closed 17 s222 :=
  checked [⟨s221,f221⟩] seg222 valid222

theorem f223 : PackedForcing.Closed 17 s223 :=
  checked [⟨s222,f222⟩] seg223 valid223

theorem f224 : PackedForcing.Closed 17 s224 :=
  checked [] seg224 valid224

theorem f225 : PackedForcing.Closed 17 s225 :=
  checked [⟨s224,f224⟩] seg225 valid225

theorem f226 : PackedForcing.Closed 17 s226 :=
  checked [⟨s223,f223⟩,⟨s225,f225⟩] seg226 valid226

theorem f227 : PackedForcing.Closed 17 s227 :=
  checked [] seg227 valid227

theorem f228 : PackedForcing.Closed 17 s228 :=
  checked [⟨s227,f227⟩] seg228 valid228

theorem f229 : PackedForcing.Closed 17 s229 :=
  checked [⟨s228,f228⟩] seg229 valid229

theorem f230 : PackedForcing.Closed 17 s230 :=
  checked [⟨s229,f229⟩] seg230 valid230

theorem f231 : PackedForcing.Closed 17 s231 :=
  checked [] seg231 valid231

theorem f232 : PackedForcing.Closed 17 s232 :=
  checked [] seg232 valid232

theorem f233 : PackedForcing.Closed 17 s233 :=
  checked [⟨s232,f232⟩] seg233 valid233

theorem f234 : PackedForcing.Closed 17 s234 :=
  checked [⟨s223,f223⟩,⟨s233,f233⟩] seg234 valid234

theorem f235 : PackedForcing.Closed 17 s235 :=
  checked [⟨s214,f214⟩,⟨s234,f234⟩] seg235 valid235

theorem f236 : PackedForcing.Closed 17 s236 :=
  checked [⟨s235,f235⟩] seg236 valid236

theorem f237 : PackedForcing.Closed 17 s237 :=
  checked [⟨s214,f214⟩,⟨s236,f236⟩] seg237 valid237

theorem f238 : PackedForcing.Closed 17 s238 :=
  checked [⟨s231,f231⟩,⟨s237,f237⟩] seg238 valid238

theorem f239 : PackedForcing.Closed 17 s239 :=
  checked [⟨s230,f230⟩,⟨s238,f238⟩] seg239 valid239

theorem f240 : PackedForcing.Closed 17 s240 :=
  checked [⟨s230,f230⟩,⟨s239,f239⟩] seg240 valid240

theorem f241 : PackedForcing.Closed 17 s241 :=
  checked [] seg241 valid241

theorem f242 : PackedForcing.Closed 17 s242 :=
  checked [⟨s241,f241⟩] seg242 valid242

theorem f243 : PackedForcing.Closed 17 s243 :=
  checked [⟨s242,f242⟩] seg243 valid243

theorem f244 : PackedForcing.Closed 17 s244 :=
  checked [⟨s243,f243⟩] seg244 valid244

theorem f245 : PackedForcing.Closed 17 s245 :=
  checked [] seg245 valid245

theorem f246 : PackedForcing.Closed 17 s246 :=
  checked [⟨s245,f245⟩] seg246 valid246

theorem f247 : PackedForcing.Closed 17 s247 :=
  checked [⟨s246,f246⟩] seg247 valid247

theorem f248 : PackedForcing.Closed 17 s248 :=
  checked [] seg248 valid248

theorem f249 : PackedForcing.Closed 17 s249 :=
  checked [⟨s248,f248⟩] seg249 valid249

theorem f250 : PackedForcing.Closed 17 s250 :=
  checked [⟨s247,f247⟩,⟨s249,f249⟩] seg250 valid250

theorem f251 : PackedForcing.Closed 17 s251 :=
  checked [⟨s250,f250⟩] seg251 valid251

theorem f252 : PackedForcing.Closed 17 s252 :=
  checked [⟨s251,f251⟩] seg252 valid252

theorem f253 : PackedForcing.Closed 17 s253 :=
  checked [⟨s252,f252⟩] seg253 valid253

theorem f254 : PackedForcing.Closed 17 s254 :=
  checked [⟨s253,f253⟩] seg254 valid254

theorem f255 : PackedForcing.Closed 17 s255 :=
  checked [⟨s254,f254⟩] seg255 valid255

theorem f256 : PackedForcing.Closed 17 s256 :=
  checked [⟨s244,f244⟩,⟨s254,f254⟩,⟨s255,f255⟩] seg256 valid256

theorem f257 : PackedForcing.Closed 17 s257 :=
  checked [⟨s244,f244⟩,⟨s256,f256⟩] seg257 valid257

theorem f258 : PackedForcing.Closed 17 s258 :=
  checked [⟨s244,f244⟩,⟨s257,f257⟩] seg258 valid258

theorem f259 : PackedForcing.Closed 17 s259 :=
  checked [⟨s223,f223⟩,⟨s240,f240⟩,⟨s226,f226⟩,⟨s258,f258⟩] seg259 valid259

theorem f260 : PackedForcing.Closed 17 s260 :=
  checked [⟨s223,f223⟩,⟨s226,f226⟩,⟨s240,f240⟩,⟨s259,f259⟩] seg260 valid260

theorem f261 : PackedForcing.Closed 17 s261 :=
  checked [⟨s223,f223⟩,⟨s226,f226⟩,⟨s260,f260⟩] seg261 valid261

theorem f262 : PackedForcing.Closed 17 s262 :=
  checked [⟨s214,f214⟩,⟨s223,f223⟩,⟨s261,f261⟩] seg262 valid262

theorem f263 : PackedForcing.Closed 17 s263 :=
  checked [⟨s223,f223⟩,⟨s262,f262⟩] seg263 valid263

theorem f264 : PackedForcing.Closed 17 s264 :=
  checked [⟨s214,f214⟩,⟨s263,f263⟩] seg264 valid264

theorem f265 : PackedForcing.Closed 17 s265 :=
  checked [⟨s264,f264⟩] seg265 valid265

theorem f266 : PackedForcing.Closed 17 s266 :=
  checked [⟨s265,f265⟩] seg266 valid266

theorem f267 : PackedForcing.Closed 17 s267 :=
  checked [] seg267 valid267

theorem f268 : PackedForcing.Closed 17 s268 :=
  checked [⟨s267,f267⟩] seg268 valid268

theorem f269 : PackedForcing.Closed 17 s269 :=
  checked [⟨s268,f268⟩] seg269 valid269

theorem f270 : PackedForcing.Closed 17 s270 :=
  checked [⟨s269,f269⟩] seg270 valid270

theorem f271 : PackedForcing.Closed 17 s271 :=
  checked [] seg271 valid271

theorem f272 : PackedForcing.Closed 17 s272 :=
  checked [] seg272 valid272

theorem f273 : PackedForcing.Closed 17 s273 :=
  checked [⟨s272,f272⟩] seg273 valid273

theorem f274 : PackedForcing.Closed 17 s274 :=
  checked [⟨s270,f270⟩,⟨s271,f271⟩,⟨s273,f273⟩] seg274 valid274

theorem f275 : PackedForcing.Closed 17 s275 :=
  checked [⟨s266,f266⟩,⟨s270,f270⟩,⟨s274,f274⟩] seg275 valid275

theorem f276 : PackedForcing.Closed 17 s276 :=
  checked [⟨s266,f266⟩,⟨s275,f275⟩] seg276 valid276

theorem f277 : PackedForcing.Closed 17 s277 :=
  checked [⟨s276,f276⟩] seg277 valid277

theorem f278 : PackedForcing.Closed 17 s278 :=
  checked [⟨s277,f277⟩] seg278 valid278

theorem f279 : PackedForcing.Closed 17 s279 :=
  checked [] seg279 valid279

theorem f280 : PackedForcing.Closed 17 s280 :=
  checked [] seg280 valid280

theorem f281 : PackedForcing.Closed 17 s281 :=
  checked [⟨s280,f280⟩] seg281 valid281

theorem f282 : PackedForcing.Closed 17 s282 :=
  checked [⟨s281,f281⟩] seg282 valid282

theorem f283 : PackedForcing.Closed 17 s283 :=
  checked [⟨s282,f282⟩] seg283 valid283

theorem f284 : PackedForcing.Closed 17 s284 :=
  checked [⟨s283,f283⟩] seg284 valid284

theorem f285 : PackedForcing.Closed 17 s285 :=
  checked [] seg285 valid285

theorem f286 : PackedForcing.Closed 17 s286 :=
  checked [⟨s284,f284⟩,⟨s285,f285⟩] seg286 valid286

theorem f287 : PackedForcing.Closed 17 s287 :=
  checked [⟨s278,f278⟩,⟨s279,f279⟩,⟨s286,f286⟩] seg287 valid287

theorem f288 : PackedForcing.Closed 17 s288 :=
  checked [⟨s266,f266⟩,⟨s279,f279⟩,⟨s278,f278⟩,⟨s287,f287⟩] seg288 valid288

theorem f289 : PackedForcing.Closed 17 s289 :=
  checked [⟨s279,f279⟩,⟨s278,f278⟩,⟨s288,f288⟩] seg289 valid289

theorem f290 : PackedForcing.Closed 17 s290 :=
  checked [⟨s278,f278⟩,⟨s279,f279⟩,⟨s289,f289⟩] seg290 valid290

theorem f291 : PackedForcing.Closed 17 s291 :=
  checked [⟨s266,f266⟩,⟨s279,f279⟩,⟨s290,f290⟩] seg291 valid291

theorem f292 : PackedForcing.Closed 17 s292 :=
  checked [⟨s279,f279⟩,⟨s278,f278⟩,⟨s291,f291⟩] seg292 valid292

theorem f293 : PackedForcing.Closed 17 s293 :=
  checked [⟨s266,f266⟩,⟨s278,f278⟩,⟨s292,f292⟩] seg293 valid293

theorem f294 : PackedForcing.Closed 17 s294 :=
  checked [⟨s266,f266⟩,⟨s293,f293⟩] seg294 valid294

theorem f295 : PackedForcing.Closed 17 s295 :=
  checked [⟨s205,f205⟩,⟨s294,f294⟩] seg295 valid295

theorem f296 : PackedForcing.Closed 17 s296 :=
  checked [⟨s205,f205⟩,⟨s295,f295⟩] seg296 valid296

theorem f297 : PackedForcing.Closed 17 s297 :=
  checked [] seg297 valid297

theorem f298 : PackedForcing.Closed 17 s298 :=
  checked [⟨s297,f297⟩] seg298 valid298

theorem f299 : PackedForcing.Closed 17 s299 :=
  checked [⟨s298,f298⟩] seg299 valid299

theorem f300 : PackedForcing.Closed 17 s300 :=
  checked [] seg300 valid300

theorem f301 : PackedForcing.Closed 17 s301 :=
  checked [⟨s300,f300⟩] seg301 valid301

theorem f302 : PackedForcing.Closed 17 s302 :=
  checked [⟨s299,f299⟩,⟨s301,f301⟩] seg302 valid302

theorem f303 : PackedForcing.Closed 17 s303 :=
  checked [⟨s302,f302⟩] seg303 valid303

theorem f304 : PackedForcing.Closed 17 s304 :=
  checked [⟨s303,f303⟩] seg304 valid304

theorem f305 : PackedForcing.Closed 17 s305 :=
  checked [⟨s304,f304⟩] seg305 valid305

theorem f306 : PackedForcing.Closed 17 s306 :=
  checked [⟨s296,f296⟩,⟨s305,f305⟩] seg306 valid306

theorem f307 : PackedForcing.Closed 17 s307 :=
  checked [] seg307 valid307

theorem f308 : PackedForcing.Closed 17 s308 :=
  checked [] seg308 valid308

theorem f309 : PackedForcing.Closed 17 s309 :=
  checked [⟨s308,f308⟩] seg309 valid309

theorem f310 : PackedForcing.Closed 17 s310 :=
  checked [⟨s309,f309⟩] seg310 valid310

theorem f311 : PackedForcing.Closed 17 s311 :=
  checked [⟨s310,f310⟩] seg311 valid311

theorem f312 : PackedForcing.Closed 17 s312 :=
  checked [] seg312 valid312

theorem f313 : PackedForcing.Closed 17 s313 :=
  checked [⟨s312,f312⟩] seg313 valid313

theorem f314 : PackedForcing.Closed 17 s314 :=
  checked [⟨s313,f313⟩] seg314 valid314

theorem f315 : PackedForcing.Closed 17 s315 :=
  checked [⟨s314,f314⟩] seg315 valid315

theorem f316 : PackedForcing.Closed 17 s316 :=
  checked [⟨s315,f315⟩] seg316 valid316

theorem f317 : PackedForcing.Closed 17 s317 :=
  checked [⟨s316,f316⟩,⟨s311,f311⟩] seg317 valid317

theorem f318 : PackedForcing.Closed 17 s318 :=
  checked [⟨s311,f311⟩,⟨s317,f317⟩] seg318 valid318

theorem f319 : PackedForcing.Closed 17 s319 :=
  checked [⟨s318,f318⟩] seg319 valid319

theorem f320 : PackedForcing.Closed 17 s320 :=
  checked [⟨s319,f319⟩] seg320 valid320

theorem f321 : PackedForcing.Closed 17 s321 :=
  checked [] seg321 valid321

theorem f322 : PackedForcing.Closed 17 s322 :=
  checked [⟨s321,f321⟩] seg322 valid322

theorem f323 : PackedForcing.Closed 17 s323 :=
  checked [⟨s322,f322⟩] seg323 valid323

theorem f324 : PackedForcing.Closed 17 s324 :=
  checked [⟨s323,f323⟩] seg324 valid324

theorem f325 : PackedForcing.Closed 17 s325 :=
  checked [] seg325 valid325

theorem f326 : PackedForcing.Closed 17 s326 :=
  checked [⟨s325,f325⟩] seg326 valid326

theorem f327 : PackedForcing.Closed 17 s327 :=
  checked [⟨s326,f326⟩] seg327 valid327

theorem f328 : PackedForcing.Closed 17 s328 :=
  checked [⟨s327,f327⟩] seg328 valid328

theorem f329 : PackedForcing.Closed 17 s329 :=
  checked [⟨s328,f328⟩] seg329 valid329

theorem f330 : PackedForcing.Closed 17 s330 :=
  checked [⟨s329,f329⟩,⟨s324,f324⟩] seg330 valid330

theorem f331 : PackedForcing.Closed 17 s331 :=
  checked [⟨s324,f324⟩,⟨s330,f330⟩] seg331 valid331

theorem f332 : PackedForcing.Closed 17 s332 :=
  checked [⟨s331,f331⟩] seg332 valid332

theorem f333 : PackedForcing.Closed 17 s333 :=
  checked [⟨s332,f332⟩] seg333 valid333

theorem f334 : PackedForcing.Closed 17 s334 :=
  checked [] seg334 valid334

theorem f335 : PackedForcing.Closed 17 s335 :=
  checked [⟨s334,f334⟩] seg335 valid335

theorem f336 : PackedForcing.Closed 17 s336 :=
  checked [⟨s333,f333⟩,⟨s335,f335⟩] seg336 valid336

theorem f337 : PackedForcing.Closed 17 s337 :=
  checked [] seg337 valid337

theorem f338 : PackedForcing.Closed 17 s338 :=
  checked [⟨s337,f337⟩] seg338 valid338

theorem f339 : PackedForcing.Closed 17 s339 :=
  checked [⟨s338,f338⟩] seg339 valid339

theorem f340 : PackedForcing.Closed 17 s340 :=
  checked [⟨s339,f339⟩] seg340 valid340

theorem f341 : PackedForcing.Closed 17 s341 :=
  checked [] seg341 valid341

theorem f342 : PackedForcing.Closed 17 s342 :=
  checked [⟨s341,f341⟩] seg342 valid342

theorem f343 : PackedForcing.Closed 17 s343 :=
  checked [⟨s342,f342⟩] seg343 valid343

theorem f344 : PackedForcing.Closed 17 s344 :=
  checked [⟨s343,f343⟩] seg344 valid344

theorem f345 : PackedForcing.Closed 17 s345 :=
  checked [⟨s344,f344⟩] seg345 valid345

theorem f346 : PackedForcing.Closed 17 s346 :=
  checked [⟨s345,f345⟩,⟨s340,f340⟩] seg346 valid346

theorem f347 : PackedForcing.Closed 17 s347 :=
  checked [⟨s340,f340⟩,⟨s346,f346⟩] seg347 valid347

theorem f348 : PackedForcing.Closed 17 s348 :=
  checked [] seg348 valid348

theorem f349 : PackedForcing.Closed 17 s349 :=
  checked [⟨s348,f348⟩] seg349 valid349

theorem f350 : PackedForcing.Closed 17 s350 :=
  checked [⟨s349,f349⟩] seg350 valid350

theorem f351 : PackedForcing.Closed 17 s351 :=
  checked [⟨s350,f350⟩] seg351 valid351

theorem f352 : PackedForcing.Closed 17 s352 :=
  checked [] seg352 valid352

theorem f353 : PackedForcing.Closed 17 s353 :=
  checked [⟨s352,f352⟩] seg353 valid353

theorem f354 : PackedForcing.Closed 17 s354 :=
  checked [⟨s353,f353⟩] seg354 valid354

theorem f355 : PackedForcing.Closed 17 s355 :=
  checked [⟨s354,f354⟩] seg355 valid355

theorem f356 : PackedForcing.Closed 17 s356 :=
  checked [⟨s355,f355⟩] seg356 valid356

theorem f357 : PackedForcing.Closed 17 s357 :=
  checked [⟨s356,f356⟩,⟨s351,f351⟩] seg357 valid357

theorem f358 : PackedForcing.Closed 17 s358 :=
  checked [⟨s351,f351⟩,⟨s357,f357⟩] seg358 valid358

theorem f359 : PackedForcing.Closed 17 s359 :=
  checked [⟨s333,f333⟩,⟨s347,f347⟩,⟨s336,f336⟩,⟨s358,f358⟩] seg359 valid359

theorem f360 : PackedForcing.Closed 17 s360 :=
  checked [⟨s333,f333⟩,⟨s336,f336⟩,⟨s347,f347⟩,⟨s359,f359⟩] seg360 valid360

theorem f361 : PackedForcing.Closed 17 s361 :=
  checked [⟨s333,f333⟩,⟨s336,f336⟩,⟨s360,f360⟩] seg361 valid361

theorem f362 : PackedForcing.Closed 17 s362 :=
  checked [⟨s320,f320⟩,⟨s333,f333⟩,⟨s361,f361⟩] seg362 valid362

theorem f363 : PackedForcing.Closed 17 s363 :=
  checked [⟨s333,f333⟩,⟨s362,f362⟩] seg363 valid363

theorem f364 : PackedForcing.Closed 17 s364 :=
  checked [⟨s320,f320⟩,⟨s363,f363⟩] seg364 valid364

theorem f365 : PackedForcing.Closed 17 s365 :=
  checked [⟨s364,f364⟩] seg365 valid365

theorem f366 : PackedForcing.Closed 17 s366 :=
  checked [⟨s365,f365⟩] seg366 valid366

theorem f367 : PackedForcing.Closed 17 s367 :=
  checked [] seg367 valid367

theorem f368 : PackedForcing.Closed 17 s368 :=
  checked [⟨s367,f367⟩] seg368 valid368

theorem f369 : PackedForcing.Closed 17 s369 :=
  checked [⟨s368,f368⟩] seg369 valid369

theorem f370 : PackedForcing.Closed 17 s370 :=
  checked [⟨s369,f369⟩] seg370 valid370

theorem f371 : PackedForcing.Closed 17 s371 :=
  checked [] seg371 valid371

theorem f372 : PackedForcing.Closed 17 s372 :=
  checked [⟨s371,f371⟩] seg372 valid372

theorem f373 : PackedForcing.Closed 17 s373 :=
  checked [⟨s370,f370⟩,⟨s372,f372⟩] seg373 valid373

theorem f374 : PackedForcing.Closed 17 s374 :=
  checked [⟨s366,f366⟩,⟨s370,f370⟩,⟨s373,f373⟩] seg374 valid374

theorem f375 : PackedForcing.Closed 17 s375 :=
  checked [⟨s370,f370⟩,⟨s374,f374⟩] seg375 valid375

theorem f376 : PackedForcing.Closed 17 s376 :=
  checked [⟨s375,f375⟩] seg376 valid376

theorem f377 : PackedForcing.Closed 17 s377 :=
  checked [⟨s376,f376⟩] seg377 valid377

theorem f378 : PackedForcing.Closed 17 s378 :=
  checked [] seg378 valid378

theorem f379 : PackedForcing.Closed 17 s379 :=
  checked [] seg379 valid379

theorem f380 : PackedForcing.Closed 17 s380 :=
  checked [⟨s379,f379⟩] seg380 valid380

theorem f381 : PackedForcing.Closed 17 s381 :=
  checked [⟨s377,f377⟩,⟨s380,f380⟩] seg381 valid381

theorem f382 : PackedForcing.Closed 17 s382 :=
  checked [⟨s366,f366⟩,⟨s381,f381⟩] seg382 valid382

theorem f383 : PackedForcing.Closed 17 s383 :=
  checked [⟨s382,f382⟩] seg383 valid383

theorem f384 : PackedForcing.Closed 17 s384 :=
  checked [⟨s366,f366⟩,⟨s383,f383⟩] seg384 valid384

theorem f385 : PackedForcing.Closed 17 s385 :=
  checked [⟨s378,f378⟩,⟨s384,f384⟩] seg385 valid385

theorem f386 : PackedForcing.Closed 17 s386 :=
  checked [⟨s385,f385⟩] seg386 valid386

theorem f387 : PackedForcing.Closed 17 s387 :=
  checked [⟨s377,f377⟩,⟨s385,f385⟩,⟨s386,f386⟩] seg387 valid387

theorem f388 : PackedForcing.Closed 17 s388 :=
  checked [⟨s377,f377⟩,⟨s387,f387⟩] seg388 valid388

theorem f389 : PackedForcing.Closed 17 s389 :=
  checked [⟨s366,f366⟩,⟨s377,f377⟩,⟨s388,f388⟩] seg389 valid389

theorem f390 : PackedForcing.Closed 17 s390 :=
  checked [⟨s377,f377⟩,⟨s389,f389⟩] seg390 valid390

theorem f391 : PackedForcing.Closed 17 s391 :=
  checked [⟨s366,f366⟩,⟨s377,f377⟩,⟨s390,f390⟩] seg391 valid391

theorem f392 : PackedForcing.Closed 17 s392 :=
  checked [⟨s377,f377⟩,⟨s391,f391⟩] seg392 valid392

theorem f393 : PackedForcing.Closed 17 s393 :=
  checked [⟨s377,f377⟩,⟨s392,f392⟩] seg393 valid393

end ErdosGyarfas.Rows.K17
