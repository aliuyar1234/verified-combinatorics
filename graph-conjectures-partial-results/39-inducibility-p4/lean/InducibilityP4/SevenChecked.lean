import InducibilityP4.SevenHosts000

import InducibilityP4.SevenHosts008

import InducibilityP4.SevenHosts016

import InducibilityP4.SevenHosts024

import InducibilityP4.SevenHosts032

import InducibilityP4.SevenHosts040

import InducibilityP4.SevenHosts048

import InducibilityP4.SevenHosts056

import InducibilityP4.SevenHosts064

import InducibilityP4.SevenHosts072

import InducibilityP4.SevenHosts080

import InducibilityP4.SevenHosts088

import InducibilityP4.SevenHosts096

import InducibilityP4.SevenHosts104

import InducibilityP4.SevenHosts112

import InducibilityP4.SevenHosts120

import InducibilityP4.SevenHosts128

import InducibilityP4.SevenHosts136

import InducibilityP4.SevenHosts144

import InducibilityP4.SevenHosts152

import InducibilityP4.SevenHosts160

import InducibilityP4.SevenHosts168

import InducibilityP4.SevenHosts176

import InducibilityP4.SevenHosts184

import InducibilityP4.SevenHosts192

import InducibilityP4.SevenHosts200

import InducibilityP4.SevenHosts208

import InducibilityP4.SevenHosts216

import InducibilityP4.SevenHosts224

import InducibilityP4.SevenHosts232

import InducibilityP4.SevenHosts240

import InducibilityP4.SevenHosts248

import InducibilityP4.SevenHosts256

import InducibilityP4.SevenHosts264

import InducibilityP4.SevenHosts272

import InducibilityP4.SevenHosts280

import InducibilityP4.SevenHosts288

import InducibilityP4.SevenHosts296

import InducibilityP4.SevenHosts304

import InducibilityP4.SevenHosts312

import InducibilityP4.SevenHosts320

import InducibilityP4.SevenHosts328

import InducibilityP4.SevenHosts336

import InducibilityP4.SevenHosts344

import InducibilityP4.SevenHosts352

import InducibilityP4.SevenHosts360

import InducibilityP4.SevenHosts368

import InducibilityP4.SevenHosts376

import InducibilityP4.SevenHosts384

import InducibilityP4.SevenHosts392

import InducibilityP4.SevenHosts400

import InducibilityP4.SevenHosts408

import InducibilityP4.SevenHosts416

import InducibilityP4.SevenHosts424

import InducibilityP4.SevenHosts432

import InducibilityP4.SevenHosts440

import InducibilityP4.SevenHosts448

import InducibilityP4.SevenHosts456

import InducibilityP4.SevenHosts464

import InducibilityP4.SevenHosts472

import InducibilityP4.SevenHosts480

import InducibilityP4.SevenHosts488

import InducibilityP4.SevenHosts496

import InducibilityP4.SevenHosts504

import InducibilityP4.SevenHosts512

import InducibilityP4.SevenHosts520

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

private def verified : Array {m : Nat // value (Canon.graph 7 m) ≤ ub} := #[
  ⟨0, check0⟩,
  ⟨1, check1⟩,
  ⟨3, check2⟩,
  ⟨7, check3⟩,
  ⟨11, check4⟩,
  ⟨12, check5⟩,
  ⟨13, check6⟩,
  ⟨15, check7⟩,
  ⟨30, check8⟩,
  ⟨31, check9⟩,
  ⟨63, check10⟩,
  ⟨75, check11⟩,
  ⟨76, check12⟩,
  ⟨77, check13⟩,
  ⟨79, check14⟩,
  ⟨86, check15⟩,
  ⟨87, check16⟩,
  ⟨94, check17⟩,
  ⟨95, check18⟩,
  ⟨116, check19⟩,
  ⟨117, check20⟩,
  ⟨119, check21⟩,
  ⟨127, check22⟩,
  ⟨222, check23⟩,
  ⟨223, check24⟩,
  ⟨235, check25⟩,
  ⟨236, check26⟩,
  ⟨237, check27⟩,
  ⟨239, check28⟩,
  ⟨254, check29⟩,
  ⟨255, check30⟩,
  ⟨507, check31⟩,
  ⟨511, check32⟩,
  ⟨1023, check33⟩,
  ⟨1099, check34⟩,
  ⟨1100, check35⟩,
  ⟨1101, check36⟩,
  ⟨1103, check37⟩,
  ⟨1108, check38⟩,
  ⟨1109, check39⟩,
  ⟨1110, check40⟩,
  ⟨1111, check41⟩,
  ⟨1118, check42⟩,
  ⟨1119, check43⟩,
  ⟨1140, check44⟩,
  ⟨1141, check45⟩,
  ⟨1143, check46⟩,
  ⟨1151, check47⟩,
  ⟨1182, check48⟩,
  ⟨1183, check49⟩,
  ⟨1184, check50⟩,
  ⟨1185, check51⟩,
  ⟨1187, check52⟩,
  ⟨1191, check53⟩,
  ⟨1194, check54⟩,
  ⟨1195, check55⟩,
  ⟨1196, check56⟩,
  ⟨1197, check57⟩,
  ⟨1198, check58⟩,
  ⟨1199, check59⟩,
  ⟨1214, check60⟩,
  ⟨1215, check61⟩,
  ⟨1246, check62⟩,
  ⟨1247, check63⟩,
  ⟨1259, check64⟩,
  ⟨1260, check65⟩,
  ⟨1261, check66⟩,
  ⟨1263, check67⟩,
  ⟨1268, check68⟩,
  ⟨1269, check69⟩,
  ⟨1270, check70⟩,
  ⟨1271, check71⟩,
  ⟨1278, check72⟩,
  ⟨1279, check73⟩,
  ⟨1456, check74⟩,
  ⟨1457, check75⟩,
  ⟨1459, check76⟩,
  ⟨1460, check77⟩,
  ⟨1461, check78⟩,
  ⟨1463, check79⟩,
  ⟨1465, check80⟩,
  ⟨1467, check81⟩,
  ⟨1468, check82⟩,
  ⟨1469, check83⟩,
  ⟨1471, check84⟩,
  ⟨1531, check85⟩,
  ⟨1532, check86⟩,
  ⟨1533, check87⟩,
  ⟨1535, check88⟩,
  ⟨1972, check89⟩,
  ⟨1973, check90⟩,
  ⟨1975, check91⟩,
  ⟨1983, check92⟩,
  ⟨2047, check93⟩,
  ⟨3294, check94⟩,
  ⟨3295, check95⟩,
  ⟨3306, check96⟩,
  ⟨3307, check97⟩,
  ⟨3308, check98⟩,
  ⟨3309, check99⟩,
  ⟨3310, check100⟩,
  ⟨3311, check101⟩,
  ⟨3326, check102⟩,
  ⟨3327, check103⟩,
  ⟨3440, check104⟩,
  ⟨3441, check105⟩,
  ⟨3443, check106⟩,
  ⟨3447, check107⟩,
  ⟨3448, check108⟩,
  ⟨3449, check109⟩,
  ⟨3451, check110⟩,
  ⟨3452, check111⟩,
  ⟨3453, check112⟩,
  ⟨3455, check113⟩,
  ⟨3576, check114⟩,
  ⟨3577, check115⟩,
  ⟨3578, check116⟩,
  ⟨3579, check117⟩,
  ⟨3582, check118⟩,
  ⟨3583, check119⟩,
  ⟨3873, check120⟩,
  ⟨3875, check121⟩,
  ⟨3879, check122⟩,
  ⟨3885, check123⟩,
  ⟨3887, check124⟩,
  ⟨3903, check125⟩,
  ⟨3947, check126⟩,
  ⟨3948, check127⟩,
  ⟨3949, check128⟩,
  ⟨3950, check129⟩,
  ⟨3951, check130⟩,
  ⟨3958, check131⟩,
  ⟨3959, check132⟩,
  ⟨3966, check133⟩,
  ⟨3967, check134⟩,
  ⟨4094, check135⟩,
  ⟨4095, check136⟩,
  ⟨7672, check137⟩,
  ⟨7673, check138⟩,
  ⟨7675, check139⟩,
  ⟨7679, check140⟩,
  ⟨7902, check141⟩,
  ⟨7903, check142⟩,
  ⟨7915, check143⟩,
  ⟨7916, check144⟩,
  ⟨7917, check145⟩,
  ⟨7919, check146⟩,
  ⟨7934, check147⟩,
  ⟨7935, check148⟩,
  ⟨8185, check149⟩,
  ⟨8187, check150⟩,
  ⟨8191, check151⟩,
  ⟨16350, check152⟩,
  ⟨16351, check153⟩,
  ⟨16383, check154⟩,
  ⟨32767, check155⟩,
  ⟨33868, check156⟩,
  ⟨33869, check157⟩,
  ⟨33876, check158⟩,
  ⟨33877, check159⟩,
  ⟨33878, check160⟩,
  ⟨33879, check161⟩,
  ⟨33886, check162⟩,
  ⟨33908, check163⟩,
  ⟨33909, check164⟩,
  ⟨33911, check165⟩,
  ⟨33942, check166⟩,
  ⟨33943, check167⟩,
  ⟨33950, check168⟩,
  ⟨33951, check169⟩,
  ⟨33952, check170⟩,
  ⟨33953, check171⟩,
  ⟨33955, check172⟩,
  ⟨33956, check173⟩,
  ⟨33957, check174⟩,
  ⟨33959, check175⟩,
  ⟨33962, check176⟩,
  ⟨33963, check177⟩,
  ⟨33964, check178⟩,
  ⟨33965, check179⟩,
  ⟨33966, check180⟩,
  ⟨33967, check181⟩,
  ⟨33972, check182⟩,
  ⟨33973, check183⟩,
  ⟨33974, check184⟩,
  ⟨33975, check185⟩,
  ⟨33982, check186⟩,
  ⟨33983, check187⟩,
  ⟨34014, check188⟩,
  ⟨34028, check189⟩,
  ⟨34029, check190⟩,
  ⟨34036, check191⟩,
  ⟨34037, check192⟩,
  ⟨34038, check193⟩,
  ⟨34039, check194⟩,
  ⟨34046, check195⟩,
  ⟨34224, check196⟩,
  ⟨34225, check197⟩,
  ⟨34227, check198⟩,
  ⟨34228, check199⟩,
  ⟨34229, check200⟩,
  ⟨34231, check201⟩,
  ⟨34233, check202⟩,
  ⟨34235, check203⟩,
  ⟨34236, check204⟩,
  ⟨34237, check205⟩,
  ⟨34239, check206⟩,
  ⟨34300, check207⟩,
  ⟨34301, check208⟩,
  ⟨34740, check209⟩,
  ⟨34741, check210⟩,
  ⟨34743, check211⟩,
  ⟨34751, check212⟩,
  ⟨35038, check213⟩,
  ⟨35039, check214⟩,
  ⟨35040, check215⟩,
  ⟨35041, check216⟩,
  ⟨35042, check217⟩,
  ⟨35043, check218⟩,
  ⟨35046, check219⟩,
  ⟨35047, check220⟩,
  ⟨35050, check221⟩,
  ⟨35051, check222⟩,
  ⟨35052, check223⟩,
  ⟨35053, check224⟩,
  ⟨35054, check225⟩,
  ⟨35055, check226⟩,
  ⟨35070, check227⟩,
  ⟨35071, check228⟩,
  ⟨35128, check229⟩,
  ⟨35129, check230⟩,
  ⟨35131, check231⟩,
  ⟨35135, check232⟩,
  ⟨35176, check233⟩,
  ⟨35177, check234⟩,
  ⟨35178, check235⟩,
  ⟨35179, check236⟩,
  ⟨35180, check237⟩,
  ⟨35181, check238⟩,
  ⟨35182, check239⟩,
  ⟨35183, check240⟩,
  ⟨35184, check241⟩,
  ⟨35185, check242⟩,
  ⟨35186, check243⟩,
  ⟨35187, check244⟩,
  ⟨35190, check245⟩,
  ⟨35191, check246⟩,
  ⟨35192, check247⟩,
  ⟨35193, check248⟩,
  ⟨35194, check249⟩,
  ⟨35195, check250⟩,
  ⟨35196, check251⟩,
  ⟨35197, check252⟩,
  ⟨35198, check253⟩,
  ⟨35199, check254⟩,
  ⟨35320, check255⟩,
  ⟨35321, check256⟩,
  ⟨35322, check257⟩,
  ⟨35323, check258⟩,
  ⟨35326, check259⟩,
  ⟨35616, check260⟩,
  ⟨35617, check261⟩,
  ⟨35618, check262⟩,
  ⟨35619, check263⟩,
  ⟨35622, check264⟩,
  ⟨35623, check265⟩,
  ⟨35626, check266⟩,
  ⟨35627, check267⟩,
  ⟨35628, check268⟩,
  ⟨35629, check269⟩,
  ⟨35630, check270⟩,
  ⟨35631, check271⟩,
  ⟨35646, check272⟩,
  ⟨35647, check273⟩,
  ⟨35690, check274⟩,
  ⟨35691, check275⟩,
  ⟨35692, check276⟩,
  ⟨35693, check277⟩,
  ⟨35694, check278⟩,
  ⟨35695, check279⟩,
  ⟨35702, check280⟩,
  ⟨35703, check281⟩,
  ⟨35710, check282⟩,
  ⟨35711, check283⟩,
  ⟨35838, check284⟩,
  ⟨36062, check285⟩,
  ⟨36074, check286⟩,
  ⟨36076, check287⟩,
  ⟨36077, check288⟩,
  ⟨36078, check289⟩,
  ⟨36084, check290⟩,
  ⟨36085, check291⟩,
  ⟨36086, check292⟩,
  ⟨36094, check293⟩,
  ⟨36208, check294⟩,
  ⟨36209, check295⟩,
  ⟨36211, check296⟩,
  ⟨36212, check297⟩,
  ⟨36213, check298⟩,
  ⟨36215, check299⟩,
  ⟨36216, check300⟩,
  ⟨36217, check301⟩,
  ⟨36220, check302⟩,
  ⟨36221, check303⟩,
  ⟨36272, check304⟩,
  ⟨36273, check305⟩,
  ⟨36274, check306⟩,
  ⟨36275, check307⟩,
  ⟨36276, check308⟩,
  ⟨36277, check309⟩,
  ⟨36278, check310⟩,
  ⟨36279, check311⟩,
  ⟨36280, check312⟩,
  ⟨36281, check313⟩,
  ⟨36282, check314⟩,
  ⟨36283, check315⟩,
  ⟨36284, check316⟩,
  ⟨36285, check317⟩,
  ⟨36286, check318⟩,
  ⟨36344, check319⟩,
  ⟨36345, check320⟩,
  ⟨36346, check321⟩,
  ⟨36348, check322⟩,
  ⟨36350, check323⟩,
  ⟨36641, check324⟩,
  ⟨36643, check325⟩,
  ⟨36644, check326⟩,
  ⟨36645, check327⟩,
  ⟨36646, check328⟩,
  ⟨36647, check329⟩,
  ⟨36651, check330⟩,
  ⟨36652, check331⟩,
  ⟨36653, check332⟩,
  ⟨36654, check333⟩,
  ⟨36655, check334⟩,
  ⟨36660, check335⟩,
  ⟨36661, check336⟩,
  ⟨36662, check337⟩,
  ⟨36663, check338⟩,
  ⟨36670, check339⟩,
  ⟨36716, check340⟩,
  ⟨36717, check341⟩,
  ⟨36718, check342⟩,
  ⟨36724, check343⟩,
  ⟨36725, check344⟩,
  ⟨36726, check345⟩,
  ⟨36727, check346⟩,
  ⟨36734, check347⟩,
  ⟨36788, check348⟩,
  ⟨36789, check349⟩,
  ⟨36790, check350⟩,
  ⟨36798, check351⟩,
  ⟨36862, check352⟩,
  ⟨39344, check353⟩,
  ⟨39345, check354⟩,
  ⟨39347, check355⟩,
  ⟨39348, check356⟩,
  ⟨39352, check357⟩,
  ⟨39353, check358⟩,
  ⟨39355, check359⟩,
  ⟨39356, check360⟩,
  ⟨39416, check361⟩,
  ⟨39417, check362⟩,
  ⟨39419, check363⟩,
  ⟨39420, check364⟩,
  ⟨39572, check365⟩,
  ⟨39573, check366⟩,
  ⟨39574, check367⟩,
  ⟨39575, check368⟩,
  ⟨39582, check369⟩,
  ⟨39583, check370⟩,
  ⟨39584, check371⟩,
  ⟨39585, check372⟩,
  ⟨39587, check373⟩,
  ⟨39588, check374⟩,
  ⟨39589, check375⟩,
  ⟨39591, check376⟩,
  ⟨39594, check377⟩,
  ⟨39595, check378⟩,
  ⟨39596, check379⟩,
  ⟨39597, check380⟩,
  ⟨39598, check381⟩,
  ⟨39599, check382⟩,
  ⟨39604, check383⟩,
  ⟨39605, check384⟩,
  ⟨39606, check385⟩,
  ⟨39614, check386⟩,
  ⟨39644, check387⟩,
  ⟨39646, check388⟩,
  ⟨39657, check389⟩,
  ⟨39659, check390⟩,
  ⟨39660, check391⟩,
  ⟨39661, check392⟩,
  ⟨39664, check393⟩,
  ⟨39665, check394⟩,
  ⟨39666, check395⟩,
  ⟨39667, check396⟩,
  ⟨39668, check397⟩,
  ⟨39669, check398⟩,
  ⟨39670, check399⟩,
  ⟨39673, check400⟩,
  ⟨39674, check401⟩,
  ⟨39676, check402⟩,
  ⟨39678, check403⟩,
  ⟨39856, check404⟩,
  ⟨39857, check405⟩,
  ⟨39859, check406⟩,
  ⟨39860, check407⟩,
  ⟨39864, check408⟩,
  ⟨39865, check409⟩,
  ⟨39867, check410⟩,
  ⟨39868, check411⟩,
  ⟨39928, check412⟩,
  ⟨39929, check413⟩,
  ⟨39932, check414⟩,
  ⟨40440, check415⟩,
  ⟨40444, check416⟩,
  ⟨40670, check417⟩,
  ⟨40684, check418⟩,
  ⟨40692, check419⟩,
  ⟨40694, check420⟩,
  ⟨40880, check421⟩,
  ⟨40881, check422⟩,
  ⟨40883, check423⟩,
  ⟨40884, check424⟩,
  ⟨40888, check425⟩,
  ⟨40889, check426⟩,
  ⟨40892, check427⟩,
  ⟨40952, check428⟩,
  ⟨40956, check429⟩,
  ⟨48020, check430⟩,
  ⟨48022, check431⟩,
  ⟨48030, check432⟩,
  ⟨48052, check433⟩,
  ⟨48086, check434⟩,
  ⟨48094, check435⟩,
  ⟨48116, check436⟩,
  ⟨49140, check437⟩,
  ⟨64436, check438⟩,
  ⟨101612, check439⟩,
  ⟨101736, check440⟩,
  ⟨101740, check441⟩,
  ⟨101744, check442⟩,
  ⟨101745, check443⟩,
  ⟨101746, check444⟩,
  ⟨101750, check445⟩,
  ⟨101752, check446⟩,
  ⟨101756, check447⟩,
  ⟨101880, check448⟩,
  ⟨102176, check449⟩,
  ⟨102177, check450⟩,
  ⟨102178, check451⟩,
  ⟨102179, check452⟩,
  ⟨102182, check453⟩,
  ⟨102183, check454⟩,
  ⟨102186, check455⟩,
  ⟨102188, check456⟩,
  ⟨102189, check457⟩,
  ⟨102190, check458⟩,
  ⟨102252, check459⟩,
  ⟨102262, check460⟩,
  ⟨103864, check461⟩,
  ⟨103865, check462⟩,
  ⟨103928, check463⟩,
  ⟨103932, check464⟩,
  ⟨104012, check465⟩,
  ⟨104020, check466⟩,
  ⟨104021, check467⟩,
  ⟨104022, check468⟩,
  ⟨104052, check469⟩,
  ⟨104053, check470⟩,
  ⟨104082, check471⟩,
  ⟨104083, check472⟩,
  ⟨104086, check473⟩,
  ⟨104094, check474⟩,
  ⟨104096, check475⟩,
  ⟨104097, check476⟩,
  ⟨104099, check477⟩,
  ⟨104100, check478⟩,
  ⟨104101, check479⟩,
  ⟨104103, check480⟩,
  ⟨104106, check481⟩,
  ⟨104108, check482⟩,
  ⟨104109, check483⟩,
  ⟨104110, check484⟩,
  ⟨104114, check485⟩,
  ⟨104115, check486⟩,
  ⟨104118, check487⟩,
  ⟨104156, check488⟩,
  ⟨104168, check489⟩,
  ⟨104172, check490⟩,
  ⟨104176, check491⟩,
  ⟨104177, check492⟩,
  ⟨104178, check493⟩,
  ⟨104180, check494⟩,
  ⟨104182, check495⟩,
  ⟨104184, check496⟩,
  ⟨104368, check497⟩,
  ⟨104369, check498⟩,
  ⟨104371, check499⟩,
  ⟨104376, check500⟩,
  ⟨105976, check501⟩,
  ⟨106208, check502⟩,
  ⟨106210, check503⟩,
  ⟨106214, check504⟩,
  ⟨106220, check505⟩,
  ⟨106273, check506⟩,
  ⟨106274, check507⟩,
  ⟨106280, check508⟩,
  ⟨106281, check509⟩,
  ⟨106284, check510⟩,
  ⟨106296, check511⟩,
  ⟨106344, check512⟩,
  ⟨106348, check513⟩,
  ⟨106352, check514⟩,
  ⟨111564, check515⟩,
  ⟨111585, check516⟩,
  ⟨112468, check517⟩,
  ⟨112481, check518⟩,
  ⟨112524, check519⟩,
  ⟨112545, check520⟩,
  ⟨127777, check521⟩]

private theorem aligned : ∀ i : Fin Canon.hosts7.count,
    (verified[i.val]?).map Subtype.val = some (Canon.field Canon.hosts7.codes 21 i.val) := by decide +kernel

theorem checked (i : Fin Canon.hosts7.count) : value (Canon.hosts7.host i) ≤ ub := by
  obtain ⟨⟨m,hm⟩,_,e⟩ := Option.map_eq_some_iff.mp (aligned i)
  change m = Canon.field Canon.hosts7.codes 21 i.val at e
  change value (Canon.graph 7 (Canon.field Canon.hosts7.codes 21 i.val)) ≤ ub
  exact e ▸ hm

end InducibilityP4.Seven.Hosts
