import KotzigP1F.Checker

open KotzigP1F KotzigP1F.Solution
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def table : MateTable 28 := packedTable 28 6 #[
83137663583406934626309838050770987000413158231002613793064437682759554861723718490638023936451636470,
85352995702204910267402066468936019262301479261087961056181193781305508588214910812540688164586474922,
87560314430059402873284777660116806509323228059013323908117397152444662566689200484693428492318501599,
89801588818726734206851120973212017202416111707643577627429396724733720005737951607275468736828196868,
92028774774632732187797404742873251099204803918205102173684708058691385789413556994820739615650353513,
94242421080991104628365264967658263574419417814537519012029345709624025482712147273577538636606892724,
96444825750200585651584307621232035177788528654992600352253578252004692723803608247785696322209627494,
98679182518759786744673252949281883056782645250749822358341437434175729758511893856160584661870840258,
100907926091216998512684575247030106364982886379731592681924116967412317157542725013688807497713221850,
103119183038894231559172132018287405623944100601645358671790800999203750620935010106720550097997022952,
105339097155618585048341189000884917285164066944848506131986467659834432183417914728449336776796260949,
107566257410132052076700158182336958474340392709188844693036197480457362496241145019353375974905783698,
109778709385128625829446580045582197636157983697649769913157560811894073354949179991937305536342357213,
112006753536808538440034579574214489249095718139472638379071853130822382639359682601120170116143728524,
114241590926559045602676983216494528255725057483515290116567360603381528774607282759349152265213965144,
116466392807906741113813173416558145572581377555791225557901858434001892251889798837856141788900812401,
553606932793168715216982727673599174334073201423553259501992514855966779853509335960575823511923895,
2793504262789303374594428303177665653137608095408194068167187923984147549373124838799149922897575373,
5000910048861327875321782313077525922217198147732166152496127886553332816356621846867501101182317488,
7213580370902821372393074266882452915616414598324282247058851428079717571116925367937569728734493782,
9455598861790864128845383026246844119569002761492832365568881261240710090522771901794867558408725957,
11662055774672924050256118051072367018717911980761497496670066123992150898731099893677888534347612588,
13882349797679298140535017017657396448356358631924058479315604744447412502246135825998136008073575248,
16099648261698680442499369385467651064115030546235484770337872635896777696590939935113128069975696462,
18330285705998995660242661515484594594569978936220529463364120573890754245300318756843203831061619654,
20560223073910653454880089744261807819745539960374490775264463942397083692948239266970207874251030999,
22779531345522970732060548639504217129967191065610914784700204846244191828082590286712453532502754855,
25002093305472186118361377137474986892767750268105762914154871860050169947895485566616517224142576163,
27227836563534473120455938124777407625144291939960270796937142973218067990588417439955740618503395621,
29452128145384936062994026482047759762816119995946386317345235555259597171342380037032655340301867437,
31651856994831794309461452795046847353499630037366837505573210276746974455175122798098264601369672627,
33885847301453144710889963021754923938465371047461337717243369724084190584488886995289628918035971338,
36091137309887912332153107007673662814107756202854718744211612083112476016106426656717982083351532258,
38339276825991782895340430684503994156682146299142552994322823146939825604689324403021561304826562755,
40532709809379809988778973655447214887419302753621839389318460836460294334983678030541219729071554869,
42768527191546644844988892460150643417104908660527766901353032711571806846599411437818903381891371009,
44988222657168213888307224395875768151039330932784979733620823695254783873930937954707321527318614172,
47201389241134807746113607135950828440899710750429272597514081344469758073977854263119841506303162201,
49440992702654539028293405869304613165373103510002663580442596888810203480974760931955837932431074953,
51663766698838337404430799716259108708105189380054876954781869838398924655422935624904466515260977835,
53868904483339194638264722518922036258324888670467532285265176276034187933944829724479270033286019886,
56107301667672806962489401617904692044605107160787051093074623133990991707123057107126998712638954447,
58321225509094041535680062769600113344875814761042401242494874876482485223982956093915934982191907887,
60540941862561729096297303978187948358333606591317672466786507104473534398060305572416639373546953761,
62755445268679908061204700574988669491138966933820440178248448261789049131002140115871554366050343070,
64978077970176882512026930281669598681958838326350937531525088076295402916870981784326969539401758673,
67208348687295749523971500452378708291347538439183326484739253370675272507323537605235900559102444691,
69414815515594714498231960146646328136038201409326324783488648987690409359354736299491155977458496804,
71635744125282522416731687232183036977276667215987693887242253850640462186914879935734109558333856072,
73859480344307603799616902307146272019969276639529475386473597039724750919700510569889201509061255751,
76092024596070638171271303786198907643639215450482657776218092434032447256560393549506044861909606923,
78307294342964117061873825529153485127828633668817324022771896833199317127928172137151279442770563872,
80544788848176495617085339223228927802906725098457718611058270218888186480491568104245514482783672404,
82768767047929093829022944978497742972129579294705785510567515098128139560498849082242092192126084466,
120005303414560427120917546724946290683140393958627806059335821583928294351684266344959540997691922203]
private theorem col0 : verifyColumn (by decide) table 0 = true := by decide +kernel
private theorem col1 : verifyColumn (by decide) table 1 = true := by decide +kernel
private theorem col2 : verifyColumn (by decide) table 2 = true := by decide +kernel
private theorem col3 : verifyColumn (by decide) table 3 = true := by decide +kernel
private theorem col4 : verifyColumn (by decide) table 4 = true := by decide +kernel
private theorem col5 : verifyColumn (by decide) table 5 = true := by decide +kernel
private theorem col6 : verifyColumn (by decide) table 6 = true := by decide +kernel
private theorem col7 : verifyColumn (by decide) table 7 = true := by decide +kernel
private theorem col8 : verifyColumn (by decide) table 8 = true := by decide +kernel
private theorem col9 : verifyColumn (by decide) table 9 = true := by decide +kernel
private theorem col10 : verifyColumn (by decide) table 10 = true := by decide +kernel
private theorem col11 : verifyColumn (by decide) table 11 = true := by decide +kernel
private theorem col12 : verifyColumn (by decide) table 12 = true := by decide +kernel
private theorem col13 : verifyColumn (by decide) table 13 = true := by decide +kernel
private theorem col14 : verifyColumn (by decide) table 14 = true := by decide +kernel
private theorem col15 : verifyColumn (by decide) table 15 = true := by decide +kernel
private theorem col16 : verifyColumn (by decide) table 16 = true := by decide +kernel
private theorem col17 : verifyColumn (by decide) table 17 = true := by decide +kernel
private theorem col18 : verifyColumn (by decide) table 18 = true := by decide +kernel
private theorem col19 : verifyColumn (by decide) table 19 = true := by decide +kernel
private theorem col20 : verifyColumn (by decide) table 20 = true := by decide +kernel
private theorem col21 : verifyColumn (by decide) table 21 = true := by decide +kernel
private theorem col22 : verifyColumn (by decide) table 22 = true := by decide +kernel
private theorem col23 : verifyColumn (by decide) table 23 = true := by decide +kernel
private theorem col24 : verifyColumn (by decide) table 24 = true := by decide +kernel
private theorem col25 : verifyColumn (by decide) table 25 = true := by decide +kernel
private theorem col26 : verifyColumn (by decide) table 26 = true := by decide +kernel
private theorem col27 : verifyColumn (by decide) table 27 = true := by decide +kernel
private theorem col28 : verifyColumn (by decide) table 28 = true := by decide +kernel
private theorem col29 : verifyColumn (by decide) table 29 = true := by decide +kernel
private theorem col30 : verifyColumn (by decide) table 30 = true := by decide +kernel
private theorem col31 : verifyColumn (by decide) table 31 = true := by decide +kernel
private theorem col32 : verifyColumn (by decide) table 32 = true := by decide +kernel
private theorem col33 : verifyColumn (by decide) table 33 = true := by decide +kernel
private theorem col34 : verifyColumn (by decide) table 34 = true := by decide +kernel
private theorem col35 : verifyColumn (by decide) table 35 = true := by decide +kernel
private theorem col36 : verifyColumn (by decide) table 36 = true := by decide +kernel
private theorem col37 : verifyColumn (by decide) table 37 = true := by decide +kernel
private theorem col38 : verifyColumn (by decide) table 38 = true := by decide +kernel
private theorem col39 : verifyColumn (by decide) table 39 = true := by decide +kernel
private theorem col40 : verifyColumn (by decide) table 40 = true := by decide +kernel
private theorem col41 : verifyColumn (by decide) table 41 = true := by decide +kernel
private theorem col42 : verifyColumn (by decide) table 42 = true := by decide +kernel
private theorem col43 : verifyColumn (by decide) table 43 = true := by decide +kernel
private theorem col44 : verifyColumn (by decide) table 44 = true := by decide +kernel
private theorem col45 : verifyColumn (by decide) table 45 = true := by decide +kernel
private theorem col46 : verifyColumn (by decide) table 46 = true := by decide +kernel
private theorem col47 : verifyColumn (by decide) table 47 = true := by decide +kernel
private theorem col48 : verifyColumn (by decide) table 48 = true := by decide +kernel
private theorem col49 : verifyColumn (by decide) table 49 = true := by decide +kernel
private theorem col50 : verifyColumn (by decide) table 50 = true := by decide +kernel
private theorem col51 : verifyColumn (by decide) table 51 = true := by decide +kernel
private theorem col52 : verifyColumn (by decide) table 52 = true := by decide +kernel
private theorem col53 : verifyColumn (by decide) table 53 = true := by decide +kernel
private theorem col54 : verifyColumn (by decide) table 54 = true := by decide +kernel
private theorem col55 : verifyColumn (by decide) table 55 = true := by decide +kernel
private theorem row0 : verifyPairRow (by decide) table 0 = true := by decide +kernel
private theorem row1 : verifyPairRow (by decide) table 1 = true := by decide +kernel
private theorem row2 : verifyPairRow (by decide) table 2 = true := by decide +kernel
private theorem row3 : verifyPairRow (by decide) table 3 = true := by decide +kernel
private theorem row4 : verifyPairRow (by decide) table 4 = true := by decide +kernel
private theorem row5 : verifyPairRow (by decide) table 5 = true := by decide +kernel
private theorem row6 : verifyPairRow (by decide) table 6 = true := by decide +kernel
private theorem row7 : verifyPairRow (by decide) table 7 = true := by decide +kernel
private theorem row8 : verifyPairRow (by decide) table 8 = true := by decide +kernel
private theorem row9 : verifyPairRow (by decide) table 9 = true := by decide +kernel
private theorem row10 : verifyPairRow (by decide) table 10 = true := by decide +kernel
private theorem row11 : verifyPairRow (by decide) table 11 = true := by decide +kernel
private theorem row12 : verifyPairRow (by decide) table 12 = true := by decide +kernel
private theorem row13 : verifyPairRow (by decide) table 13 = true := by decide +kernel
private theorem row14 : verifyPairRow (by decide) table 14 = true := by decide +kernel
private theorem row15 : verifyPairRow (by decide) table 15 = true := by decide +kernel
private theorem row16 : verifyPairRow (by decide) table 16 = true := by decide +kernel
private theorem row17 : verifyPairRow (by decide) table 17 = true := by decide +kernel
private theorem row18 : verifyPairRow (by decide) table 18 = true := by decide +kernel
private theorem row19 : verifyPairRow (by decide) table 19 = true := by decide +kernel
private theorem row20 : verifyPairRow (by decide) table 20 = true := by decide +kernel
private theorem row21 : verifyPairRow (by decide) table 21 = true := by decide +kernel
private theorem row22 : verifyPairRow (by decide) table 22 = true := by decide +kernel
private theorem row23 : verifyPairRow (by decide) table 23 = true := by decide +kernel
private theorem row24 : verifyPairRow (by decide) table 24 = true := by decide +kernel
private theorem row25 : verifyPairRow (by decide) table 25 = true := by decide +kernel
private theorem row26 : verifyPairRow (by decide) table 26 = true := by decide +kernel
private theorem row27 : verifyPairRow (by decide) table 27 = true := by decide +kernel
private theorem row28 : verifyPairRow (by decide) table 28 = true := by decide +kernel
private theorem row29 : verifyPairRow (by decide) table 29 = true := by decide +kernel
private theorem row30 : verifyPairRow (by decide) table 30 = true := by decide +kernel
private theorem row31 : verifyPairRow (by decide) table 31 = true := by decide +kernel
private theorem row32 : verifyPairRow (by decide) table 32 = true := by decide +kernel
private theorem row33 : verifyPairRow (by decide) table 33 = true := by decide +kernel
private theorem row34 : verifyPairRow (by decide) table 34 = true := by decide +kernel
private theorem row35 : verifyPairRow (by decide) table 35 = true := by decide +kernel
private theorem row36 : verifyPairRow (by decide) table 36 = true := by decide +kernel
private theorem row37 : verifyPairRow (by decide) table 37 = true := by decide +kernel
private theorem row38 : verifyPairRow (by decide) table 38 = true := by decide +kernel
private theorem row39 : verifyPairRow (by decide) table 39 = true := by decide +kernel
private theorem row40 : verifyPairRow (by decide) table 40 = true := by decide +kernel
private theorem row41 : verifyPairRow (by decide) table 41 = true := by decide +kernel
private theorem row42 : verifyPairRow (by decide) table 42 = true := by decide +kernel
private theorem row43 : verifyPairRow (by decide) table 43 = true := by decide +kernel
private theorem row44 : verifyPairRow (by decide) table 44 = true := by decide +kernel
private theorem row45 : verifyPairRow (by decide) table 45 = true := by decide +kernel
private theorem row46 : verifyPairRow (by decide) table 46 = true := by decide +kernel
private theorem row47 : verifyPairRow (by decide) table 47 = true := by decide +kernel
private theorem row48 : verifyPairRow (by decide) table 48 = true := by decide +kernel
private theorem row49 : verifyPairRow (by decide) table 49 = true := by decide +kernel
private theorem row50 : verifyPairRow (by decide) table 50 = true := by decide +kernel
private theorem row51 : verifyPairRow (by decide) table 51 = true := by decide +kernel
private theorem row52 : verifyPairRow (by decide) table 52 = true := by decide +kernel
private theorem row53 : verifyPairRow (by decide) table 53 = true := by decide +kernel
private theorem row54 : verifyPairRow (by decide) table 54 = true := by decide +kernel
theorem certified_K56 : HasP1F 28 := verifyP1F_sound (verifyP1F_of_checks (by decide) table
  (Fin.cases col0 (Fin.cases col1 (Fin.cases col2 (Fin.cases col3 (Fin.cases col4 (Fin.cases col5 (Fin.cases col6 (Fin.cases col7 (Fin.cases col8 (Fin.cases col9 (Fin.cases col10 (Fin.cases col11 (Fin.cases col12 (Fin.cases col13 (Fin.cases col14 (Fin.cases col15 (Fin.cases col16 (Fin.cases col17 (Fin.cases col18 (Fin.cases col19 (Fin.cases col20 (Fin.cases col21 (Fin.cases col22 (Fin.cases col23 (Fin.cases col24 (Fin.cases col25 (Fin.cases col26 (Fin.cases col27 (Fin.cases col28 (Fin.cases col29 (Fin.cases col30 (Fin.cases col31 (Fin.cases col32 (Fin.cases col33 (Fin.cases col34 (Fin.cases col35 (Fin.cases col36 (Fin.cases col37 (Fin.cases col38 (Fin.cases col39 (Fin.cases col40 (Fin.cases col41 (Fin.cases col42 (Fin.cases col43 (Fin.cases col44 (Fin.cases col45 (Fin.cases col46 (Fin.cases col47 (Fin.cases col48 (Fin.cases col49 (Fin.cases col50 (Fin.cases col51 (Fin.cases col52 (Fin.cases col53 (Fin.cases col54 (Fin.cases col55 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Fin.cases row0 (Fin.cases row1 (Fin.cases row2 (Fin.cases row3 (Fin.cases row4 (Fin.cases row5 (Fin.cases row6 (Fin.cases row7 (Fin.cases row8 (Fin.cases row9 (Fin.cases row10 (Fin.cases row11 (Fin.cases row12 (Fin.cases row13 (Fin.cases row14 (Fin.cases row15 (Fin.cases row16 (Fin.cases row17 (Fin.cases row18 (Fin.cases row19 (Fin.cases row20 (Fin.cases row21 (Fin.cases row22 (Fin.cases row23 (Fin.cases row24 (Fin.cases row25 (Fin.cases row26 (Fin.cases row27 (Fin.cases row28 (Fin.cases row29 (Fin.cases row30 (Fin.cases row31 (Fin.cases row32 (Fin.cases row33 (Fin.cases row34 (Fin.cases row35 (Fin.cases row36 (Fin.cases row37 (Fin.cases row38 (Fin.cases row39 (Fin.cases row40 (Fin.cases row41 (Fin.cases row42 (Fin.cases row43 (Fin.cases row44 (Fin.cases row45 (Fin.cases row46 (Fin.cases row47 (Fin.cases row48 (Fin.cases row49 (Fin.cases row50 (Fin.cases row51 (Fin.cases row52 (Fin.cases row53 (Fin.cases row54 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms certified_K56
