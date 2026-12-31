import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify704_800 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x39479215a7185304a8b073461269b086ba556b896b23214041530, (packedPaletteRows 20 0x3c044d2026841711028815424220a11048b8183b20298408c0214823a21190854830a28451408c890e442)) [(0x031895a7b7923501ba924376a469b481567764b965b3152024130, (packedPaletteRows 24 0xc0806010a8807408588424212a090504298180b00a9281491084823240a110868488422120c21049054062844140948910442))] [exclude, reject 23, reject 3, reject 3, exclude, exclude, reject 23, exclude, exclude, reject 23, reject 23, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, exclude, exclude, reject 23, exclude, color 0x3975647a6b20896103857472580287655b897b8141423023610, reject 3, reject 3, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 23, reject 23, exclude, exclude, reject 3, reject 3, exclude, exclude],
    shareMany (0x1a3654a6864b027592b70a8372b56048ba5378159812143034120, (packedPaletteRows 21 0x15408aa015c5012210509038211b102d2214908a481322419109283092a0314414a10c5027248491424890a442)) [(0x13006a568b76897544ab890692835739ab5b72142912134543160, (packedPaletteRows 23 0x55400e9009410a8a054422a205108468243c0501a014c1054811a21290a0484884224210a9061651062843924288904442))] [exclude, exclude, exclude, exclude, reject 67, exclude, exclude, reject 63, color 0x854391362790274459a7856b6298a8b9718a66b012145053120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7125687a954362b104367986a45796853591a2b0a4123035140, exclude, exclude, color 0x32764139b689b9504973276b45058476a156448217183056120, color 0x75482039a81349a534956016b748067458b8689126271b17230, color 0x03ba2875361490a769831754659657807259685121243043210, exclude, exclude, color 0x06a7158b4a3053385792682769749680964272b124513031450, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 63,
    shareSome 0x15265a4846b2098370947ab53b957b702a3783ba9a12314014250 (packedPaletteRows 20 0x1c100e022aa00b48038841410a206110246640130091204c89064424210a50612814628831420ca054490) [exclude, exclude, exclude, exclude, exclude, color 0x0955613462b87a364835709a41797056297b3ba122413095240, exclude, exclude, color 0x86ba91047295793707a5638456248b6135296b6102843134270, color 0x02669389a475017a48a95b14679a48378357675212315014320, exclude, exclude, exclude, reject 63, reject 63, color 0x0476518b3572021a5b9388a29b38a7b0a91789b493124024750, reject 63, exclude, color 0x5a8a096682247b63905ba34456174ba6329ab7b102513431250, color 0x14563a6239620b470479aa82959075627935a87512413013640, reject 63, exclude, reject 63, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 63,
    shareMany (0x023983b667a1490458a4817b71b58b578638972b5621364042310, (packedPaletteRows 16 0x2a400d100a811511038815c212a0a15030a6400b020d8054940a4844a40a90908842)) [(0x0439a32521717b0689a2b983798a4ba98678b17a5641362042130, (packedPaletteRows 14 0x12840940238844440aa12170841822540c2e048ad003604124095090a842))] [exclude, reject 23, reject 3, reject 3, exclude, exclude, reject 23, color 0x561227083b7a3943489159875ba2b756b694804103674512630, branch [
    color 0x7456039283b5453285a6a58166ab869a42921102413063450,
    reject 23,
    color 0x0356295b31a728428a6968a3989c576564a71411234063520,
    color 0x548974a6310265096754ab3976397317569712a1425023140,
    reject 23,
    reject 23,
    color 0x24870b167a5942369b2758967579b71b48651303452021430,
    reject 23,
    color 0x0698508a2b64b934869a5614825790828aa91312153b35260,
    color 0x019184496306a2a3689173a988719829a6562743276014230,
    reject 23,
    reject 23,
    color 0x4398a7814a961986a265148786a9323a96560201342024310,
    color 0x6b5270c15085a24c1a76327947a645c456a81304231631520,
    color 0xba9437c592094b729b5c574a8816512c576c3101432023140,
    reject 23,
    reject 23,
    color 0x6c1834b925c408ac96983ba470385a5692271022436563410,
    color 0x3a80a448767327c65a75a164685ac5683b9c1205342024370,
    color 0x5bc72157094c8267cb6895b3846954b785a91602417031420,
    color 0x969051a824323658a9277a3288a9671546361048135475120,
    reject 23,
    color 0x578a3697b28448016539251031876869746b1022534143750,
    color 0x689537428a7948065178b94031578352619b1024376126340,
    color 0x156a81208279962b18a8b693896a4694b27b4301432036410,
    exclude], reject 3, reject 3, exclude, reject 23, color 0x472b10388a6056584219486a63246a437b7b59b157238013720, exclude, reject 23, reject 23, reject 3, reject 3, reject 3, reject 3, reject 3, reject 3, color 0x732a9a89511483b267a851475a4538ba68a2556001342042310, exclude, color 0x92b83152798470a3b4a6b577a8927ab95b38965102315041320, reject 23, reject 23, exclude, exclude, reject 3, reject 3, exclude, reject 23, exclude, exclude, reject 3, reject 3, exclude, exclude],
    shareMany (0x62489371b87028645a03529673a85590a471569a9a12146043120, (packedPaletteRows 23 0x36202e9005408a8881c410e205709058423c122a0616d00b6205b04118116c0274a05a442d210e90284485a14090916842)) [(0xa47842b3b2810a569382059a931ab05847679b485617312012730, (packedPaletteRows 17 0x15a00ac4056009288094204a082502262105102b8485c210e060ec8054a05a4425204a890))] [exclude, exclude, exclude, exclude, reject 67, exclude, exclude, reject 63, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x357659424130bab4269054aa9657013867ba77a121234069150, color 0x216a954b384a29457530a869b861a8b9839ab67012514013250, exclude, color 0x0a456185932ab073973b5b289449b5708517337212143049120, exclude, exclude, reject 68, exclude, exclude, exclude, reject 64, color 0x0596429a78587374ba3051623b7982ab074566b118425012430, color 0x625a97685a2840451038976349153295a3851b9012648143260, exclude, exclude, exclude, exclude, exclude, color 0x9867b84a2198155342976761933647584536aba00301a214092, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 63,
    shareMany (0x0296543aa8671086454389a7317561867a0ba5749722314015230, (packedPaletteRows 17 0x178022a401500ae204b090b8210c09160292d00b6404b082d8212c0896015a442d2108890)) [(0x01a984b38745b0a96739a548b4578289a703678a6515613013240, (packedPaletteRows 16 0x1a100d020a808510428423c1416084502426801320098414c0826015a44092046890))] [reject 3, reject 3, reject 27, exclude, exclude, exclude, exclude, reject 63, reject 63, reject 63, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, reject 4, reject 4, reject 4, reject 63, reject 28, color 0x318672b4569a52a912768b9382849365a456156004b31013420, reject 63, exclude, exclude, exclude, color 0x0a657433b6250a91397651296857a9608625797412413013a40, reject 63, reject 63, reject 63, reject 63, exclude, exclude, exclude, reject 63, reject 63, reject 63, exclude, exclude],
    reject 23,
    reject 23,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 63,
    shareMany (0x809b297b741350a5352a897676249349618704566011235834120, (packedPaletteRows 7 0x4620230411808ba402c242e1095024)) [(0x05b91267ab348067986473ba2839aab2867104569513124a42130, (packedPaletteRows 11 0x6800f080b4805a202d0816820b4085a025441221211030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, reject 3, reject 3, exclude],
    shareSome 0x37b24838a4109264207a934895b7aa0b875298a55615713013240 (packedPaletteRows 8 0xbd001e009a840f40248840c121a060d024) [reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 24, color 0x06523818241b05977b5987ba95a598b08297a9a341342042130, exclude, color 0x4a730a6b8978a61839407937b8082b9a7294a56212364014230, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    reject 63,
    reject 63,
    reject 3,
    reject 3,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6358075a2924a8798962a4058a793301459a74654512136036120,
    color 0x12a93849a72690615840721973a58368475456975702531813620,
    reject 23,
    reject 23,
    reject 63,
    reject 63,
    reject 3,
    reject 3,
    color 0x53a027a83814967179530a2968502495a8681a696543621012430,
    color 0xa66953281420456234876181725983157207a9385707954143960]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_800 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 800]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 800] treecertify704_800 (by decide +kernel)

private def treecertify704_1044 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x13a46a4205b70592847b7954b183b74b239759786010231513240, (packedPaletteRows 20 0x3a4045022a6015140a89054442a2115104a8814412299010c20a60432c019440a8488418420918a40c508)) [(0x1a258304a87b0567b542495a81b387424867a6a99610231713250, (packedPaletteRows 17 0x7500aa045c420e2089090b8243c0c0d8100b0085105a481d120888494282a12250616824))] [exclude, exclude, exclude, exclude, color 0x2843709765394b162a5b148797a5369a67ab265013251013240, exclude, exclude, exclude, exclude, color 0x829140376587b49a465309768a3682b76492456151325021430, color 0x3a45a1b07150562b874965a73681a4468ab7880230213631250, color 0x3947a470a9150b2834582a79bba7159ba767306120312521340, color 0x694a882b3b705621a591a8b7a534524978b3a49013241013260, exclude, color 0x89762147751534682a1568749386236875ba906020431531240, exclude, exclude, exclude, exclude, exclude, color 0x2753804a80561467997438a36ba4ab3678b8760120162423150, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x23b9419a4155a9073a8b0847b9a6784807632b786521235031240, (packedPaletteRows 19 0x25200e810330079102c5006211108458282c10ad900cc0845103242252090890a428321229088e842)) [(0x26b8a14541708367954aa07698359b4b305729755621236031240, (packedPaletteRows 21 0x94806a100cc01e440310848485c212a0a17044b8125b20218816c209510425025240891084244211210846824))] [exclude, color 0x048a3379295941873b584b06a925b5083612b56162651012340, exclude, exclude, exclude, exclude, color 0x3729025b460839a458686457b1b8a667b9b9457110235431280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2786141aa0563947803597685674970582ba356421283031240, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x1788437b6a902544b92054989546ba90b65b32975613162023140, (packedPaletteRows 21 0x38041c0135201e811740239801c422a209504428185409219010c40860443009d600e91074843a41291216830)) [(0x172840765ba396a483a08756b39272ab607964586513125032410, (packedPaletteRows 19 0xe0407010b480ba043d00a62045084b8241c10aa0609024264022c025280e902b4484a14250890824))] [exclude, reject 23, color 0x7384a609b3604524751798615936a6b8759788b210132523410, exclude, reject 23, reject 23, color 0x12370056469b578493685475a826b986a874369210123432150, reject 23, exclude, exclude, reject 23, reject 23, exclude, color 0x753a6a79ba0495430847625746160785816b2b9212153023140, exclude, exclude, reject 23, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x291305374857914b56654a87ab785ba2719876940603216413250, (packedPaletteRows 23 0x17000b04058029a404d02228055108b882342412108d050a8245c11219002c08348452410d205088494284a12290888824)) [(0x28665507419079b746a32b9814298b847613948b7a15213035620, (packedPaletteRows 26 0xb04114803a014c882a220b108b8822c4092120105008221c10aa061302466405b08198056a20b4900244012090884342822121d0846830))] [exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, color 0x4a8621a502376b980b734954687902b5b328956171453031240, exclude, reject 23, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063a429578a94510b8643865a7127367869974a85612315012430, (packedPaletteRows 24 0xc085d081a8045300a9105c480a204f08448221c0c2da014c80b6205b022d8052b00b4a04a44252116902b4485a142d090a842)) [(0x34997b05224a081763a47a685b127368a64a568b5612315012430, (packedPaletteRows 22 0x2f2007810ba802500a6600d220b8845c411e1201050082254109e0612d0096404310258112c0204885214210916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b863843729576a47b535b6082a6a0787a42556112415012430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x315a4742986409a6a85a5737283189a62976556012315012430, exclude, color 0x6129034725a86486b3428a5a738156478b7a47a010312512630, exclude, exclude, exclude, color 0x26053928b8a5074987a8a761b4566b787b36947110342912350, exclude, color 0x3976081a85304a837426a355ab3865471ba95b4210182526130, color 0x3807a5614962047297985ab2ab74b46752ab160110365425130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x3728b2094ba40656817315687956b84a4728593b4710321512360, (packedPaletteRows 19 0x1e011e900f4087a0134880a2115104b8485c212a089502496805320218404c0805805a88151212884)) [(0x2947a38708630656714215678959ba4a34975ba94010231513260, (packedPaletteRows 21 0x5c002c02452026880d22038845c40a21095044a8124340119016c088580528821241691084844241151216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x563ba37b4924507196508276367a40967ba2689141352012430, color 0x9124a374984756689b268b4736b45b067a28ab5013271013290, exclude, exclude, exclude, exclude, exclude, color 0x418530297a9056627189b8a9567426437b835b7310278413290, color 0x0312656943789745778390669a84970852a845a124153023160, color 0x24357426a68a1594a70594b68b37ba928397b39016321012a40, exclude, color 0x3196a727a0655b3799865716582442b98aab470810321512360, exclude, exclude, color 0x67ba08a9429a6b4737923868b4693148752b190130142372160, exclude, exclude, color 0x72a609146075584122348698a96469158745895310273873120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4357a0278ab91b467a9bb157949346a8935291a65606231013240, (packedPaletteRows 18 0x1340098803a8015009a4401110a8484421220484d005640430815810ac02858012480d2110890)) [(0x2a54997b36481647b91a0359743146882b6ba7855601265013240, (packedPaletteRows 21 0x5c002c101600aa90154403a043c8826280111098844c4126204304278122b2015840eb0085103a42212046890)), (0x12a9502b86b945a384b6794865a48598329b36985601326012340, (packedPaletteRows 23 0xe8007040f8101c040e008e840540808883c241e0a1704278183b401d900ec2076041b009d600ea20749012421d2056890))] [exclude, exclude, exclude, color 0x291b302748ba4537541827965798789b1986356403152032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x0277bb84645963052697a35681149ab69a8398218a10243134270, (packedPaletteRows 19 0x68017041750059105c482e2203108b8825c40aa1213050a8182c091d880ec0885805a88152210908)) [(0x71236987b45a3408967404269b2a9166ab2b58675b13214031890, (packedPaletteRows 15 0x6041f0115440ba014cc00e4415050a8214409298104c0285804a8801280a902)), (0x8a75b14974536802a39b035678b516998477962a6212213031450, (packedPaletteRows 17 0x11a000c0846022300555004a405502164417048382123401d8108b00a5100250112408902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa58520966808a5374798435462a9174694316b7120123432150, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x028575b6652a7a14934870243978a098963ab89116312026570, exclude, exclude, exclude, exclude, color 0xa4b850299b01563643681a5258b343878ba19691204213a2450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x02384a5b67979403b8a4958ab612736ba68294655611325021430, (packedPaletteRows 14 0x2340018100c0255400a840f140988854422e108f05078223c108e0610c20)) [(0x279a76841a3304b846ba950b83b825a0b98254565611926021430, (packedPaletteRows 17 0x78402c103d401e900f4407a103d021e805122038a034440e091303036404b0825810ea20))] [exclude, exclude, exclude, color 0x29ba679153308365479a65ba723b0b548745656411726021430, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x26498a67691085597133a85748329a7896456a5011324042630, exclude, exclude, color 0x68a5058a8731b093793758b251477b619ab6a07120613235680, exclude, exclude, color 0x824ab198023a3b796a70362736899076b469456411782021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x173a821742509b66749a8a9645b4953375195ab75602136032140, (packedPaletteRows 15 0x5e0207004d4207a0414c022220510828814424020a1103038125b100d8410a20)) [(0x287a8164415043a6ba72ba567473b8537b5952b65601236031240, (packedPaletteRows 18 0x2700494808a20450822804330018840c40ae120105098211c09259008c4096104b021d8050a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, color 0x591a8a4296037548572659a375b667a3ba27446104132032150, color 0x1366517a824b7354a5084362a46745a1b7a4889027123032160, color 0x4385026ba55194b688094ba69a5828099247aa6131234013250, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a9b242603575836486b54a24ba83761a176b65102135032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x0199873b56b4529285a20489b34873b59068754b6417132023510, (packedPaletteRows 13 0x158101a043cc02a22150903842541412089503066405310258112c02)) [(0x3188729556205b743672b8959b564a08739b96486414132032150, (packedPaletteRows 16 0x3c04560106804922008a054410a2055084082854111e0615024a6405310218114c02))] [exclude, reject 23, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 23, color 0x09ba37876a648068721b4923a113687548b9aab210234143620, color 0x02854699b37824b130468a91323875067685464519124023510, color 0xb3400694357498612856776b585976ab6842987210132532410, color 0x077a9256693a9b43b0a4784a2712b703a316b56419126032140, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareSome 0x73a8429a6b4411826bb2389aa1b68098ab4938465606213013420 (packedPaletteRows 17 0xfc007d003e201f040f8107c043e011f00474802884541206048ac8056102b0215804aa20) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, color 0xb68432876b419472749588196793a86ba23980a100362712340, color 0x206b74953a783698a6752512a893586a65987a7101237831920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x845a39246ab9780b95207863137a50b84a672a6b5611352012430, (packedPaletteRows 17 0x9c008c0446008ea00d4804a20250812805712028484c1406091304498215c0c159006c08)) [(0x2854349676258409a707a968a978160589313627ba11352012340, (packedPaletteRows 11 0x16040ea01140278422c121a0496d0056405b10158106c02))] [exclude, reject 23, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x83ba17155470ba8053867938b2107a8427459a9422315021430, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x0a37354182948926ba18097485b6aba16036719556423a9021340, (packedPaletteRows 13 0x17804aa404d081e441710438815c210a091704428214b102d8106c02)) [(0x2a3b971457620596a43086476a938086752854a94711324021530, (packedPaletteRows 16 0x2c0455202a881140259102c4826221310478243c108e0616c80b6201b082d8116c02))] [exclude, reject 23, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 23, exclude, exclude, exclude, color 0x289416604579a6807a8323a267a307948537a56145218031420, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x25b7304a147098186a576a957373285956821456a810324624130, (packedPaletteRows 9 0x17a002c101d402e601122068484c21220613024)) [(0x0369137a8a55790b5278a89b4394ab22b478a4567610321421530, (packedPaletteRows 10 0x340058048a405d080e810d30069100c442a0a0b044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x29a64aba973716b733b041a75298b0264945657015521412630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0xa746126093805493742937865b98368a47584276b010152352410, (packedPaletteRows 12 0xad0056202b0815810ac045600968103110188414241a1087024)) [(0x28466570a420b4937417ab359a5b75328a679631b010521312640, (packedPaletteRows 7 0x160222a0154808a20450222804d140))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareSome 0x9b4aa2385b8068596b30968168254260973136457414321012a80 (packedPaletteRows 14 0x2740138089c015540169017408ba0124882a2815120a8825440961205084) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x06a579b8454902a573324678837a61765849b852b810312421530 (packedPaletteRows 5 0x1a002a10350086208f102) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, color 0x517b446381247987695018236b38769ba952490012235635410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x918a624260ba8739baa8b73637b95b01578213765652156032140 (packedPaletteRows 13 0x13a004c404e102702138049c01252006840f22008a024242e1081050) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x348960854a7062128a69a735915397892a8756457510324124630,
    color 0x12a8839734576405964a9146a747a5927512a7616503256013240,
    reject 23,
    reject 23,
    color 0x9534426027870314738379a6597a8689145a62890a10652152430,
    color 0x1269235787a74948a641a587a84913a02917598a5606325012340,
    color 0x695836804052a725a4437689a73942415788a7599010326126530,
    color 0x148629498680352a362a4579953717153a837985a306214714820,
    color 0x5620387241974318670895a4a796883a6099a1566542371012340,
    color 0x79a145145902642a680537a968975270a458a1975638321021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_1044 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 1044]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 1044] treecertify704_1044 (by decide +kernel)

private def treecertify704_1060 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2a763059a7a8143389749b230ab13495064879688b21512016530, (packedPaletteRows 19 0x16200b0409410aa045c422e090903056803b0221440a92054814a24291090830940a594410a10c490)) [(0x3849b08632ab167428bb0a498771354a923055796521516013240, (packedPaletteRows 19 0x1e040f00514807a0424882a2097050a8225c05119004a208484424121204c8509422314414a112490)), (0x1387a0269ab4974594a40b398684ab1265807b386521613013240, (packedPaletteRows 15 0x1d201e600b220a8481421260913044581812c01d2804920b4423a1218a10a490))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x156b7438a8b347723b28364834590564879b16a021152025130, exclude, exclude, exclude, exclude, exclude, color 0x73a042098ba05691ba18576b87346357802675a412231813240, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60ab34258a4b506971b156397228a3175807b39489142a6713420, (packedPaletteRows 14 0x1b100d8206c01054012601322038422c1089a000940b4212a0c14a04c490)) [(0x03a65189741b8407346a94263592a5b486026857b7522130318a0, (packedPaletteRows 22 0x6a00740218840c412a120b084a8283c0c05900cc02858042482d209289014424a142d088884294184a0524a04c490)), (0x2609a3180594467a46503a47898b9752806183a5b721123563140, (packedPaletteRows 14 0xb10058206a012c24259008a20b4841a2425108c842540a59442ca04e490))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7148958bb37260956a3056184a2408967a4656a132425021930, exclude, exclude, color 0x4965a823734017a265358671962596846b745b7031217014230, exclude, exclude, exclude, exclude, exclude, color 0x5a74496a367807219503957b82170568639849a214213513420, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a448259b7b660719649203ab72a406398481b655a17271013620, (packedPaletteRows 23 0x1f000f40078083c01552022804512088815c1215a008c8046012ac021440a92054882a42152096890b442120c20a112502)) [(0x286a340299870461a5737a587b985593670b1a586514261013420, (packedPaletteRows 17 0x58202c0816022e804930048811c242e084cc08b48442212d091284444214a0508a10a502))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3188703aab926774965941b92784609487465ba102321421630, exclude, exclude, exclude, exclude, color 0x42958370175ab6959b862734a605648762a9580101312627530, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x197b44025a26a58368b237047b831056478584ab8961312012530, (packedPaletteRows 19 0x4d402688134089a01245012211508468243410a98816c0876013288151094850a42452110ca104502)) [(0x2a3478b79561095b85a3a0676143a056478945287921312012530, (packedPaletteRows 19 0x45401a811540249802488222107030b6805ac0214416940b4885a422d20889024421520510a10e502)), (0x163967ab8578290b47230569a98310564782879a4b21312015730, (packedPaletteRows 14 0x1a810d402b9101c0c29a014b00451022482922149044418215010a108502))] [exclude, reject 53, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1639b78442704ab396525b0694ba497a065378765621132032140, (packedPaletteRows 19 0xe4007004d40879803c482a209508488215405158206c0885805a882128109208488424221208a850)) [(0x28aa930461504675769139572a483a9768450b5a9b12381021630, (packedPaletteRows 17 0x5a002c041600a290114404a042c880e2417042a64023101d440c90444284212110846830))] [color 0x1293b04943685ba6a5b9a6548a2859b87278656031126023140, exclude, exclude, color 0x29857069134a5739a5b1a89378a7327a5645664012821021530, exclude, exclude, color 0x27457309891582ba1449a8307985a70765639ab112423053140, color 0x03257746641385ba484709289524259708986ab116231037640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x268b997453746b0718b1043859ab2058476349a88a12123023710, (packedPaletteRows 13 0xb4803a013c8826281310448241b201d600c94054823a4099090c842)) [(0x167564379437a502546309b867ab10985428245bb821213013560, (packedPaletteRows 16 0x6a40450092220f04878223c109d9014c407601525025208690244485214250894842)), (0x1a365b07768089627453249ba6941498ab58ab345b21213013820, (packedPaletteRows 14 0x1e9017300b89024410e1209084082804110d90009100482524099108e830))] [color 0x3549827a6b701397a1386537b456b418a28b516012243084270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x485980716b3046267215498b386789505b641a9123231037620, exclude, color 0x357b9657180294a820674854561805796a23589413312021340, exclude, exclude, color 0x06371594277456a98798603b3a8a05322b3a956124156032410, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1724ab0824507698b95a87363986b532680963756514127032410, (packedPaletteRows 15 0xe0807011340249805c412e2055090a828540c160284c08a5805288211216830)) [(0x182759a6a74b054639b2b6853965104759a489265631312012430, (packedPaletteRows 19 0x45202e8811408791004410a1217048b8225c10820284c80a580025029241490884813a24010a16814)), (0x138a962b2464059b74a057b99a2587b053a839165641126032140, (packedPaletteRows 15 0x1d021a240f1048881142112090f044864053021d440e92024825a2129090a830))] [exclude, exclude, color 0x245560876399641746a48057983a30a4868a2ba112231053290, color 0x738650a7a3417421489476a4b1688253b2a355605621a013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x238a157649a049974ab3a76586324967b878506102321521430, exclude, color 0x1b807246829a4368245093a9b8056478a789b59631312712630, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a49850bb626139a28259a0b138a90574864a7822b31712015730, (packedPaletteRows 17 0xf820ba402cc00e440b108488144242e108d04848211c0c199008c1046044288151094842)) [(0x036652875a4931745a4906b349a65b1a985725ba8b12213036240, (packedPaletteRows 18 0x308018043a0124422e10890487821540c198050b0084902244212110902144222140d084e830))] [color 0x7285604783b619a463a2578157a84869ab654b9031213015670, exclude, exclude, color 0x16b27408a42093473675b4a754915670b85278a231513016240, color 0x46a9778a12b2b3255032948a9b0564873689589101613537620, exclude, exclude, color 0x253a669179409b7a075648a67134027815439b7121325045360, exclude, color 0x283563747b68914605243971b72ab1787a485a4015213053620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12b390438436675a72499a6548ba4798572a591b5601126023140, (packedPaletteRows 17 0x5408791004502e2113090884244111a084f030b68043201d8810c08860142c021090e842)) [(0x729a30ba434b18435a898526b3b136545869268a6501912012430, (packedPaletteRows 21 0xfc007d003e401f100f8407c103e021f00454808a082c88022810c4096043300ad600ca20b49032422d2050848)), (0x2b137048943595768a45743619196746b78a832b560225a013240, (packedPaletteRows 18 0x2f80174809a205d042e8115402891004502a205304498213c0c258102c0275105248150916842))] [exclude, exclude, exclude, exclude, exclude, color 0x2379a847a6908734946372a14ab6564768254b9101312025830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25ab43627683065a7840485729ba40b8758948b131215013620, color 0x231940948436a87176bb37a8b9a4a65178a2956602213013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8637532709781054465b09a854ba70983b42a1b9ab12231413270, (packedPaletteRows 23 0x37002340118088c0135401a900d4406a0835021a804f22038845c240d8114c0264a0324219208c9026442321219088c842)) [(0x2165793b03a7850a465034b7b4816a874b6695847012123423510, (packedPaletteRows 19 0x16100b011350099804c5026241311098844c411a2051050080a3340199012c0234814221150892842)), (0x318752b308a5b0a9465908455697404a38b62b41a712231413250, (packedPaletteRows 15 0x1e021a804f22068814c242e090d042980a3302218056b0094a0324225108c848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06a3982b4781586a3946075b38290368b236956415251013240, exclude, exclude, reject 0, exclude, color 0x325788214167a4bba65604749a717a28a4b356b013325052310, exclude, exclude, color 0x0154783759b96405646927a72395a670246a1ab312231013490, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa625739864b7940754110578a6269a70826598b4b4133210523a0, (packedPaletteRows 16 0xae0056800f2015880ac10351006820d40238810c24121084c8095804a482d1216884)) [(0x0735792a634145765411640a87a98468a37052b8b812231053260, (packedPaletteRows 22 0x26a00f4087a014cc026281312098884c41262051084a8242411198206c08b5805a882d2416910b4845a41191208884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a851a5a3390436820638499876a067485685b9421172027130, reject 0, reject 0, exclude, exclude, color 0x8624ba95115304348b34086b68395064879a80a211652925130, exclude, exclude, exclude, exclude, color 0x03482859a7156a9a3649705286a971390a29765132415021340, exclude, exclude, exclude, color 0x4736021567b38aa8254680ba82b5b0716a56489115234034120, exclude, exclude, exclude, exclude, exclude, color 0x564061a2890834758390a567a4930973a4a53b7122615341260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x179560327b84a34654a928537b27561489a34a988a01213019470, (packedPaletteRows 13 0x178807a4004442e109504868185b40258116c02b5801a482d2116902)) [(0x04125ab96892530347263847957a51b17a09675ab726413031240, (packedPaletteRows 20 0x8c405540128115300a89054441a120308468283c122da002c8086085302216010a2084905a44212110902)), (0x13b250786592a934a7b8374ab9b45a1658098a257621413018240, (packedPaletteRows 16 0xc801d200e804522008a04c4096120d084680a5b20118116c0255103a421d2046890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x413562b7a8538a654170453b8b7a857a2a73489012213047250, color 0x237b96485a148a93ab01a5428456837ba827b65106362021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26180a96537415974847a9679a488291a123765305253013240, color 0x84269038528a15744367a58b716865703ab26a9712413013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084a923689ab63a4b37172089a3ab78960bb29485611462012430, (packedPaletteRows 16 0x8a043c211e089704256802b2015820ac0255802a8815240691054822a4095120a884)) [(0x5a420819b6723077942b36094895a065487183494a21153735120, (packedPaletteRows 19 0x2e202f0211500aa4055102a8215402898044422e1217050b8185c052d9010c02b5804a88192096884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2963a5b871aa705893603798bb8907ab9545689131526062130, color 0x492ab0a97350752a74154286983b768059874b8311235013720, exclude, color 0x4128a365297a5778925438a5a890a8266784336013614014250, color 0x3614509787597446063ab855a678b964a983bba122123023710, color 0x3b8a670861792ab58b2350993b5064877269b09151312527630, color 0x932710b84570654a83426792877a638068534b6511214093520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13a69970b762a42b2782635943851056478587a98b01312516730, (packedPaletteRows 15 0x260226a009108988254122a088b042b8185320298108b0045102248112048884)) [(0x1635b280aa2994737454a38bb674105648784b9a7a01312816530, (packedPaletteRows 20 0x2a8035201a820d40228a014480a22171082881542126091304426401b022d600ea208490424225204a884)), (0x24a941978375536b86a8246975839065487a19b26b01152027130, (packedPaletteRows 15 0x1e200b04094404a042500ae440110438485410ae0614c80a6041a880d2112904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9b53610a3872438a47734b24ba86065478198a4201162825130, exclude, exclude, color 0x13a478859956489a243655369406548769847b7201312012830, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17372a94589739a6a23675a8960687452865a65401312012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0135732a67984699647a5b86036981a40b92a7b3b812213041260, (packedPaletteRows 12 0x59802c881e12110448821540c120288c4056085a88152216902)) [(0x0365728469a1957b5416a80739721948a0443758a412213036590, (packedPaletteRows 21 0x178209a405c882e2405110288134242e060d014b6804b102d820cc08660142c01d441694084905a44212116902)), (0x2355b14986a7082b367a840b35476a905678a7659612413031240, (packedPaletteRows 15 0x16800b00435003a015c4806210d090a828540c2a0292d0056045ac0254408920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x21356487b73a49784b80b597397265824952b65019213031470, exclude, exclude, exclude, color 0x13a7841546579247204359a6b984a6b7b729a56035162023140, exclude, exclude, exclude, color 0x768a52794aa0349378348069a9b70657289a665112213031240, color 0x23ab7ab2844081369495a3864a895067b596217012713635240, color 0x08641378936287ab359a7042a64850767ba51a2412523063140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x714ba80354592643981079a625968a37608568a16812321027340, (packedPaletteRows 18 0x1f400f8087c015cc02e441508498222c10ada016c4046045b00a54416940b4905a422d2096902)) [(0x2a99a8175786043b63442095386a5056478175925431162028130, (packedPaletteRows 21 0x5820aa4055102a8207408aa0144c026441712088815c0c2da016c4096045b00ad6014a20b4a05a422d2096902)), (0x5781340a6b9ab2139829630b673890654782ab988211572076530, (packedPaletteRows 21 0xbc004c802e081700495004980245012240911048842440ae1095050a8245411260288c4046042300914416940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x27557386461094364a647a5a4358956398a158a012321027940, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0128934b74825a0637997385b2ba958487910a795615342024130, (packedPaletteRows 9 0x178081a405d021a440d120388414109a0616c80)) [(0xab3095979512708385a108374972a49840b5a4566b12321421530, (packedPaletteRows 14 0x2b4015880ac205d402e88174107a045d00a2108cc80762033040d810ca20)), (0x9168a0756892504a378308a174523b87465a9456b712321421630, (packedPaletteRows 12 0x9d004e1027041380809801c4402208f084b6405b102d8216a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x362a5795a48a7485169873a8932720a95445697011126062530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x168a732574a0548894ab2375a69376146792a5465601312012430, (packedPaletteRows 18 0x2f02174109a0444880e241711098845c24020a1304888185c05219016c408608430221804ea20)) [(0x17856297852b7363a4803a5641624a949a8a96459405123032710, (packedPaletteRows 18 0x780178401c043d202e880f402b8a02421020a17048b8225c10ad9010c40b608430221804ca20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x17b78862a435485a0a4b98393527259659a1b65301128042130, exclude, exclude, exclude, exclude, exclude, color 0x0865756b829027489b6587374265a960197434331512302a180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x032a894b7586970b4932b1894746587a1b0139725615352021340, (packedPaletteRows 13 0x15a00a910345026208d050682234108a0614c80a6205304298048a20)) [(0x0798a639a813b25245a1240b98456b3890a958ba5616462021340, (packedPaletteRows 11 0x3f001ea00f4807a203d041e810f40238210c052d880ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x473955338120b9897626974b461a7635679b556012418021340, color 0x34a6958b5727b06b041683598a8074597b348a8122123034710, exclude, exclude, color 0x734b91a62870a36709a6b3868b80a7619218a56412973031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8944a1b9b96530472b837524675a905647821a78ab01162826130, (packedPaletteRows 15 0x46201b01074102a013c88162807090b8422c108e060cc8036202302118054a20)) [(0x6a387b7492b5109786a325691983a0564782a68b4b01312912730, (packedPaletteRows 18 0x1b100d808aa402d102a821730058a05c482e211710428814c2116090b04238182310118108c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x56940a687929837384346092946074584a387a8112123026710, exclude, exclude, exclude, color 0x248aba9816549b6862b0a3165a50647845b29b8031312912430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25435689839a6704607b4695b9652107583781b59a12124023160, (packedPaletteRows 13 0x17808aa201cc02a2811090a82854122a0895042364023102d8208c02)) [(0xa685727379a945046069ab858b19a305817b24871512214043260, (packedPaletteRows 18 0x2b4007804ac0135401a900d4406a045d00ae204708498224c1092060701436401b040d8106c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4a7b0357682546385a4075264910857663b78ba812123023140, exclude, exclude, exclude, color 0x2b0434786990654630785a5762578b46683b779112123523410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1324898a8a76ba3b62403597576ba057486b9a277601312912830, (packedPaletteRows 15 0xe022f00474084980248826240b1089882142416090d042a8181320118210a20)) [(0x3a9b0704175524653248b6098ab96056487627599b11312627530, (packedPaletteRows 15 0x1f000f0207808aa8055202a8815410aa013cc02e440f10828184b20118210a20))] [exclude, color 0x95a4341859276897730615a123980b8649456b6102325821430, color 0x031724069aa8756bb60853945654689a839a598211243534120, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42351976ba460837807a235685642a60798315a79b21143054120, (packedPaletteRows 9 0x118084c0215202e1217084a8223410a5a010c40)) [(0x098531a6a96b45287632950b2645a450b7a1b7867a21143043120, (packedPaletteRows 14 0xea0134409a044d00ae2807102b824340c1a0290c8086201b0421810ec02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x083a656b41ab2572493069b52739075ba897665141256043120, exclude, exclude, color 0x954023a8747084a9865943498a6379102a75656112235013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x762494297105a34560832a97b1a538a0576a59745631612012430, (packedPaletteRows 13 0xf8086a043500a62413108888244212e0911044b6405b10218204c02)) [(0x0376a2826159b437594b0a76b953a2a7b857ba645611324042130, (packedPaletteRows 15 0x46200308018048a401d042a241311088480c10a60613014764023041d8110c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1b973836906789309628b2a8b70489baa821656421146042130, exclude, color 0x0773894a80a98352a8736935a6847a901645765211592042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2783174ab563b906853a03617b9ab5204b7654855612421021430 (packedPaletteRows 10 0x2701154107a043488262115090a8281c122a0615014) [exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x73820ba597b594b80364ba71a379869a01a3765412295013240, color 0x92b4359a7068b4876870b49814620618923a5a7123317021340, color 0x6a92b286b0a71a5653b0a178b7560784567a295312381018230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x26a810467939583465a3479501b820754688a5745312123027610 (packedPaletteRows 9 0xd4809a20350092441710898244c11260847030) [reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x01b2a894375490a94b176829578745b078b3165321253013420, exclude, exclude, color 0x165075a404ba274b7384b5aa584b872086a1798321123023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a39149a436285787259870bb52366205937a3645614157023410 (packedPaletteRows 14 0x2f0115480aa2055021e805122018900c42261205050b8241410a6060d014) [exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x092844375480a651856ab1b2a72a756079a6b65314138023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x18493042a566a237807354899a761b4790678a955621315014230 (packedPaletteRows 11 0x5e0122901140838845c412a121508498245c111a0857014) [exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x465075670ba942326a4877846a218a609a25787135213031540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x275a1680608a943758403976359a6907b3aa9624b712214341280 (packedPaletteRows 7 0x3d021e8043108188244241a1091030) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, color 0x1560780b5662433764a85b87947a85909485345231213017260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x147b01a7894b535678a7620462598208579b86215631354042130 (packedPaletteRows 10 0x71013840aa404d10128057102a8423412260847030) [reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x537a05a96718206a95736719482483940857a6459812321421530,
    color 0x85712a3943667a419463840597941755781a29815602263013240,
    color 0x42643a9586a75105972206758a5460789a4a38629813312014350,
    color 0x965342a92851983a768379653176a7406588a2546501712012430,
    color 0x049837104a6205664a638975629587598a0537a98912123a23160,
    color 0x06a093a528757827634285095934a650487478267a11312914630,
    color 0xa34a058946091298a98725368267a574680345677611213035420,
    color 0x78973639a12044a39a4526976197a265730536878501514216390,
    color 0x2402957851938478a9a7320581a67a079586584a5631412012430,
    color 0x674275a698a60354690a8537785a40918762389554122130312a0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_1060 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 1060]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 1060] treecertify704_1060 (by decide +kernel)

private def treecertify704_1090 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0b824324a475161a679791b60483754960725ab76532931013240, (packedPaletteRows 11 0x5d082e811110888244340218410c10a418520924a40a508)) [(0x137b806975495b82a5320856747b51aa3407949a6a12312021350, (packedPaletteRows 16 0xb9104448260911024a80a33402d810cb0064a0324819210c9046481494820a212508)), (0x13669209a9b05687ab3ba5167952784734850a454821321072360, (packedPaletteRows 16 0x1c400e0822841741069105c442e0a11030b80a330819810ea20a4485214290290508))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x8195b073a4a98a287b73548a9b4a9726503626517b213013240, color 0x91704720865893a926a643807465b04a192ba53123713a14270, exclude, exclude, exclude, exclude, exclude, color 0x392812a7790566a541a328b568341b4785478b4061362052130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09b8718235a4602379462758745b9398547b0b19a513241061320, (packedPaletteRows 14 0xe108d030680a230221281090884814a2119090c844940a214808a114504)) [(0x09a74128bb743038629a94878547b2b3687a06155612631031240, (packedPaletteRows 14 0x268113404a88814212a0a14d0056045b0111441285034245a0925028e508))] [exclude, exclude, exclude, exclude, exclude, color 0x21863873a3a740a694096495289025638ab5656149521012340, exclude, exclude, exclude, exclude, exclude, color 0x104a78b3534b66275a267087a258368745981b5013241841320, exclude, color 0x0129447ba778039b522675a963b3a9654086565154231031420, color 0x37984419b76155862a78996384180357ab056ab042032523041, exclude, exclude, color 0x26b5a41536579368847054786b035b7816ba298121432032140, exclude, exclude, color 0xa5421369842089753706a654270874a56976ab9123153074120, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa48547081b705632b956354978b19a42658709728913213631240, (packedPaletteRows 25 0x15c00ad0056202b0815820ac0856012b00494804a103cc01e211310268485c121a0610c8026104302016008a20b448322115090c824)) [(0x128650279344b686945576480139a85a05729b497a31231013260, (packedPaletteRows 16 0x5a0844882e20550844824241122049501476085a5009204e890b4284a122d088e830))] [color 0x349b78409150565274326587916a947486a876a012312821350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25ab8a579410663ba906825714653418598539b102342184360, color 0x89a561731463825746419a8a9357078935b29740252310a1260, color 0x8497b255466073b4035498a9a2b4a2b596156b6103123a32140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b39b02a61550739a652a7694b4561493a870869a812312041350, (packedPaletteRows 16 0x7d003e201f010f8026a405d0122204509068422c140a0608c04b5801248290a08824)) [(0x2a775036b144088954798b4a525461a3597b03696b12312021340, (packedPaletteRows 15 0x4508268211220982844091d9012c2076084a880d241490484485211290490814)), (0x736892041b404793b56627895445651936870ba9a812312051340, (packedPaletteRows 12 0x7d003e201f010f8025a0244880a2417102a48112242d1084830))] [exclude, exclude, exclude, exclude, color 0x3a084756b21489a451187095352759408a69406123723932410, exclude, exclude, exclude, exclude, exclude, color 0x35167139a7028284b7b917a45674b6359886ba9023451851320, exclude, color 0x368a687123257a8404ba5724569175b3687b2ba015412061340, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18765407a8b539793450294b269373b28406ab429a16231061850, (packedPaletteRows 18 0x71003802aa40450812211710238422c1416090f03078123b201d8092a20b4825a11090612824)) [(0x428560278143b597b466a902a3784b09468371597916231031520, (packedPaletteRows 19 0x2604130045408591054422e2091090b84254122e0290c2036045a50092114890a4285a12290614814))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a3571064564bb58493870286b390658399a879142312021540, exclude, color 0x31556074ba70828345b48a69746b62845370a8a126231031590, exclude, exclude, color 0x8247a4952b607a93b39879ba54391275ba15607103128532140, exclude, exclude, color 0x2346957a0b61564771458a9734439b6a20b648a021231513670, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4386b03a9245087a9a59436b26a5419628740b198712183063150, (packedPaletteRows 16 0x4d0026009a4417102a84854141e0615014560843022d600690224484a11150614824)) [(0x2947903a57a4596b8b8049a23a8b6a136b0951658012132b23140, (packedPaletteRows 16 0x5a404d0202600d220b82824121a06150244640230221220e89074424214150910814)), (0x23a78495a56508b64045ab7283b74914036781766b12132023150, (packedPaletteRows 19 0x450226809722048814c2116091304498124c05298114c049580328825281291034844a4091120c830))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37689a654905828742097659a834153748614b7012132423190, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a894029b43bb568a26464a581375842638ab7955601231013240, (packedPaletteRows 16 0xbc2055200e811122008a03c409a1217050b8241b201d8116b00a5103a4209204e848)) [(0x36257240ab6a056417831b578a89574938276a897a01321412350, (packedPaletteRows 19 0x5e200f004d4106a044d0116440510898424c1112060902426045ac02d4416940b4905a42112052848)), (0x87257340ab35056419621a578ba9b7423947a9b86a01231413250, (packedPaletteRows 17 0x11c008d0046202304118087a102c880e2117084a824240c19900cc086510325011204a848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb78713a05a4085967a86b723268423476b4696410213ab23180, exclude, color 0xa8744637a05751682175684b658424986762a98301231013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x852ab9731157204348a4380692b49870654877ab691135202b130, (packedPaletteRows 14 0x2310118025a102d0226601312098824c4099600c9406484324099120c848)) [(0x816a9203453847994783427a057a961075486b2a6515612012830, (packedPaletteRows 18 0x234011802a9105c408e0a0904838185b402d9016c10a6045ac02d2816910b4845a242d0a14848)), (0x8946716a479b53035b820836a9b5376065487ab94a12152027130, (packedPaletteRows 17 0x11a008c4016042301118021a803d2026811340439105c420620570482818230411810c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x635977928b2a8a896b2480593134657546ab44a016312012730, exclude, exclude, color 0x5186473286409485963079864429b56075b719a213123052140, color 0x52864374aab460a7860a82b89517065487b297b111352025630, exclude, exclude, exclude, color 0x12b4796b357804a3956a9576453759a63bba298021231016240, exclude, color 0x516370a9b35a2ba78243709a43670754866b179412152025130, exclude, exclude, exclude, exclude, color 0x0aa6b35115929772ba267099764b5704686494b311352025130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09374382927b4a6a4b78ab606274519608b37b5a561132a012340, (packedPaletteRows 16 0xbc014d202684114109a041c408a108905086805b2021601094084842a40a51092844)) [(0x35489721b256a60b97a075486a847103984264b89812135035270, (packedPaletteRows 13 0xf9003c201e022e8411220688454142a0897024a60412c019280e848)), (0x0938428476754a6a8637a580126b539702856b5a561132a012340, (packedPaletteRows 16 0xbc0115402690134209a084d02120a09048b64013022d809090894824240a51092844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x74a1ba9858b0419342607861b330964875b5462212632035410, exclude, color 0xa7368027269b9a4a59056479b68524507885b57311321012360, exclude, color 0x0648782a23a9a77596850a29583970658ab5956411421012340, color 0x9a5b30283a65b44608316289ba4639805784a61121251053420, color 0x36994b7857b6a2b4056487289a803a2b97b834a211321017360, exclude, color 0x234a72b98085876a9b0a67368aa096372865b56411231013240, color 0x6479236aab94085ab9085468a24920854795bb7311321012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a98234679a2481854b0149876b53a96823952b55601631013240, (packedPaletteRows 16 0x7e001e401f100f8207c043e00aa8415410ba04550102220904836041288112114890)) [(0x235480396a47821742571648a9b98a66a72859a85601931013240, (packedPaletteRows 24 0x2e005e020b00474803a041d0102221710868423c142e090d024b6802b202d8416c1056045ac01d4416920b4881a422d2056890)), (0x4877a382ba932a9b1840349786615791968a5b255606413013240, (packedPaletteRows 12 0x4c04552022810f22008881c40aa120ec2056042a8821210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x1297483a9364587564308749a5a4677516a6b65021853013240, exclude, exclude, color 0x07937a584612084a54368a792a48823750a3765116526023140, color 0x07154a2918492376875169436a75268750a9565438231031240, exclude, color 0x03b9a7538a8412758743b0914a9595078178b65221453013240, exclude, exclude, exclude, exclude, exclude, color 0xa4890a9820817b64436b7a8b6195256b9072565319413013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x213a7902848a0564793396728a89aba8497107565614312012430, (packedPaletteRows 21 0x178042c015d011a4413140b8824c40ae109704468125c052da016c80b6105b042d6008a20b4905a442d2056890)) [(0x4b9577236281083574180247a664a1360a785a699a15312052340, (packedPaletteRows 22 0x2f8009880ba805d202e8411410ba045d011e210f10286404b08258212c04b5805a882d2416910b4821240ad1216884)), (0x01362385497ba07468a2a87695b964972a8108595614315012430, (packedPaletteRows 16 0x2a083c880e240711038841424121096c8036101b042d6016a20b4905a442d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x31997426a6a3985267ba37928578409a16a4856017813013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x548b43a6505ba186309a8746ab8270965113879212453013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x235560127194948a945ba85143b65648ab329789ab01231036250, (packedPaletteRows 17 0x58023a10350122441711008823421260917030680a3b201d840ec0876023ac029440e884)) [(0x27657014614539a5842895a663a854a37689298ab901231037450, (packedPaletteRows 23 0x17000b01058027a403d041e811522008820c241a0909044b6805b202d8416c08b6025ac02d4402920b4845a412d2056884)), (0x125a4823b9ba567a9544b751367540349672ab9a6701231013250, (packedPaletteRows 18 0x23201150089803c88222811120888844420220911024848432021840cc0886024288092046884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93756804145286b2689a32b601649a7087a397b51a11342024860, (packedPaletteRows 16 0x5d004e10270047500ba1055040e810b220888154242a061702476103b040d220a902)) [(0x873506b184596032874270a6851497a0637a9ba5a512312421380, (packedPaletteRows 18 0x2708118087a4034c026280d12068843440921216d0096044ac025441694094905a442d2112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x31a57634458ba64b27208564a92615763b78ba501231a021340, exclude, color 0x23198547b97a649b62b7541a463112807667956035235013240, exclude, exclude, exclude, exclude, color 0x5b8a68a746160274b37031598a2847b4a2b3534012345125670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2700b9316451406a318a649b598b73547689086ab812352925310, (packedPaletteRows 14 0x1f80058207a403d081e820b10898815414060915014a6103a88152086902)) [(0x3829a17464620979a35a9058b47a608539a276585613821021340, (packedPaletteRows 17 0x178081a8045021e4417108188114122da016c2026045b011d6016a2074a05a482d208e902)), (0x2847513984660aba3973b072975b806745b1aa955812342024630, (packedPaletteRows 17 0x178201a8045202284114108a020cc02e440314018840c40a60914c2046042a880d210c904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x693874b94570512653206873b876546193581a9012342124570, exclude, color 0x4608a7207a056b189378492ba4239487a0398a8161321492360, color 0x146528b7759043843217bb97588702b1562a965043683132041, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273a03b667984a1a68449805b2b84969518b07650612132523140, (packedPaletteRows 14 0x2f010f5007a083d020e210710448484c11260486c80a6101b020d8096a20)) [(0x27460a89b9348017a85950b8723a94583175b9a50612132523140, (packedPaletteRows 13 0x178807a403d021a600d220a8a01c42120a08c80461023042d810ea20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x83256a71a97046984241785a7486257643a9943015231051280, color 0x0294758b16a5747583465097ab4956a09b2769b123213038240, exclude, exclude, exclude, color 0x0b733466599a02478b8735169a9678297b60456115425021430, exclude, exclude, color 0x274390856960796a7862b54ab8640143785938a1521a2543160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2507aa20386056147686184975b63744a58209758b31231413260, (packedPaletteRows 12 0x2c012d022a2815120a8885442262049084b8244b08258112a20)) [(0x432ab9846a505651a87107598487924248796b8a7931321012350, (packedPaletteRows 14 0x1310098026a401d0826600b22008a04c408a10810442640330819810ca20))] [exclude, exclude, color 0x1b572864b538583149047167a43ba634589576420a231017520, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x284594a7b204ba37813ab847587a29a8b961756103123032140, exclude, color 0x428a174b150567b36a9b47156824247850378a8631351092360, exclude, exclude, color 0x3465789ba7412a4901957867b63548697b98b56201231013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2136a368b5a74a8b574074568247ba087163b98b5612312021340, (packedPaletteRows 13 0x13802ba403488022207102082854092a0292c8096104b04258092a20)) [(0x2193b857637943ba394a78690246508a9167b75b5612a12021340, (packedPaletteRows 10 0x300974204a0444c0222811120a8880441222053048))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x236b0a93877a69423780b492a48b9ba367a7356119412021340, exclude, color 0x24573a08b5908637a557a124651a36478ba8b76012342124350, exclude, exclude, color 0x5739a2ba607a34b582b4716465165398707a2b8013452162340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x184566373870547b9422698197ba64329678ba98ba01231013450, (packedPaletteRows 12 0x8a042cc016440d120688124212609010447818232009808ca20)) [(0x147563a793b0547b642a9761645b72936a854b298a01231013270, (packedPaletteRows 11 0x25200a808b3003884541402089503086404308218110a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x832599867a491ba5158672a7b5b5629780ab776031321012430, exclude, exclude, exclude, exclude, color 0x1756417986a366a54818932a570482593775a89204231031460, color 0x517293b3481a678249b818674929487536b8763002031514205, exclude, color 0x216575ab08a17a45754b8837b54b28376aa6294304231013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b9438ba8382a4272760b456547b135670b8ba55611632023140, (packedPaletteRows 12 0x9d0055202660132203884542406109104896404b04258112c04)) [(0xb13258545a69677483289705a89b5097a8b2647364121a3023150, (packedPaletteRows 15 0x5f002f4017880bc0806012f00554081a023c8822280110488811c242a0906c80)), (0xb13594588a695624aa28350b679a406793a8438b7412162023150, (packedPaletteRows 15 0x5f002f4017880bc205e020300954101a0224c016440110448814c14299006c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02497a368bab4152715746ab3a6b573b856a06855621431013240, (packedPaletteRows 14 0x2740054802a024cc026441510288483c211e0892c8096104b04118112c04)) [(0xa439809a895b712b81b8749567b353275b8902565641231013240, (packedPaletteRows 14 0x2b8015880ac1056042b0115804ac01250812810f22028811c211a0906c80))] [color 0x184a29897376a30354a9838765b915287645756202614014230, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24353486a791606757061598b819709578b3a8ba9a12342024310, (packedPaletteRows 8 0x2c082520128109404b8841c409a048ac04)) [(0x162b8036a8457b9a22a8950139b780354b6874657541231013420, (packedPaletteRows 10 0x1a900d4206a083502226011102a8422c12260484c08)), (0x07a52346a898699283b6072a493ba178a60b9625b511342017830, (packedPaletteRows 8 0x4c043d401e810904838180c0511a016c10))] [exclude, exclude, exclude, color 0x2390b6a4678b23890462a7841b138950675a7a6149312b21340, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x307a6a925409716531835769269b559426780857ba41321812430, (packedPaletteRows 10 0xf01015002a043c881a2044c80b6105b041d8116c04)) [(0xa4991228b0578376b7158a6967894b23698a034a5b01321a42370, (packedPaletteRows 13 0x158406c04250812820d4084a02448806240710278485c112e028cc80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x63a08470589523217498652694359286404819a172351061370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a4b90b8742056134656154978b98a43258908a35861321012340 (packedPaletteRows 12 0x7c40160226a00f480aa105504266013140988134241e1097048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x478b15067ba63237b90247395a4b9a176b35659102412321640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x64329458b58170796b2a0b73642b8087325195368a12416013540 (packedPaletteRows 14 0x1b1013500aa084cc01e4413140a8884c42262055090b84254142a0615014) [exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, color 0x7a621596844083873970a6456a0a64912885a94123723035170, color 0x46b8057602637481736984b54715729860b8a9a213153035240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a5615276ab384235497049bb9465943b706242a8717231031a50 (packedPaletteRows 9 0x178086a40550826808310268484c210e090f030) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x06537863a4817b4640ab8794a6328b40a79a4b8217231013260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x458773ba3a70652b462a0b78a5964104968739b1b912142023150 (packedPaletteRows 9 0x11a004c401d2016821130078843c40aa090d030) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x5890443808697a12539743671464a975307a8a7213162052810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x80a6953045743275a2a4b5861468a73516980b976012312821340 (packedPaletteRows 9 0x118029a804cc026241311098843c2116090f014) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x075667b96840218451ba4857a85b735427b604799231231013680 (packedPaletteRows 9 0x15808ba4015081a281510868811c212a0905030) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9628741a827a0837459498015a5a3640352a98656512631031240,
    color 0x1864572a457a9692374839061a26a985387647183a04251015720,
    color 0x6775923aa6940883496082759154639804a562a55411342012370,
    color 0x598a278596338012a6443867a16977406218565a4302413715290,
    color 0x623658942789064730a726858357179103a6445aa413512012980,
    color 0x1aa93482954a827454730a9668594219765a87365602713013240,
    color 0x03a4389565602786a82564796a17979a158309544012312721360,
    color 0x685347827956a198519036a726583743290654a93701421a12480,
    color 0x53280aa9205617a546145879728949a7348603678041321912350,
    color 0x96753aa183281365967520945874a294136788404a01430260152]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_1090 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 1090]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 1090] treecertify704_1090 (by decide +kernel)

private def treecertify704_1092 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x1a6683a5054b572379490b6a87b624286b77b3180910321421350 (packedPaletteRows 22 0xa8411408aa0134882622071049828240519840cc02a5804288292814908a4825240950a0a8483412294814a112502) [exclude, exclude, exclude, color 0x168823495750675a368a28b9b2642a8443ab5b7041317012360, exclude, color 0x39586128b7450ab7a6057a81794708562ba9869123132032410, color 0x3128a904b29a5548636b871786a3b5289a47606130421512430, exclude, exclude, color 0x0a48b137a949032894289baba1865670762ba67163712021340, exclude, exclude, exclude, color 0x1b59b635a70672376478a421a534985158ab48a042327021360, color 0x0199b354b874b4722390565b7987019ba236156142573023140, exclude, exclude, exclude, exclude, color 0x7864203a58b369a63706584a89194ab732b9a4b120712912360, exclude, color 0x192804b5a093457b62a7879a85875a904a71856314351021430, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a273479ba7293319ba95403b7683b51b592a5468610124524130, (packedPaletteRows 13 0x1a00ba4035021a210504826043a501d210e9045448421225084a830)) [(0x1768005ab3a27339467ab36158682ba4287595469a10421521430, (packedPaletteRows 22 0x2e900f4107a041c88022209104b842540c2a028cc8096105b04218112a2094902a421d0a0e84874215a0c090496814))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b3a96ab875437183938a09752b94818b445697210125452130, exclude, exclude, exclude, color 0x29a5617b14054638497196238627a967544b884053231031520, exclude, exclude, exclude, color 0x12867a57409394758250476b392a0762199a556413135032140, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1496530798b045728412378496ba78647905769bab21213063520, (packedPaletteRows 9 0x38801c0425008e2046c1055101a24110908842)) [(0x1a753b873b9790243ba8049a254650a319b92b536516412021340, (packedPaletteRows 20 0x2a1045042a805714088483c141e090f042881844051d900ec2076081300a1601094044904241212052848)), (0x158849033b4b342796b4276908a690a713b79b856516712021340, (packedPaletteRows 16 0x3a40150816821330098825412120610c802608228829209488424281a10a90494814))] [exclude, exclude, color 0x217647099568a4a3760854756bb832563b48549120321512370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69301b78752b538652581a44561a84b7a423772010362461350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x083653475a679891746a7308189544607292b496b221213013680, (packedPaletteRows 16 0x5a404c880e204b090484254141e090f042a8182405299006c0255105a40a91096842)) [(0x16389407347b257854b0a5899b26aa7362b258a75614135023410, (packedPaletteRows 25 0x38201c04350826810d40289804c4212205508408284c122e084f030a81204050d8112b0004a042480120948902428520c21048e814)), (0x06756147ba1498358468175b72a53a30624284969b2b231031670, (packedPaletteRows 15 0x610030207420a8820c40a21209048a8124405158408908a4484a1425090a824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x784684a9b931052573b906a892b68017865a36875612423023140, (packedPaletteRows 22 0x1f800f8807c083e022a804711048845c212609030424608230229600aa20b488524229208690214425a142d0616814)) [(0x16382403b590479a738b6a522b798798350a78565612196023140, (packedPaletteRows 22 0x700838026a405500926011220488824422a204f084a8213c05159006c08360152882d211089044282212210614824))] [exclude, exclude, exclude, color 0x7488409a9a3b8627a3947082b7691078563a556112623023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04957ba92ba61b7b2946a1a68535687023a5b86431312012340, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a582543b9760671876979628a618242a8349285ba01317012360, (packedPaletteRows 20 0x3c0155202a81094025980045016240b11058842c41261088d0056402b08158116c02458022482d0912842)) [(0x3648ab8944970675186292538b15b342ab9a73657201217013680, (packedPaletteRows 20 0x3d005e401a900b420aa015cc0164401140b8812424121093050a8212c0911840ac0846015288212116842)), (0x35482493b9760671b9657b6284618252a83b5284a801317012360, (packedPaletteRows 23 0x1e0096900b4104980448802280910848824c2426109704278182320298408c08a6014ac029441294094844a40a90914842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa6397425059a562185a02387689778393679480140216413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31560784a7a412746463509654a9086a9b356a9275213013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3174a209758284a649ba9387b575b39b4a692a670610312512430, (packedPaletteRows 17 0xd4201a0434880a220b08488244410aa0610c80b60402c001220a90894485a14150908842)) [(0x4ab7a2058b2816393b40329648391ab5647859ba6810512412530, (packedPaletteRows 24 0x7d002602130055480aa1055041e600f22028815c242e109104276803b202d820ec08760102c01d280e90874811a2419090c842)), (0x3175aa02948ab54987b2937b8484b31687a7295a0610312412530, (packedPaletteRows 14 0x2f080b220a89054421a208509048423c109a028ec0805800244251212850))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x2156a03279688a3a5903826796415647a495787410312412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x817940982362726b0542983b63415746498566a310712519730, exclude, exclude, color 0x7548204a8a30316a3796734853298aa97045659112926064130, exclude, exclude, exclude, exclude, color 0x79a048835b8a3ab942309581b83957469a7b405210712412730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x612b583b9a8540639a4065475a412240758798a59b13126028310, (packedPaletteRows 20 0x6c403600aa900f40289801c8822210f102a848542112084502476803b020d600e90834813a21290912842)) [(0x84334a01b658b932798065487a9425293a796a751710126526380, (packedPaletteRows 20 0x8d005e102301054204a0154c00e4415140a8885c141e091704258125b202d8106c0205803240ad1094848)), (0x3847a20b4657126436806548b6275983257571a4a910321517360, (packedPaletteRows 16 0xbc041e00a290114088a011448262093084b8242409260296d00460402c0211096842))] [exclude, exclude, exclude, exclude, color 0x2167494b68b538b98a05647a981435788ba594a012126026310, exclude, color 0x938836141577245806548b259154389746975a7012926026310, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb517729086b684938a547247693082464983b5a011325412370, exclude, exclude, color 0x32a08bb6515a539406548248694a32678917467910321412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b74a93473528069ab2043b9717b689205876a965621683013240, (packedPaletteRows 15 0xe80070117480ba014cc0124413104a8812b20218414b0095104242111210884)) [(0x46378072aba58915428a983406917452068753a55621613013240, (packedPaletteRows 24 0x4d005e202e900d4086a015c240a10950508824540c2a0296d0036405b08258216c08b5802a882d240e910b4845a41251214884)), (0x3149ba937726b047852807594a689470583962565612831013240, (packedPaletteRows 19 0x56400f01155001a100d042a6009220a8a054422a209510278425c141a0908c80a6045ac02d440a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3197ab3868756a649728b712759485293692a40010351612370, color 0x893296544ab074685240869ab834308157ba965112536023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x342b80a85a968b2613464a25987591568705b9369713412015340, (packedPaletteRows 16 0xc801e2012811722008a03c422a109104226401300a9600ca20a4905241292052884)) [(0xb6a39254a92306149284053876a8b780a5983b955612416013240, (packedPaletteRows 22 0x2f4017880bc105e041f008d4801a1035009e20851027842441086048ed0076403b0829820ec0255803a881d240e902)), (0x0627643aba9780341822a3765b958156870b785a5814213016420, (packedPaletteRows 15 0x5e009a810d40249804c4212205508488285c10a59016b0045101a40a5120a884))] [exclude, exclude, exclude, exclude, color 0x4b2950186b729183a47a8b23658a61b05987aa7314312026430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x342950736457a5672809483a898a561228a1569110374124530, exclude, exclude, exclude, color 0x68a070262b99b147532b786368b3a489a839479410312412a60, color 0x04128734b9a8a42aa38640b76b9601823ab8965127673023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8379a62872b5ab739141239bb96a304586741b955601462012430, (packedPaletteRows 16 0x8d0046082301118023a4025009a2801104a8212b201d810ec0235102a41092056884)) [(0x852460345a4667719a2938761576429a85437a95ba01213013260, (packedPaletteRows 23 0x47002340118208c04460096900b4104910044126120f024b6805b202d8416c0826015ac02d4416920b4845a412d2052884)), (0x1495703548466775a82ab874ba86528a9b5362949b01213013270, (packedPaletteRows 16 0x1c100e020b008f4204a041d00ae2101104a8485c120da012c2096041300892408884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x39156498145a72a37674568827a97053b8a3165102324024190, exclude, color 0x281b834797b4079568095133a76850964746565162321021430, exclude, exclude, color 0x083b7a9434a98124875767b25a493850a51b458217231013420, color 0x2759373658964a48a896739a58018763841a746102124023150, exclude, exclude, color 0x248a49ab57a1729881295517b90957ab93a7b65303248014320, exclude, exclude, exclude, exclude, exclude, color 0x1a492b9b226639a7765a2a5b4904935b875a356301716014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x98674074ab3203a852143b56791ba845670657283a21513096240, (packedPaletteRows 14 0x278013a009c200e022700514808a0824241206150246604228805240e908)) [(0x0a37814824b9702b54a367b548ba4755670826536512613031240, (packedPaletteRows 22 0x270803500aa4055042a805314018844c1426091104238184b400d8412c1096044b00a56012a2094904a44252112902)), (0x37294098b468a127b631046598ab976b4a7683a75610328124390, (packedPaletteRows 17 0xf480aa0404c026440303028125c0515a00ac2026042b0095600aa2054a02a4815210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x546ba920697183789b903784128739856b4560b120324142630, color 0xa72460a9360341b4a7549687391b56606753bb9251213015240, exclude, color 0x4750794686367b3851037b2182b5a26862b812a510243134650, color 0x25876048924a636489a2407347980756a795165113532032140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7aa92095863573640176985562a948736843a9b120421312450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x987761345a9409523970567424b85350768b81a36b12b21021340, (packedPaletteRows 13 0x138089c024e00a29011420b8811c2129840ec0876011ac0294414902)) [(0x268571b4645709a6348390b7b97340356948417595123210216b0, (packedPaletteRows 19 0x16080b0115420ba0435009644151208821540c2a0494d0086045300a96014940b4905242292094902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x23b546a84510795173645baa78b5a6b78361a78012321026350, color 0x6437a570a9918b789606a754563895ab8923a50120342142360, color 0x36256417489a527a46768a853280a7531539879014321021460, exclude, color 0x6529a710393a53790658478a2b896427148a720410521481350, exclude, color 0x470581b65a992365056742697b6b03781784389312821421350, exclude, exclude, color 0x2369867545b09571a34ab358a4780645a46b79a012321426730, exclude, exclude, color 0x7956b76a04a23649480ba92b68304b868a436a8112321021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b4a936b9b108967a481a30879839ab704ab64565612321021430, (packedPaletteRows 13 0x58202c045d0422811740269101c481e208f084482123201d840aa20)) [(0x03b7a829b8915394a875380a71a27b827a1b94566910425152430, (packedPaletteRows 15 0x6800e90074203a042500a2209709028420c1216060cc804610330419810ca20)), (0x043b27b6a478901568a9824b733758b2a58b06a25611354024130, (packedPaletteRows 16 0xbd004d0412804f30019103c4826220710878824c241a085303028124c05218204a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x31667749a88524b8a0b914789a2b75ab9645624012521061530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35795b216485a369179380486b2798457646520012321461530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0184b8bab249367438236a4985a965457602a59b6512513031240, (packedPaletteRows 18 0x3080f8201a403d0806810f22078904442222057090b84254121e0610c8076083b021d8056a20)) [(0x0357a86b12448029157647935ab694157609382bab12613053240, (packedPaletteRows 13 0xfa003a805d022260052208890444422211304276082b02158052a20))] [exclude, exclude, exclude, exclude, color 0x46968235a90b53741709685b2816246378a69a9107125b72410, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x64a9562123329ba837896b4841a957607b93aa8012413051240, exclude, exclude, color 0x23479a85a4054789a33107985ab817b84a45689102329521430, exclude, color 0x4172074586608a396551478375941240894259a263138032670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x214a57633898b0b32780a746254566051a8978a55613412021340, (packedPaletteRows 15 0x1600ae841722078a05c481e209310288244c10ae060d02496402308298212a20)) [(0x8149a06735972b6325920746ab456b751a9a98355613412021340, (packedPaletteRows 19 0x46802310118408c10460423009540269100450022095102b8423c121e084d024b64023082d8046a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x283a749389b079528b4b1874791a8b397913256015452021340, exclude, exclude, exclude, color 0x029769ab7408346a18a749b37a629170ab12656413238031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7295618764b0543864291875a3458b26974817964a03231031650, (packedPaletteRows 17 0xf8807c045e010a82054082a0154422e2093050a8244c0c2e0497014b6404b08258110a20)) [(0x8a263937495068b17525ba78149b52547933b8547a01218013260, (packedPaletteRows 15 0x46202aa009480aa1055022a804d30069104c50262049090b8123b08118104c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x36a2b2895850795409a68b24588104a2a816446143136032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34ba70ab8a7509b822536b8a9865a168470721366412143023150, (packedPaletteRows 12 0x3c404e0212a0094204a043c409e085702496402b042d8112c02)) [(0x037b8a544ba8a6297954870b6483773068a126755612135023140, (packedPaletteRows 14 0x2702074801a0154c00a4413110a8845440a612130508821140c260296c80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x473a5b91952b8780457a297a483a7859289a756011432023140, exclude, exclude, exclude, exclude, color 0x0b9838449367b24b3089aa2678749a8b8a76456112123023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x34182679ba1739b49365a6a54705a4b7a975656202319014230,
    color 0x20b31978763a57847a381596983798a56045656102421a21430,
    color 0x7b5a948a97238a9b0297851456841b7a138a76b103142024390,
    color 0x37561974b6b21843085469835665487b87562a4201312025730,
    color 0x48a37286ba937412098a5b9415085463279ab5a107142b32710,
    color 0x208737446a43681896547ba49773a69096b1a59102321a21340,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x43955768b663b276135a927589014758a849592102423018460,
    color 0x128b37349629713465978a61b48721b059ba6b5405213063240,
    color 0x57b92979a3876b533168794634b708459b45642102421061530,
    color 0x2376462857a6a95b578a63145601847939a1898102143034260,
    color 0x89451767a42532742587691a36649180a7684b6305312021430,
    color 0x245676a9a2b374410369539a1605236867b94ab107124352710,
    color 0x234754b46a195339015a7ba5970576489b7a176102321a2b430,
    color 0x1a94a6b4043985897425aa85943568707283956271312012340,
    color 0x36b35169ba782743074913629b846574ba5464a102521021530,
    color 0x6457438a9571874236974a5b1a645760932a685201213013240,
    color 0x3b654a2a257231860871b354565487ba978b589102143034210,
    color 0x429b8a76581317451246829b68730269a89b756045351012340,
    color 0x2bb34a9a2374733a729b595873045768589ba89101512012430,
    color 0x0398a8656b26575671498259ba7b36903a19889102321a21350,
    color 0x3986594a627163b34a785a6892521680485717a107324024130,
    color 0x93278392b518a482a675b675ba165870a5b3878403412012340],
    shareMany (0x197ab48239a28074603ba5494a579605ba7823955651713013240, (packedPaletteRows 11 0x5e40070117300b8a05c482e2117102684234052d8204c02)) [(0x4a97905a25b078b14384b9171a37581375063829562245b013240, (packedPaletteRows 16 0x4c0455202a84154106a014cc0262413108988234408e1211084682144092d9012c08))] [exclude, exclude, exclude, exclude, color 0x04526ab89a076334976b819b8668a5b0b6a9885122314041230, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x63070a6a985128293a986755462857144273894170413513260, exclude, exclude, exclude, color 0x2b5061798a9a840371a6b96a7174ab694968768312423023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x184501395706a2964986574326a836578104a798b732124025130, (packedPaletteRows 16 0x1c011d20228415220a8903421260a0f048a8185409260288c80b6105b042d8116c02)) [(0x2b87916a3840a59b401459a24758930ab6719a735632561021340, (packedPaletteRows 18 0x2f80058082c015d401a9017410ba045d009e4413104882844108e0490c80861043041d8110c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a6683727615473a893470981529a79b2845456b910321412630, (packedPaletteRows 6 0x340054805a0434481a208f024)) [(0x07871b63b4a2393a594a6301b86927452a7b44569810521421530, (packedPaletteRows 7 0x6801700974807a103d04226015050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xa74739843042639a13a968552987896a4045665012521821430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86b7237056b1549436809862754563a9814729a8a010312412350, (packedPaletteRows 6 0x2340055005a403500ae6013220)) [(0x09a71286894734652475460b8345626a18738795ba10213531240, (packedPaletteRows 8 0xd004d08268207402a9102c241e090b014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8967a0324980541358625a79b12783a927872a865641315012340, (packedPaletteRows 9 0x178089a043d00aa6015140a8905442020a17048)) [(0x0968342a42517ba1746287abb9a587b068585b765634312012430, (packedPaletteRows 10 0x308158209a804d2026841140238901c42060915024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a89627597545837474902355b2a1139a6b26437ba10614312650 (packedPaletteRows 6 0x3400d500aa085500a2440f014) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x0491738a650374936a17582b6958276074591b6214321052430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b95095a4786a326410675985498b8b3694368146710321421350 (packedPaletteRows 14 0xb08158202c0416012ea015420ba081d0082601108458243c10aa0615024) [reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x38ab0792570951682473865a6895115687026738ba42413013240 (packedPaletteRows 7 0x1e202a600b22098484c211a0909030) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x439aa06786932179238048537a25738679a515465810524124630,
    color 0x8342a756294782162a434608979178a9a855a9366501513013240,
    color 0x488756206a9a39927613067158546248759753a10910243134260,
    color 0xa8693042846067719455978a152845a6234473a59321317012680,
    color 0x8569702a4265464730734985a87192a9861369819310325152670,
    color 0x34975a98a3878175246537a918a63720568296486501214014230,
    color 0x5aa935904467627417068593832a12746819486a0810325125430,
    color 0xa356278494751584632785092159698472a7a4386901213013450,
    color 0x1330982547a661795026479889a7498a631a78215645352012340,
    color 0x8a047229a4091846a7583469a19656258709768a5631713013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_1092 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 1092]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 1092] treecertify704_1092 (by decide +kernel)

private def treecertify704_1156 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x24350b1998a7b57a94634a069b197466ba0278630521213631240, (packedPaletteRows 14 0x12881730059103c482e211504888211c0c0d8414a2074a02224110a0e842)) [(0x28ba836b7903581a79495a04b8b792441a9b75466012125452130, (packedPaletteRows 16 0xa2045020e600712038881c42020886c406580324819220c90864821a140d090a830)), (0x073ba42861395a24957184950a9ba58a507368765612431031240, (packedPaletteRows 17 0xf4107a045cc00a4409108382443040d8104b0024a05a4221121684894224a10a10610814))] [exclude, color 0x47398b26a5305a84a7078394629a57609a1ab56192124042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a7659a4b6047135468170539b7904b5769864aa512123932410, (packedPaletteRows 20 0x2c801602228207402598044441620510908828341222061101406205308298210c0294824240ad1210842)) [(0x298566177aa0b889543037b842145b54769473963b21213051620, (packedPaletteRows 18 0x26880940289105450022215050a82454112a0851024080a4300a5440094034481a1401088a814)), (0x243679a4a40685b168718705395b9708456395678512123932410, (packedPaletteRows 20 0x2c8016020288094204a015c882e2413104a8485c0c2e0486c20a5805250292414910a4825240a1120c848))] [exclude, color 0x312b94078a986ba45627a95037510a7864b2a56139312012430, color 0x24379a0556148b97640b749b873b95868713665162321012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b9a881645563423a45346781a4799b2065728ba6701213531240, (packedPaletteRows 22 0x340174402a105d021e805530088a0444222208b04858214c0926028cc4096101300a9210c848b4223210ad0496814)) [(0x0a7781295435842934543678b146a9680b58a2b96b01213531240, (packedPaletteRows 19 0x6802a841740879803c882e090704228124c051d840ec087601124129204a84864222a10a5060c824)), (0x0a867918455934234ba346781ab588b2095729bab601213531240, (packedPaletteRows 15 0x6800a840f4026980348826210f102582113009d600ea2094284a122d0896814))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38529905a479368437705b216a04169a1a7b856123b48041320, exclude, exclude, exclude, color 0x087a69845649a3695367829a781860747b143ba102123432150, color 0x1645637a74b29341ba4989b8410398b68296a780213120b6340, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x509a02459663a0b7938675ba428977168501a3898b12123732140, (packedPaletteRows 19 0x2f0017080b8085c0125022a6017220984824121a0847030b8124b0411600894044885240a11210830)) [(0x0a52a489b6513063894b286a8945a176850328a97b12453032140, (packedPaletteRows 12 0x9a083488261213030980a4b021d208e84414211a0c1d048e814)), (0x4b5ab0256930947389748b5a2a6981867508137a5612123732140, (packedPaletteRows 20 0x4d002620130409808ba205d0222804130068481c1426061301406202b02158056b00b51052421d1206830))] [exclude, exclude, exclude, exclude, exclude, color 0x035614278aa60738b8a5496278176850968a759412523032140, color 0x36798024a52384a785973164577965845b879b4012163036210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072a82a6193b84b79439b8a6b167897162065387564a213031240, (packedPaletteRows 19 0x6400308114207a0854880a204909098224409058104c024510524829210a902b4222a108d060e814)) [(0x0928713538b97a8642478ba541597a678b05b3a26561412021340, (packedPaletteRows 21 0x19000c204d082682094089a015c12160845030261023042d8046b00a5101a480d209690294284a1125084c814))] [exclude, color 0x79482109a32648673854709b576105765b62869132413085240, exclude, exclude, exclude, color 0x12a788024705b193347695869bb97160a269896348614017230, exclude, color 0x91267a3983b2678b065747a468504298b481a48103421b21360, exclude, exclude, exclude, color 0x2395617a408935468426b61b844537897b845b7021312051360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26873019a45a6788956214765397a63b5973a2b45401298031260, (packedPaletteRows 15 0x1d00822815050a822440c2e0496c40b6105b02218042b00b5100a42052056848)) [(0x19279076845a30526439b8467a8a3193a65687245401214a31290, (packedPaletteRows 23 0x4d0402600f220b8885c242e0a11048a8215c0c0a0496d00b6205b082d8116c02b58032882d280e92074845a40ad0906842)), (0x19239270b4503a85674a7b96486a8198462a8467b401217631290, (packedPaletteRows 13 0xb42039102c480a204f09058182c090d8804c02b5804a880d0906842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3681714b45097a723468a7645a49535a9a28656201238031240, color 0x096a38494a3725298568a05944565b0ab213a65113862021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86a551476403922a39637a5b19879ba44759672102123035410, exclude, exclude, color 0x49832057a7a631a5976a5049b2470b576578356123416012340, color 0x189a2859046a37259795836a671827988356765401213031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3281984ba7a4750b37990a25186597806a7a215956143b2012430, (packedPaletteRows 18 0xf20078103c04350222601110488814c241a0909042980a5b401d8810c0245802240ad090e842)) [(0x0b3842859671a647a5b3920b56a51389a084286956143a2012430, (packedPaletteRows 14 0x2f80174407a105d022e804f22078900c1406084703096083a242d0916842)), (0x2431890b6750415695a8763a943a826a8b0b951a5612324042130, (packedPaletteRows 15 0x5e0092805330098844c4122121105088185b401d8214c0874882a241d0a08842))] [exclude, exclude, exclude, exclude, exclude, branch [
    color 0x0b57264943540856b4695b83a876890c76783121213031240,
    color 0x3247769b890c467c580673c9b0c59a5b23564121213031240,
    color 0x02a583bc790347a439756b5a36570b972476b121214041230,
    reject 0,
    color 0x3a4879b22870268ba9307bc9a079ab67c3654121413031240,
    color 0x73190047c4908894a46897a1654a6b0b73b81232321612340,
    color 0x584492587a397cb54a7309b89786538295b60121213031240,
    color 0x423a501686c64b89c3978a0259b56cb93a6a1214213093470,
    color 0x467352465a6a9897535a46937a03779235180121214074260,
    color 0xa392896b7048287640b739546b0767328b654121913031240,
    color 0xa248007586c35b8644196a023ba08455a8c61236231531820,
    color 0x326679a9b8a03c798a03c8744564974829b801212134712a0,
    color 0x432a7b2899057298454a87ba378291875b560131435031240,
    color 0x0364547645b9056a9b3c149a4b6a07a1868c1232321052640,
    color 0x6385746a596194774a392627585709328a4a0121813023860,
    color 0x093654a792480564863a1982aa76035a97671121523023540,
    color 0x3548c2780257bc449308b5b7c0b9ca6923659121413031240,
    color 0x34a72c8b86084735a4970538867075656c569121213031240,
    color 0x37255b6b498406a79a094275508ab792a6461216314012350,
    color 0x27a44385980457896894c5b966c9736507950131310271342,
    color 0x34caa252889708c5034ca9465081b9c832b51125413093240,
    color 0xa7659428303567c0436b79456b09536975792121413051240,
    color 0x89106972354a8377543a093c958cb4ca57ca0121824721830,
    color 0x7647c1584308729c8053a72454aa04c54bb81232198035170,
    color 0x24874a5b870c6934c70c48a6807ab56923653121213031240,
    color 0x64264851859a14683704259a457a9752a6370123718028640,
    color 0x36978a40542a72c6027a84b59407954c36782131316051320,
    color 0x833a2b9a824c45b7490358457570625b839b0121c13751240,
    color 0x3526b479350b8655497b6373ba47086b94680121219431250], exclude, color 0x843a7b749a017a25596384b14b9826703628565215613013240, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x46295307ab9318748b8a3527918965962784656015412012430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4207917236678954b6358471a6539306b59a2ab021a14341270, exclude, color 0x4687a630590194b8830974517b48057632975ab212613513240, exclude, exclude, exclude, exclude, color 0x037438452789a0b597a2513a519b4b5012ba456918382012430, exclude, exclude, color 0x35591b6472b9ba75172a5499a835a81b2897a46003032123051, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x267ab93b856109a436705648b9826340b878a1577812321012360, (packedPaletteRows 14 0x1710094209980248812241311098824c409d8114c0244821a40950908844)) [(0x293a73078b64b1a58960654778a291ab038645988912326012370, (packedPaletteRows 16 0x4a204d0416440914038815c2412090904468212c092d8806c0244812a12150896842)), (0x6408a3ba0792581b549065475298aa34028183699411326b26350, (packedPaletteRows 16 0x6c40151012810940289101c482a0495014768013021d804eb00b4a03a421d208e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x840ba9238676177946654298a434058713549ab012321712360, exclude, exclude, exclude, color 0x021a86438a43b9389aba84049a9708b6796b265123612021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8467695b10922648075469284573049845b78a9312321017360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45aa9132bb80657631a2049a75359646708939748b11362072150, (packedPaletteRows 10 0x1340098804c10160413008f22028481340298110890)) [(0x237b8904765065138ab4a189758b524a4387059a79123210123b0, (packedPaletteRows 19 0x36200e805330098a04c4826211310448485411120614c10760432c019440c92064883242192094890)), (0x2a35705868a9b416543481ab07b462a30768567979123210123a0, (packedPaletteRows 17 0x178089a20550812821710848484c14260913044480a23022d6016a20b4902a422d2096890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x52899637b708564a40a29653a584130798a4178126132043150, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x32147b4685960648970a78b427893bb098165a6123132023140, exclude, exclude, color 0x41769582ba30426ab734865a16b88015475ba78022713531260, exclude, exclude, exclude, exclude, exclude, color 0x900b42398a680a3168189657465434b59054ab5216321a12380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa34250326b81b881a799684a734915a7160579a36b25413075240, (packedPaletteRows 12 0xad0006400a440114098484c14220493014461033041d804c890)) [(0x041253a26839701487967b598358941a7507658bb926413016240, (packedPaletteRows 18 0xea00941029101c500e204b04898210c092a0294d00b60852c02d4414920a488524229204e890)), (0x03749a4879ab901248b78b34598b154267053a286515213013240, (packedPaletteRows 16 0xa98054502a2415110a88454411e120f050b821130819820cc0866014ac019440c890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26380179ba893732ba94b63a849ab7a81754667104126024130, color 0x230461898a45738a62a690b355467b9897258b9106213731240, exclude, color 0x7653489b35675273048269b2937ba0578b5629a112416018540, color 0x1896403235a23a598ab7956a95166570b72835b721813061240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0179b842aa36437834925a74014563907b8b29585616562012340, (packedPaletteRows 14 0x2b10115001a0144c01e4411108b88114242e0850c20a6083b00a96010a20)) [(0x382950a4b2b6387498310b29a5456a95018b81955616462012340, (packedPaletteRows 21 0x7a003c403e080f00878027a1045021e440f120b8213c0c1e048ed00760813009d601492074883a411d204e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x629a473489a6538561b327a87ab5074652b9417011312062530, exclude, exclude, color 0x274a8a9335638891741027b4a4567a3993a2756016962012340, exclude, color 0xb8694037720563791a3298b6a92ab76058724a9111368082730, exclude, color 0x1a53973b948b29a82870b93761809a456a45b56431512021430, exclude, exclude, exclude, exclude, color 0x3569124a7b06547b830748128986079358764b4912325082610, exclude, color 0x0b87239468094726198a47b3a87ab280a217b56413a36013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6588b1734b996a2375834056719b4056847a42974a21312021830, (packedPaletteRows 15 0x36801b100d8080c02360096a00b4405a042d00ae120104486013ac02d440a904)) [(0x479560a47671b9328412384b81ab4b3687a9b63aa801312026740, (packedPaletteRows 17 0xba007a2015041e804b300591004411a120ad0026102b02158054b0054902a4215208a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x98651396a54756237834789b7a287802564562a1013240b1530, exclude, color 0x291b96437a4b9532788574a465075896387b265103612021340, color 0x32a5b9764519a9137b865786356058a7a658787021312026a30, color 0x0389274a4a5a0394852972b1987489a0a97b465112735032410, color 0x12347a09a6b85a3b08436b84165068476b57494321512621530, exclude, exclude, exclude, exclude, exclude, color 0x24a84769355b067a075689b528708643639b78a112421012450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x078ab9316542508a4573a896b4926675894156a72612321041530, (packedPaletteRows 18 0x2720018043a083d02266011220b8844c40ae090904238181b40218110c02b5805a880d2406908)) [(0x08ba821751473b9246a610a8b3a4639807b7a2655646231031240, (packedPaletteRows 15 0x45102684114088a014c8826240510498181c0915840ac08b6012ac0252082902)), (0xa436025675189b74b8130875b219687056b9b8430612423532410, (packedPaletteRows 15 0x57002b4015900ac2056082b01158049c013d080e0612c4036104a8815210a902))] [exclude, exclude, exclude, exclude, color 0xa5449235718b6a8130965839a50567486b24991021312b82430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5291a3a486a01bb348998704567b32462891a456041b325652130, (packedPaletteRows 14 0x17040f808b9101c441e210d10498483c122a085703006203b0425810ea20)) [(0x3297bab9681047b76135630984948250249574568a11326052130, (packedPaletteRows 12 0x5c081e022aa015300a8a054482a2215108a8825c0c2e048ec20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05423476b8769731b65970248a482316809b598213135052140, color 0x38ba7a8a9160454b136b5087a7b902987446585211326462130, color 0x27a335795603816a849a8735a89184097146578012426162430, color 0x697303835b4722b647b5609285965073818499a112124045360, color 0x648027a3a8395834b36089a7239aa984b54565b012b26162430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2b3810a4564a8735b407456b8b18679063867b95021215631240, (packedPaletteRows 15 0x56202b0415810ac0456008a840540279103c481e049301436104b04258112a20)) [(0x2a96796b4503483ab4278349b614879b69a8b2a75601213031240, (packedPaletteRows 13 0x3808aa203d042a811330018844c409e120105078183c0525804ea20)), (0x1769aa3b49034825b8967845b3b451756708b2753821213061240, (packedPaletteRows 12 0xc205540022815120a88854422a204d0306610330219804aa20))] [exclude, exclude, exclude, exclude, exclude, color 0x147aa7898042489b67b9a83b9a175670862393b321213061240, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3186a275b779408597404a6583456a095279b2a35616213031240, (packedPaletteRows 10 0xf800d22088905c241e091504478214409098054a20)) [(0x2186434bba70a5873a6052a7b4456ab0358937825616812021340, (packedPaletteRows 13 0x58209c014d008e600f140988124121e089304296204b0825820ea20)), (0x0123bb5768a749548a32a7058146589a0767592396131420423b0, (packedPaletteRows 15 0x1e802ea0154401a012c882e2817120b88844410a1215048a8212c09298216a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4ba6305627368894365019847597205618579052131247423b0, color 0x528727969a8303b4a5a4b78465703b96b38a996015452182340, color 0x7a30074b698063756598314583843a60a139749122521612750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36945146560ab82137b7243a92a51b8a9658b596a401213035620, (packedPaletteRows 14 0xf004f4108a0124880a240f090782804111e028ec4096103b021d804ea20)) [(0x720b687045395492b8604675a38966b2039146585811235931270, (packedPaletteRows 16 0x7d003e201f040f8083a2055020a8057300a88444412a0914c40a6101b02298054a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3845697b5262174692678695480784357a35948101312025360, exclude, exclude, exclude, exclude, exclude, color 0x49859325a270139a3684776a58017a85a248668102314745230, exclude, color 0x768464560983285b076b9b35949a036519b5758211237031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1b37204456987879083965bb296376b03a935ab5012125632140, (packedPaletteRows 14 0x2b8015a004c4056102b0103402891024241a0851024780a2310118208c08)) [(0x21a89650465087937340a59678623a39487b794a0512125432160, (packedPaletteRows 12 0xbc013d0206804d30068a05c40960855024b6205b0429810ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x27a97484594358a3896a43a826160873639a750012125632140, color 0x09abba86a7640682769a43564b14785047b9298213132023160, color 0x39924858480b34a06b5482ab9607a35965a2956112a38032140, color 0x28865570396a74743095895b24108756391786b412123032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa132b04987b845987347895b98b17715960695b35622413031240, (packedPaletteRows 16 0xae0056802b1015820ac0856022b00958026a0114881a205704468211c0c0d840aa20)) [(0x650981a0a4b7876323284905713540568474a2752931612481630, (packedPaletteRows 14 0x1b005744099804c880e1217050b8245c112e0856c20b6085b022d804ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3568a43b4591a014620756497b216079238ba9756921315027340, (packedPaletteRows 14 0xf004b420ba0144c02a2415110a88454412609170428680431021810cc02)) [(0x73a6816bb3a24095a0923a5618b9340598b2584b5641812021430, (packedPaletteRows 16 0x7e003e401f100f8407c083e021f008f8023a1044442a0915044a8214b04298114c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2388b74a0425795a410465a897b8363092ba59265611b35031240, (packedPaletteRows 12 0x2c401d082a804f220b8904c422a204f030681243102d8110c02)) [(0xa384156403477b659902b58321986b7058685b495621b13031420, (packedPaletteRows 16 0xae0056202b08158209c0856022b00958027a101d0092441309028243c0c260292c08))] [exclude, exclude, color 0x75827456930a345615648968a53b9a27b294704011234631250, color 0x09b2aa3693047616839a532798785430854175a142521082460, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x975a1439ab239068a32306a1498246a075648b784512721081730, (packedPaletteRows 10 0x27100d8209c044e011e841140859105c408e1217042)) [(0x5b9a1283a3205467329346019878a630658478a74912651071230, (packedPaletteRows 10 0x17100b8205c045d402e8817420ba083d022a1205042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x25a88a09466934349561367508b27705b19974150512123732460 (packedPaletteRows 8 0x8a805488222811108888244409a090f024) [reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, color 0xab361874584907256a7563819a28473a39a2550061215431260, color 0x345a95b788063b970478a25b49510729274159a123138024160, color 0x4380a29790b237a496a824bb751567805b43a67813614051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1362796045864aa3975586729a21527308ab8a420401314521360 (packedPaletteRows 11 0x5e009ea0114403a0134881e210f102484844122e084b014) [exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, color 0x2453180ba64393749a6b55b268092568869baa8104123652410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4b580b8372903a3746942b8515a7b8391602a957a715412012340 (packedPaletteRows 9 0xd8104c0435040a804d11068483414260911024) [reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x4892735538ba291a406787b84a30857b627a195012431a13240, color 0x4102458754637586579046728a23a861ab831ba017325612340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x814930a5b709653742456978917b47b1a90a39765626312021340 (packedPaletteRows 10 0x2340119008c40460223009180269101c412e1205030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a8a93960759b44753ab68476a12578093a7856b16513013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x048bb797a41028b697384b6a617a9198b703a9675626213013240 (packedPaletteRows 9 0x154404a1025020e805710838814c242a0883024) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x27853256a609415481a403786963987980a656457a11324092130,
    color 0x631982a64534759725471906a8a841698352a5795601237031240,
    color 0x42542796a803716987336a078554680a529753899a11213054260,
    color 0x026075615483a4379a84067548396a92068267a59a11235831240,
    color 0x3896201465045a4734796a15a27565378608a6977912321082340,
    color 0x73a8418769403794a90a57321a538049758852695621512021430,
    color 0x6405205a8a9159a8798035747236537801a43196a612324742150,
    color 0x9a62382853644179575429038419a17692836872a905713018640,
    color 0x37041515a092834a641a86756987398a6707a6985622431031240,
    color 0x86042a72304597a464379a855a987291a80a83726515913031240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_1156 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 1156]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 1156] treecertify704_1156 (by decide +kernel)

private def treecertify704_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1438497aa650b743296bba31977a6522b69a55966501321021430, (packedPaletteRows 21 0x11a004a4025080a80913008910045026211709058214320218804c2036043ac011441094084904242210910842)) [(0x2379a056a16b3897843a1938a589a724289766455601421021430, (packedPaletteRows 22 0x2f08058203a405d100e810f22008a024412a1097050b8245c111a084f03076405b082d810ab0085105a48152106848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24876a488b303b57539317298597319b5891765102452012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2381374b46704989263a367957a36987a44a256011892021430, color 0x24764088b5a8355930a72483984b516407b199a132152032180, exclude, exclude, exclude, exclude, exclude, color 0x3798a1714506a4824a95796593274986377a565206231031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084981b3a79736a4ba832a78096a39b27069bb945612164042130, (packedPaletteRows 21 0x114408a0445011a210709028423c121e084703056402b1011820ac0855802a5015220a90824482a1415090a842)) [(0x01995736a8384b04a35324a5966b593268950ba65612184042130, (packedPaletteRows 20 0x7c8045101e601322078a03c481e220f1087882142122090ec8076203b041d811690824483a141d0908842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x713ba58425a98b475a32409788493157469b5a6012312012530, exclude, color 0x948a77393ab0a562b843059b594305648752b8b211182027130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83b962794b071a396b096571573646059b7ab56214312012430, color 0x6a84730a949b056430986455169808651ab5648122213513290, exclude, color 0x06a4836517b0637a32796487b149597460498b8215312012530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a2b92064a617949b477459b845b60879253a65a5613321012340, (packedPaletteRows 19 0x5e800688154208a0414421e121104808220c10820284c08860202502d211090484423a1221088e842)) [(0x382a94077a41795678a056989462a28a95037b565613321012340, (packedPaletteRows 24 0xbc014520068811408498034881228091204888142106084d02426405b102d8116c04b5805a502d2110904844222122d088e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x472652a8a7b389b537a42184b5301587ab89156013472012340, exclude, exclude, color 0x3499a066820415a67858947825796a78301567b213321012340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4937260b82a31b74588b9a09a5472a58b715650013421a12340, exclude, color 0x07892436a273563ab5b909517b1b305a97a2156419462012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12860a72b593708947b740915a4a38b93a5782b50621431531240, (packedPaletteRows 14 0x2f1005480698034882a28091089822440c219010c1095105a4811220e908)) [(0x2a4701586a1b9a378944960285983658309561a50612432532140, (packedPaletteRows 22 0x2e8815420aa040cc02e2811084b8285c122e0896c8076105b04118116c04b5805a881d2416910b4845a41251216884)), (0x24967740ba13a683ba1a80b2549b587103a8b5950512432832140, (packedPaletteRows 17 0xda004a0434881e240f11098843c410e090cc806610330419810cc047510224219120c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x9a10746a468592379102578754863897506456a123362824310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x674812934a086791a483406525a68405178a9a5213273073140, exclude, color 0x62ba308479075786924768589a64238ab640a9b114231013270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12867394ba97408439aa0571869378a0ab4794565621321021430, (packedPaletteRows 16 0xbc405d200a8405408698044880e221709098243c10a20490c80b6105b042d8116a20)) [(0x95376ba332a248619a404895738762a125986456ab01124065130, (packedPaletteRows 16 0x9d00460227004b40879803c882e281712008885c422e2090c10360452441d2108890)), (0x2679a068b19725a83641389a47394a88a742b4565401321021630, (packedPaletteRows 18 0x2f10058086a403501264401110388444211e090f04276405b081d8116b00b5105a480d2216908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1726a03ba94a58739a8961b2659b9b785a546b5301721021730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1259038a4784a47ba9ab1982b8579a482778b65301321021430, exclude, color 0x358702998a5a6b57614a3b9497ba194b28546ba201426061530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a46726a82b0957a583193064b98b50297a18456b811324042530, (packedPaletteRows 16 0xaa403d082a821540869103c480a210309058423c0c2d9008c2075803248192092890)) [(0x362569471a7058258417890346846a0124675479b913213053280, (packedPaletteRows 21 0xd480aa024cc026241310898823c142a0895024a80a53202d8416c10b6025ac02d4416920b4885a41211216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x31068409760b589256ba59745b7a498610564a5213213913620, exclude, color 0x734a638926a6a1572875a94456159436808955b0124120123a0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xab895301857b72a491a8b4338b247a958045670021321421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1678a346a8b24b739bab39789b2870287496a4565601321021430, (packedPaletteRows 12 0x1c404e021a900d4106a043c880e2101104b80a4b08116008920)) [(0x24897b968a3a737398a1a8653527901549627645560142a021430, (packedPaletteRows 18 0x2f2009420b9805c502e2417110b8840441061211084a8215b202d8410c0886021a88152102884))] [exclude, color 0x8260aab7b954331a679b63463798105798456b9201124842130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x137904b3a7b692786a89613a8235286a9796865401421021430, exclude, exclude, exclude, color 0x1687a397854693479a8153a8570246a58745654201321021630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a67823a8b37509b3576905ab8ba28909b8174565021126462130, (packedPaletteRows 19 0x2600a29015440aa10550126441312038281c1212084d030762033080d6016a2044a022480d2206908)) [(0x48a57a066529171b243329540a9831507b45875bb614312028790, (packedPaletteRows 17 0x78104c0435202a6015140988454411a1205042380a53102d8406c0875104a500d2410908)), (0x48956a077537161a74828354099521a0a24676b9b214213035680, (packedPaletteRows 12 0x3c2026022290114408a0454c02a22131083821140c0d8214a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b69807450249946b57b6581684ba9683058675213312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b9a0579450361923643a07b14769250864797ab8b12253435210, (packedPaletteRows 13 0xd802ba400d022e8095300a9102c42218810c2086043ac0214410904)) [(0x157a47236930859a3b884695296b70629841b456b831125042130, (packedPaletteRows 15 0x2d201e601322078903c44022087048080a5b101d840ec0445100250292416908)), (0x784a94ab2a32b0983260659ab329810985a4b6b55611436031420, (packedPaletteRows 17 0xfc007d003e401f080f8207c043e011f00514808a081c111a084ac2056042a88092814908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4388a549b0663ab8057845b964b940a356a2976211531031280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2789a16415b39769378071968b846ba3b7625ab55602231031240, (packedPaletteRows 7 0x25201e810909008282b2011810aa20)) [(0x2177568416b394384a504815a79a5788a76b3ab75602261031240, (packedPaletteRows 13 0x58209c045d100e8407220b8a034481a211108408285c120d8812a20)), (0x1253b7a42603a86835bb78956a8a72b9b7513a975601126032140, (packedPaletteRows 15 0x26201290054047980344812121308408284c11260488c4046102304118108a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x27993b4150b495687a8a73934b8a836725a7865102261031240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x12795824608579734a327a63a864a7561886365401152032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23947085a896b5735648467201b4810a6b395657ab12132032940, (packedPaletteRows 10 0x23020f4203a040d0126281304288183c09220290c80)) [(0x263560894770563587447952818b91947b360ab4b812132032650, (packedPaletteRows 11 0x56009a900340478243c10a99014c40a6105304298094a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9a5607728340887136629744655374a6982b9b8013152452310, color 0x3495677a604155242086379978675019b4ab6b1123213043520, exclude, color 0x2b640868a3045394453796887b1986b7205799a712213031240, color 0x93261478ab0738ab0847a39b94a019872b2796541a213031240, exclude, exclude, color 0x25590878147968367407b8967516859024b439a312263031270, exclude, color 0x29540845b073b864764528183b931684a0a891a6121320329b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x418563769591b5b5a46a4862239840234ba857b88a02231013b60, (packedPaletteRows 17 0x98804c013520068403410b9104c502e2415090982804111e084ec8076203b081d810ec04)) [(0x1685637b9473989524b4b6588736402548a392a6a401231051270, (packedPaletteRows 11 0xe201e880d4206a024c88262417084782804111d810ca20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0a974176a597364593602254a832105798583861422a6031740, exclude, color 0x253b85a7b017353617945ab46576043ba14a668102472a12350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2856408a6750373a57a45b86b7649139654804969812132032170, (packedPaletteRows 14 0xb1005810bc044520228103404b884542116090b04278185b10158116c04)) [(0x58bba08a2630a67392645b9a6954b139754809484812132032160, (packedPaletteRows 18 0x17400b8405c0145201e84114108a040d012e600f220a8421c121e060ec8076203b041d8116c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x71358782745a49206547835a484a861379b919b012a32032150, exclude, exclude, exclude, exclude, exclude, exclude, color 0x67a40842807567254678a7854a13956480ba58b312132032170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a36437567b22965808451a37ab249256a74b4568701321041630, (packedPaletteRows 12 0xaa104d010e211310498424c112e0841014961043040d8112a20)) [(0x1a3b8536ab277254a974b13634268069724ba4568b01521041530, (packedPaletteRows 15 0x4e041a9015440aa043c8826220b10498484c1426060101436401b08198090a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x14958277238596a3695879a83604a8692167a56201347041230, exclude, exclude, color 0x196537875487614548a19a83450a7293855279320a23101a740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14597b5b7a32b0894a039167296370476592b6a55631421021430, (packedPaletteRows 14 0x228405408798044482a2215050881844092a0290c8026202b04158110c04)) [(0x079b38a87415a02b99384b2a6a359a45b98704265611352024130, (packedPaletteRows 8 0x7a2015081e820d408389034422a1083044))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x17b9063a9a3247a80985163286a927609a65756441521021430, exclude, exclude, exclude, exclude, color 0x8aa5094093b2b131586799b841429758a0635b6152243034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273ba1985149689a736047859a287875620194560401324652130, (packedPaletteRows 12 0xb91054500e221510458241c0c2d9016c4036105b040d8116c04)) [(0x174b06a9903a23b9448a9157a956b3725b6a08525621431031240, (packedPaletteRows 9 0xd4807a203d021a121304488215b08218208c08))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2890a6b406b394b8b15a9865391a7983208a965142236031240, exclude, color 0x28a0b17936a49b760197886a7b1798602a7a865342263031240, color 0x29684375087b960759b1378349a4b0932835696112245054210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16873899a370b524937a950138b37620459a74565621421021430, (packedPaletteRows 8 0xbc0435201a840d410a8885c422a0a0f042)) [(0x06a32b6417943875b8918406733984b875069b765621251031240, (packedPaletteRows 8 0xad004d101a811530079101448221093042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05789abb34396887394257014a67a148390264b5a212235051870, (packedPaletteRows 8 0xba402d0826220d10818825c242e1087048)) [(0x60ab180b94348742b8a90a46537b92a7910685368712213631240, (packedPaletteRows 8 0x6c802e008e881341049105c242e1093030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x037b17a42769aba3b9580536ba9272549607b9455616123032410, (packedPaletteRows 10 0xa808312088880c422212110506824440c2a0491014)) [(0x2a9307b415806578264167936579439826750ba35641251031240, (packedPaletteRows 11 0x1600aa9015440aa1055020e808f22088a04414220911042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xb67a0482951085437a2b9738384b98531b7a05369712412032540 (packedPaletteRows 13 0x17a00bc205e009a900d4106a0435012a221509088425414060909030) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x48b390a5921ba87a5b83417a48208a173953698012415375240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x69a80a9b782413ab859b3a1434258825647904567101321425630 (packedPaletteRows 9 0xda006c40360826900740809802c242e1091014) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x36a7709409a51235a54916b7965b1287653908a6b512234034210 (packedPaletteRows 6 0xf010d42019103c501e2111042) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x459859a648073823647701496a8a964367059825a212231031540,
    color 0xa69a7266174738234851829506849a55486733595901241031720,
    color 0xa89582629637104693760295484560354791a7455a13812012380,
    color 0x29a5439976328a78a3678165813571a4750296455601426021430,
    color 0x254972a5a90678375a7408566384980632a499833411125062170,
    color 0x72a88341769a39a7591478366a3982580974a5464601521021530,
    color 0x02469504a03723874746851957964387269506a58911231536240,
    color 0x78634145a549293a64197a089765832a897568a35602251031240,
    color 0x2a308a14927a789651986703835760764582a6545641321021430,
    color 0xa552939886534368a284057961784973642517a91401160270382]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_1282 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 1282] treecertify704_1282 (by decide +kernel)

private def treecertify704_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x174850ab425396463b78ba9654ab26727ba9735a5601123032140, (packedPaletteRows 20 0x8d000e0807004f4109a01348802281709038283409219010c4046044300a9600aa2084903a40a10910842)) [(0x18a7507642538b46b73aa38654b42572768936ba560112a032140, (packedPaletteRows 23 0xe080700494808a044500822813102a8481c120e089304296404b10258408c0895802a8825281292094843a40a10910842)), (0x21b97b8441609a76483aa465377391437898a7965602216031240, (packedPaletteRows 22 0xb0405802b98004502e2417110b8845c40aa1216c8056202b080d810ac0255802a8815280a92054842a4095090a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2417903a846ab947ab68b969ab853b895639165102321012340, exclude, exclude, exclude, exclude, color 0x23186059465374478566475897958a93a89169a102234031250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6932058b768ab33742768155b879a3767139698102541012350, color 0x2965037a457851a4934a8627a85446989864a86102213013950, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024438a6b73197398a43892a05a517868a772a945615512012430, (packedPaletteRows 24 0xc805e200a901130099104440ae120d08468221c0c1a0288c80b6205b042d8116c02b5805a502d2216908b4815a14250916842)) [(0x0948748a23819603b676a2b738a513b76a0b2a685615452012430, (packedPaletteRows 22 0x2f00534803a104d042681134023910244812204305078220c108d9008c0294a05a44212104902a4484a14150912842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x2377308a4924a595438019a3759ba50bba82956114852012430, exclude, exclude, exclude, exclude, color 0x0a78a6579123605438415968a42998a7389a565123426021340, color 0x0481978621a350936a57a942a96875608469156312724042130, exclude, color 0x043a5a982a976985385694a2783675809468556112324042130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x036a75427a9a847642985033b8955476a82b4b4110312512730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa123b497563704bb9a60754624a19637248875a39810125625310, (packedPaletteRows 14 0x171015840ac025d08228047300391024409e0911042b8122b00a56012902)) [(0x798391072b76438a584065474219553a09886439b512126062310, (packedPaletteRows 21 0xf8087c023e00a690154209a081c882a240b08486405310218114c02a580525029211490234425212110894842)), (0x0136489b279b854947a4708a72a693a5069a56375612321012340, (packedPaletteRows 24 0xbc200d10068051300991044481e211110248485c142e0917044b8211c092d9010c40b6045b00a5600a90274424212210890842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x014739527ab83085a36baa27853a86b7658a156412421012340, exclude, color 0x7836548b910237b6057462a6b79264584893556110321428370, exclude, exclude, exclude, color 0x238998a47ba410397b0a487a7870ab861573656612321012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0835634762a7491754895107632975aa85094b9a4a12321012830, (packedPaletteRows 21 0xd4808a2045008e2117102984834211e0895024a80a5b202d8416c10360432c0194416920b48822422d1210884)) [(0x638ba459529067ab15613408592978490683775a8712321012640, (packedPaletteRows 17 0xda004c8055080e810740249802448161093044a8185409218408c1045105a480d220a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x0968b2476375647158318520954958972a7b3b9120463213740, color 0x36a86293a43561b29521b9498ba4458763b9450010251413620, exclude, exclude, exclude, exclude, color 0x3a6492b8b90589718458a6b68294205769b4a7a113321062380, exclude, color 0x29356476585a7146106a7938973a7a96584a5b8012321012530, color 0x028672547aa93a388940b626b7989380ba56435111234064120, exclude, exclude, exclude, color 0xa66442919b085853b630674b853450469874a9b211352082130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06a4b849213180a9b82367a8957895a576097236b521513063240, (packedPaletteRows 14 0xf020d40849103c42222043048a8121b20298056b0044902244112106902)) [(0x0394ab49854670128737856ab49b18457602765aa312213015240, (packedPaletteRows 19 0x1d200e88074103a015cc02e240f110b88144211a0912c8096104b042d810cc02a580528819220e902)), (0x2784a0b9854397a418363589471764a5760b93589612213015240, (packedPaletteRows 20 0xc8016080b00554207a0104502a240d110684844211a0a17042a8185409218114b00b4905a442d2106890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x639987ba25b065531644053a79ba91468728a764a710315412630, (packedPaletteRows 16 0x2c4015200e811140279803c4222204909096401300896010a20b4905a44092048884)) [(0x59384a93b7a0577215620749683481658936a8544810217613520, (packedPaletteRows 23 0x5e202e90134402a084d02268055300a8a054480a2215108b8485c210d9004c20b6081b00a56008a2024905a4425204c884)), (0x314ba2078960567621898a1b7457942785067954ab13236043210, (packedPaletteRows 14 0xf1003480b9805c880a205305098184c05218214b00a5102a40951212884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x67ab7255898a33740186a95b292ab76339b8190150621312750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48956027356b1518a46a24b923b849a46b8614987b03231013620, (packedPaletteRows 17 0x1148059105c502a221509098424c112e084303056403b081d810ec027580428809240a884)) [(0x241560478a9b859864375641a738663795815a973b02321012940, (packedPaletteRows 20 0x2c404e080b01094407a082502264417140a88434212a091704418213c0c25900ec0885102242252054884)), (0x1348775a435b9629ab4ab975926370862736a7b55601125023140, (packedPaletteRows 14 0x704038022a101d00a2601122048485c122e089501426044a882d2050884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x26887a6963473539a83a78171258a9716545605100524142630, exclude, exclude, color 0x9256b495898652477b849a387b07b2863176446103124023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2349b8744508a1a397b102967859723b945758a46a10238135420, (packedPaletteRows 17 0x5820a9102c422e0883030a8125c0519880cc206604330099600ca2064a0324819210a902)) [(0x27439105460b8a5a369a39854b86149b380985b6651221a031240, (packedPaletteRows 20 0x7e0016080b004f4807a203d081e820f4087a015424160496c4046103ac01d440e94074903a4419210e902)), (0x4293795b160a82ab5267340569b1a498b3a68ba55621416031240, (packedPaletteRows 21 0x18404c103d040a8053300a9103c4426204f090782804111e0611024780a1b0425804ab0075100244152110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x043aba88a395b894546078ab28649a3b2675165112635032140, color 0x31756a7a35972846906578349517865a2843a64012213091270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1b5640765254939241035789783a8240a9b49a17316321026450, (packedPaletteRows 17 0x15c00ad0046011644171028842141222089704238125b102d840ec0885804a88212810902)) [(0x3a2578467620151594395086b839409562b6b817461732102b730, (packedPaletteRows 20 0xae0055202a8815420aa0855022a805130088905c42260a0504826045b00a9600ea20a4a05248292108902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2875647341059a31429a7952834a87967861469013231058420, exclude, color 0x3145657762997a4bab97528746b054264956b6a013321021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x98376386a410255ba920496873286a9b52861456a210324194530, (packedPaletteRows 15 0x3e802700914208a013cc0164407108b8420c122e089701476403b080d8116a20)) [(0x3749bba87a1027a29860a849536539828b9714565610324124730, (packedPaletteRows 12 0x9d0035021e8057140b8905c442e2103048a8122320258416a20)), (0x3a869847a21047547a9076a853b23682549814569610327152430, (packedPaletteRows 13 0x17808aa2055022a805130059105c42060916c80b6205b082d8216a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x230539845b6249a685067834ba89596ab4a8568110321421530, exclude, exclude, color 0x320a47458b686ab221895076b783b7645373aa0150261531420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025ab4714669483874697b085278282b096b39575613315021340, (packedPaletteRows 17 0x15a001a401500aa601522048885c40a6120308468243410959014c4056105304298050a20)) [(0x0278a4614a9580384b772b854a65ba98260b36575613317021340, (packedPaletteRows 18 0x2f00434809a2015080a810540249804c502e204f09018424c141a091504498213b202d8216a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x826b0775a345697803956b4587472938613489b120126432150, exclude, exclude, exclude, exclude, exclude, color 0x0a9874841257b37ba920798a5419b025b395a56413317021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2358ab641604a9782451973663ba59756aba971b5604251031420, (packedPaletteRows 14 0xb01074201a081d00a2600f22078904c21020893024164043082d8116a20)) [(0xba79a144166359294377154a349a70578638235a5602261031240, (packedPaletteRows 19 0x5f002f4017880bc205e082f01178048c01552022804d14018813412020890c80861043021d8050a20))] [exclude, exclude, exclude, exclude, color 0x27b1654ba08879a43517656b741496589a615a5302243031270, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a67a48b253590875538697a29ba61768309837b6412124032150, (packedPaletteRows 12 0xbc4055202a881540248a02444122057090b8421c122d810cc02)) [(0x0357869b49a9408a54a68259278b393786012756561213a032140, (packedPaletteRows 18 0x2f10174803a100d009a600f220a8a024441a2117090b842541092060ac80b6205b04158116c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x37892565204b849ba0697588b372b9539b57656114126032410, color 0x3287246b80a4847a8073ba9b76704b8a943b756116123032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x329564714a786a7420b4685391ba6b2748a873baa801213031760 (packedPaletteRows 20 0x5d0035080a82054082a012cc016440910848815c21260917044b812040515900ac2096082b02158054a20) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x168a0b98772935278a49ba4b9859b7803ba8265431512021340, color 0x23a1484b4987b1390b51a7b8a905674857b988a102243935210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a452366a81750425089754a3b79a803b9272b89b5112340431a0, (packedPaletteRows 13 0xd8806a401d020a210d0906842441106085102466203304198108c02)) [(0x237a05b4ab9846897795460bb4891608731136855612325012340, (packedPaletteRows 13 0x58802c040d00aa600f090b8244c1126085103068123b201d810ec02)), (0x9435326b721850a750a875962569770ab836498a8611324042150, (packedPaletteRows 14 0x271013804ba40251012840941038901c420e2057090182153040d8106c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03417956685ab32644978105a7b638ab27621a575621435031240, (packedPaletteRows 12 0xbc100601269017220b89044211a085703088124310258208c08)) [(0x2177b65440b839ab5a150b748397a0813799a8655642235031240, (packedPaletteRows 18 0xb04058026a401d08068103402a8885c4226204d0906842241226085501476405b100d810ec02))] [exclude, exclude, exclude, color 0x468ab3270953769b5378427b911684525984308120613412670, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x279041860a7394a28ab568a263a364807561856145231031420, exclude, color 0x015a45240b2369986ba343692a6782101a48629835124065130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09b51367b6a2b46a397367910424a8959472a4568710321421530, (packedPaletteRows 10 0x340134802a045cc02e441514058422c112a084b024)) [(0x7b9012383539a46487908674535a387257819456ab10126462130, (packedPaletteRows 8 0x6c105d202e8817420ba085d020a1081050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56872ab96210747b8530295864465345817b3579a810312412360, (packedPaletteRows 7 0x4e201a841740289801440a61097042)) [(0x8a04623b5413847a3585b27a06456376918267a59010712612340, (packedPaletteRows 8 0x8d004620230057480aa202d040e108b014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x073a27641564ba836499075aa5819186053b9a575624217031420 (packedPaletteRows 12 0xbc013d0822440512028845c40a6120d05068243410a20613014) [exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x3655078a98a7264109b68a6b899b605a19a6bb4213132023580, color 0x0b67a94ab904387281579283b637685091b8469124231031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8269123539708437506a72b4a568947a569b47969a10152462130 (packedPaletteRows 12 0x8d0046202302118048c012d200a8055108188124211e0907030) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, color 0x75b8a91294737595a08142954b407863b8719a6012a214b2750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x148290aa7202739483a74956b45696987502567356b1613031240 (packedPaletteRows 10 0x2340038801c0425200e821330079105c42262055084) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x02a6654438a774b32128950693785576b838b916ba10271531420 (packedPaletteRows 11 0x6802701074402a0454c02a440d10848424c120e084b024) [reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x95093467a847282674158a7903a36918249a14566010325125430,
    color 0x8256237786345017a466549a83a97464a97413879a01123052160,
    color 0x680a293a7570384695a942785145653918a327198510462162340,
    color 0x524a267146a795934683a582718933870a689a466501215031420,
    color 0x379082448a59815737596304a62972374616a4730410625152890,
    color 0x438492a1a72479a5637685a4a1578589720269536501613031240,
    color 0x8698625430575327a07395a8459182a6914a47817910263136250,
    color 0x35567a39198a82145746953a6841541607827a349a02213046250,
    color 0x85a181747390327a690145a86a394086593296585642271031240,
    color 0x48a2924890a8839670526a743a746679318796155615132032140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_1284 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 1284] treecertify704_1284 (by decide +kernel)

private def treecertify704_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x124930a442a795865a3657a4879b4a72539b83765601126032140, (packedPaletteRows 15 0xe008a8117402998004502e0847030b6405b10218046a2094a05242292052842)) [(0x1238504a69b78594a7382a499b476a96803b27835671162032140, (packedPaletteRows 14 0x320038022a405501124401110b88154112e0846c0845802a882d2110848)), (0x135970984367b8464b246b988a2b5ab3829b8a565601136023140, (packedPaletteRows 19 0xe009e880740808a054412a108f05078243c111e0845030a8122b2009810eb0025104a42252054848))] [exclude, reject 23, exclude, reject 23, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21605537879a05b463b08645b98417b0489643a79812213413250, (packedPaletteRows 20 0xac201600aa880f404588434408e1215050a82454111a084f0147640331029820cc08948452409d1212848)) [(0x129549073650a4b46a37498587b52b8a7506ba377521123023140, (packedPaletteRows 24 0x8c040e008e900d40299804c50222113104688154242e108d042a8185c05199012c4036084b02258050b0084813224210a14848)), (0x653391ba87aa0b94604869759a17627058372934b812214043260, (packedPaletteRows 19 0x2f001b100b4405a042d00862815050a82254108d9008c1036042ac015281691054842a4095090a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2355794a891047464b3857b18a8ab659b37a99a012213053240, exclude, color 0x19560a48422387a03896567a39469a07b876579321125054130, exclude, exclude, exclude, exclude, color 0x2870135a56574a46b91856938139b80a84a7996012234143250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x238a394b6577204a9074a39589b351095a82bb575611427023140, (packedPaletteRows 13 0x58086a401d010e805110898813424061090c8086085b022d6008908)) [(0x69340356a968a02470829765b78a55108476a1477a21132523190, (packedPaletteRows 18 0x1b01134409a0424c00e210710458425c120d9016c1036041b012d6016a20b4885a41211216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x2a4157a66737849a80b4925385b638517ab6356011472023140, exclude, color 0x153a5304b64752498275b79ba407693b8489b4a921132023150, exclude, exclude, exclude, exclude, exclude, color 0x8961537a94058ba90387562a545420b6893894b2112630631a0, color 0x482375a63b9a9620a48679836a1a67985375b56011592023140, color 0x0369a5b249b40713786955b892921457b045678812326016430, exclude, exclude, exclude, exclude, color 0xa5403956835472477498613a699678a05189a71021132623540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3281a64879396b4270549b76b79a2ab71538b7315601426023140, (packedPaletteRows 16 0x1d001e020a808111068815421220855024a80a4320158210c08a5102a4411210a890)) [(0x197a804345b685b247346895293b48273ab3a5975601125023140, (packedPaletteRows 21 0x178201c014d201a8813404a9805c88022211104784814121a084f03088123b201d8114c02858042882d2114902)), (0x024133768579ba4276b34a05b9a87a80367786955611425023140, (packedPaletteRows 13 0x54402a0415010e2107102684834142a048ac80460452882d2214890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25a1793a47486440356a978645326958938a66501182a023140, exclude, exclude, color 0x089b42513b7303478746295695b857386058ba6211412072340, exclude, exclude, color 0x02897845349852671067817562a697524a73665341153023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x0248bba646397868a738450b57924150b7aa13959521123032140, (packedPaletteRows 12 0x6c1055009e220b108b8813c242a084d030681232c029280e908)) [(0x1948a206465b37b84038456a762a43a807ba75b86521125032140, (packedPaletteRows 20 0x9e000e00a690134409a083d02268093402b9102c502a0847024b6203b00a56012a2094a04a44252112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b7857298a6304362569a4818964389034a6b8921151a042350, color 0x85a6b47469530639365782985b1b98747b98407021123432160, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4238ab2a7196558b724680ab7a8358733689765011456032140, exclude, exclude, exclude, exclude, color 0x4ab7274169069a502793b9375a05874625694ba311512062430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x8509a08b473627a3747956b275649193654806b82b21132435170, (packedPaletteRows 14 0x2380118808c08460207008b40209804c880228170843824240c2a0480c40)) [(0x8469a08a4910857b3310754965347235679a85b3b921261736240, (packedPaletteRows 12 0x8c403e082301154802a0204c002209509018211409199016a20)), (0x8374a087691045b4391a7b3865b47238649a0a585921261036270, (packedPaletteRows 13 0x11880bc1046020e81054043a015c8826220304298181409199016c08))] [exclude, color 0xa16b087983056b49469518a5864a27548084995312231031260, exclude, color 0x3b5708946204589a472a6ab3491a9673407ab62512132037150, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa144b72738056b8a0285a976a773609214974693121380431a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2779089683045145374686594848167290b398a512123037150, color 0x407608981a735917b548ab384929365480a9b8b512231431270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1328a2648bb984a5904972566345776538b975865601132032140, (packedPaletteRows 14 0x2f08038027a025c500a204f08408285c122e085503078125b2009804aa20)) [(0x14279a88750476956b38465a6837a29a8373a6595601125032140, (packedPaletteRows 19 0x5e04070049480ba0825022a600f220b8885c240a108105038214c0c2e0284c80b6201302298056a20))] [exclude, exclude, exclude, color 0xa656277943456154042874378a9a376587219b8103132052640, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, exclude, color 0x560884a2470b33476a7b18597a62408a633a429112625351470, exclude, exclude, exclude, color 0x15782b6a23984602a4b893986b938a76ab98656401132032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x12b8345a759665908a29b3394657a9b6385b239a5601162032140, (packedPaletteRows 14 0x700838022a403d0112600911078823c111e048101476404304118108a20)) [(0x3277b488a314594018379aa8597b2974a8594a586501523023410, (packedPaletteRows 18 0xf00454402a045d011e4415108b8825c21060917044b812040519900cc106604330119804ca20))] [exclude, exclude, exclude, reject 23, reject 23, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x23096bb677a3474187965a7b488b93a2608ab9a102421681340, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x0a7643b85978452b2694a53ab76195a3067918625641132023140, (packedPaletteRows 16 0xc8006042a9007408aa012442221211084b8283c10ae0617014764013042d810ec02)) [(0x904b30965356a241896745a168723759860872a97a21134843210, (packedPaletteRows 13 0x138080a205cc00e210508458242c10959016c40b6085b022d8088c02))] [exclude, exclude, reject 23, reject 23, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x028965789b1475236048b4a7b978106919a3265341672023140, reject 23, reject 23, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x192a07a447b9b5780329a46387528a65037397865641159032140, (packedPaletteRows 16 0xbc100e0107004d408a91044240a109105048241c10a2061702426405b10098104c02)) [(0x172b04a8a85965a279b50339a8b804293ba93b545641185032410, (packedPaletteRows 16 0x1c080e021e900f4403a043d011e804d220a8a014242a084d03068121320098104c02))] [exclude, color 0x12a87894065b53924063a675980759683982b56341152032140, reject 23, reject 23, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x206015398b3a80437b4a91565b4a6a69832508b97912421561340, (packedPaletteRows 9 0x58802c041d102a109705038215c0c2a0497014)) [(0x59062457b56780437b8072a5816a530b8a164a341a21312462350, (packedPaletteRows 10 0x1e90134409a084d020e8097110784234141a0857030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x893a408637a48525707ba59879ab2178063b15975621125023140 (packedPaletteRows 9 0x118088c0135200e6009110488434242a0895042) [reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 24, color 0x198507a4507644263678a867a93865707b492652a1152023410, color 0x72a04635405a8742597869b234b8672019a7256631135023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareSome 0x16a80348a92b429703948ab5a69972a108639b8a5641623023140 (packedPaletteRows 11 0xe802f01038028a403d041a804f11078483c140a090f030) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x08a857943940746937456a65928215867901a365b621123032140 (packedPaletteRows 6 0x22820d4088a012cc01e4413090) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x38a68379a5726065840a9813247a9590428a74650712321914630,
    color 0x2897068426703a59a3495a878a574a25980a37956511123032140,
    reject 23,
    reject 23,
    color 0x384a50973606a769273854294a16714a950a59648412213013620,
    color 0x8567349a967542a739a86528a7991285a701a3685601123023140,
    color 0x628a2675584049330754927398a07396158a58479411264036120,
    color 0xa4538953687342771546082796a368572a9896711a01421025340,
    color 0x29a6737a9058425086312a7385184706a955a3466511492023410,
    color 0x89306a3965a8274013a8761a792728460a9986745641123023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_1312 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 1312] treecertify704_1312 (by decide +kernel)

private def treecertify704_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8355603729b14719459647586a187a86493b27984702312016350, (packedPaletteRows 21 0x11a008c405e00aa8087402a8825c408a121508418225c109e048ac8056045ac02d4416920a4841a40910908842)) [(0x924560374b985a1b45358a961864ab82169623947a01213063250, (packedPaletteRows 18 0x2740138082a1054882a2417104384824212e0891042a8123b201d840ec0876013ac015090e842))] [exclude, reject 23, exclude, reject 23, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, color 0x257811460a36429735298a91878967459387665402513031420, exclude, exclude, reject 23, reject 23, exclude, color 0xa8b63794217b384476581629a792864a83a1909100321426370, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x319a54878276058932430596b76910564879a4577b12312014830, (packedPaletteRows 15 0x36100f0117408498054881221170486821140c25900cc08a60142c0212054842)) [(0x9a0845a02361778a96294a0336174056487b54264813512712530, (packedPaletteRows 25 0x13a009c404e102701138022a4055022a809540289802c482e205704268185b20098216c08b5805a44292114902b4485a142d090e842)), (0x2b389943a867038455640239159a40564876a78b4b12512016830, (packedPaletteRows 19 0x3e100b0055480ba105d0406811740498824c40aa121508418241b200d810ec0275803a42112054842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x276a5836b7344b3a30495285a8465746682571b011812025730, exclude, color 0x613459ba827ab294048535893b065487a452979210312815630, exclude, exclude, exclude, exclude, exclude, color 0x586bab9682173a78031959375605648772915a9210362172830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x093492a85828741a616847a9a249637a56980b536517321012340, (packedPaletteRows 22 0x320134809a013c880a2097102584844120e0496c80361033042d8116c04b5805a882d2416910b4845a412d1216884)) [(0x9236b8433a87587a9a04179312973075a9218465b610524124530, (packedPaletteRows 13 0x13a005c1015082a820d30069104442222055050a6402b012d6010a20)), (0x4135605798a72b8468a934013258460b42875a49b912321015630, (packedPaletteRows 15 0x35012a204d08478283c121a088ec8036103b041d810eb00b5105a4829220e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a55697ba761724621598289b790856a377b88b013231015620, color 0x9365179ab525a7ba937544825b0274189671b60140623423150, exclude, exclude, exclude, exclude, color 0x57066293a247153820a4b76456ab8371498b7b8130512412360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x071259a6836154a724798a536854aa8791036259b923413018240, (packedPaletteRows 22 0x3200f4804a083d021e805330098904c4206090b024b64023082d8202c08b60152c02d4416920b4885a4229204e890)) [(0x051251a678b684372b38497a496ba978ab03625ba729413031240, (packedPaletteRows 20 0xc805e0416900b4205a08250216809122018840c411a0a0704298120b20118402c08a5802a882d2114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, color 0x2435a086657396baa479b3597a3225768197565101924024130, color 0x531a36a745b2b75306584782b50843674791386120621421350, color 0x5697638ba1a283b631a07b4924734b52a645687102521041530, exclude, exclude, color 0x03285874971b74a338b79a16b99b58107a94b5624a312012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x02a5698746741784539547b2a546969b830827a5b311312026840, (packedPaletteRows 16 0xc8006100e821330098901c4426204f04878223405298414c10b6045b00a16016a20)) [(0x4988aa59b6301327827304955643705784669a427b11512026830, (packedPaletteRows 19 0x26801308058109a404d08268113404a89054442a211510468815c2409840ec1086011a8819210a902))] [exclude, exclude, color 0xa9038207857153676290846ba3058647b276a8b311b52a52130, color 0x098ab25753583643168791428667495059b74b6120123432510, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x294905b457ab87832460aa86233a856b673ab56111254034120, exclude, color 0x035715646b462a438640529785a638405aa85a9217312028360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x6238b5414879b8793906b7153297807492518456a510326162430, (packedPaletteRows 13 0xd820ba102cc016211309048215c09299014c2036085302298094a20)) [(0x3649aa58791225863703915ab9728062759184565810324147630, (packedPaletteRows 13 0x78086a405d02264415108a8820c12120856c80461023042d8096a20)), (0x68203571b9987a39439a8576a572327498510456b010426162430, (packedPaletteRows 15 0x37002284114088a012cc0162407110a8840c240a109304898211320118094a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35569aa8760743b517b048a298b7a7548646582012321461530, exclude, color 0x0b7268279a8832959052795823347980b646556114631031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65a790aa51b0324692476b954791a1685708b3579832312071340, (packedPaletteRows 17 0xd8806c2036021b004b4088a012442222045090a84224122e089104216405308298214c02)) [(0x594a80737140ba26463a54797b61a158670267958923213061240, (packedPaletteRows 17 0xba005c402e08170113480ba104d02268095300b9105c48120917030b8120b20118110a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, color 0x24a657a6504316453975a5719272469b9b74a89103123027410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareSome 0x4b75a3ba952892610a56976537b834916ab729610610432123450 (packedPaletteRows 16 0xbe002600ae90174206a0445012e804b220888244210a0a0f042881244051d900ec04) [color 0x096889a3157b5446a0b1874b6a258b60a33ab19214251056240, exclude, reject 23, reject 23, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, color 0x8b401a73b9a70925816731696284973a46978a7210435632410, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3895426a729026908a792b6b4531a308b74b47867611432038190 (packedPaletteRows 11 0x45022e8049120b8810c2126090ac8056084b0215808ac02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0xa673465957890425913381a41097264852a4789210365412730, exclude, color 0x035746ab6473488ab34056285b8015a616a9895211324026130, exclude, reject 23, color 0x65a381413245802657479a26038a71699a47557120835693120, color 0x890635492ab441375893a78427a965807581b5b160321421630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x149b7a763092876051a973643588a79245628a165632541041230 (packedPaletteRows 15 0xe2012841322008883c4222208f102884204052d9016c2056084b022d8092c02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x95b838403273815284a797ba95a1b798504566a1021349b4120, color 0x695073280485a13468579a582925867091a65ba173124042130, reject 23, reject 23, exclude, color 0x8394475698a22197583327baba48635057a1b06106261531420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0897198a47327563ab3a7148269485a2687904566810521421530 (packedPaletteRows 10 0x34017810ba082d012e2217090b8281c122e0617014) [exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x0984176342b56a4374368a2ab485ba1370356a7120512621540, exclude, color 0x648209ba704374a74829679a61316798509a78b123612012340, color 0x093476a186947374583915279386329750356a5210521812640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7ab8016547306a8424b67a83861971586702358a9524213031240, (packedPaletteRows 7 0x3e801f0055408b9805c88161203084)) [(0x3b564a7678051274520439787468b8b5a36a85649b12312016570, (packedPaletteRows 9 0x78083c015d202e8417410aa0124410a1201044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareSome 0x9804123a62b837527368947b4915078146a65a474a10512672530 (packedPaletteRows 10 0x2740138809c024e00a2810b4048a015c142e088d042) [reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, color 0xb4880aa05376137498557b2a62a95740a657174213621012630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9a1734842a627a9084756373b68802167b9b68a15b10324624130 (packedPaletteRows 13 0x13a009c204e02270055410aa045501064417102884214122e0851024) [reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x435b287b49793684a0a635b9927b5a02974b85468710a26162430 (packedPaletteRows 0 0x0),
    color 0x7156257638183a94692a074849287649a7584596a703213015620,
    reject 23,
    reject 23,
    color 0x988035442a67576294a8137369a56719840a42890a10562172530,
    color 0x7198a471a825936694157a475823265987083a955603621021340,
    color 0xa38547a6522697509584133a89760215987947687810324124630,
    color 0x29837a6371981633a728955786314589670426586504512012430,
    color 0x826052577994a170192386a81961754608a4a6815633472012430,
    color 0x98304a74014916a74a29688a764136589706537a5628312012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_1344 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 1344] treecertify704_1344 (by decide +kernel)

private def treecertify704_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x91bb32a37789046a275b58437187a9532548645865102a1013270, (packedPaletteRows 9 0x13a009c1004500a204b090a8123320198108a20)) [(0x79385240aa860561a267b15784568343a847b4796b10231413250, (packedPaletteRows 20 0x9e003e800b200f8089a404d102684134109a044d0122441711028821440aa1207084b8281b2009840aa20)), (0x68349a42598a046251a7150476ba73536958479b57122310138a0, (packedPaletteRows 17 0xda006c40360222a011420ba044500aa281511098481c212e090104436405b08254408908))] [exclude, color 0x31528039579b848b772869596a75a6b872476641201b3023150, exclude, color 0x32b54614704bb8a63a87b528a15673a684658961203420213b0, exclude, exclude, exclude, color 0x71a86584204895867b52761427952a457336a56310341012380, exclude, color 0x348670b2a84ba94a35668279257627368b7a5561103b1012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x21578b49936042739a68683195a73658954624785610a21021430, (packedPaletteRows 15 0x16022ea017300391004502e2417110a8845c4122108ac80b62053082d8116a20)) [(0x4388bba49ab0267634a87931a2a716917945b2545610362021430, (packedPaletteRows 13 0x138803a041500822817110b8843c241e060d0248640131021810aa20)), (0x23a87b4aa5703686b237753b2a9816b1b56a44855610462021430, (packedPaletteRows 15 0x4e020e9007408b980448802281310818423c14260912c8096204b08298112a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8265a671b19530398644a92717b4a6915a8b5a3120432082540, color 0x41a870b5a853743b2a873a1869283a67b464b56210621021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25a70467a868ba3b24893517683672b64a4a556110325021430, exclude, color 0x4897a43796023535a6763798359667859429a56110451021430, color 0x82a609827b754637443b8a56b73838249656b94110125052170, color 0x24950b7a397a6b7347651ba891321a975245956310426021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x21b9847b562058a394a384b6b742676584b895636410123032510, (packedPaletteRows 13 0x34101a044cc0022809102a8483c211e089503078125320298114c02)) [(0x016957485a2483539b2ab9058b59aab0498b98266413142032150, (packedPaletteRows 17 0xf5001a020d009e600722078a03c441e210f104788124122e085502426403b1019810ec02))] [exclude, reject 23, exclude, exclude, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, color 0x36740358a9254765a1684615894793659786aa9120132043710, color 0x02487369a86029b1ab428a319b3ba5868b45a64519132023510, color 0x734987a650463951805346a1280654a7a854794212163032710, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0xa194838a2466493ab70b47a88b26773b586b17295602361012340, (packedPaletteRows 17 0x15880ac0456008688034201a082488262407102b8214c0c260492c8056102b0215804aa20)) [(0x164562979824a3254808a71679368b74a29a71398a03321017460, (packedPaletteRows 18 0x1740038206a4035102e808b30028845c41261217084b8222410ae0488c8056105b02118056a20))] [exclude, exclude, reject 23, exclude, exclude, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x3289074a62785194561a3568a9327768b4ab495a5610325012430, (packedPaletteRows 14 0x2b01178022a025d00822817102882444109e0496d0086405b10218110c02)) [(0x2453732ba97041a8699a687468b45b35682179865610259013240, (packedPaletteRows 15 0x56200b00494808a103cc002280f12078843c412a1093050b8225c09159010c08))] [exclude, reject 23, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, color 0x37b04a848b576298457ba79834236a98a25b856110235013240, exclude, color 0x2498445713858376a2074a763475a8265016a360a1680210542, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x8625a71450639734982a47864b1573926459586aba10238031970, (packedPaletteRows 15 0x46201f04138026a043c88022815120a884544106120308428181308098104c02)) [(0x376b0a14545292785693b67aa29785b87a9891566810326021530, (packedPaletteRows 14 0xf04078084a203d00ae440114018480c21120a09048482224108a0488c80)), (0x289a07145b5365ab783a2689472b99657436319778102b8031520, (packedPaletteRows 14 0x2f08058206c0145201281114025910045012210309018425c11119016c20))] [exclude, reject 23, exclude, color 0x3a70b6518547283238a96b89a61864a59264b56410352021430, exclude, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, color 0x093b7496564027b9332b58678192a587b42a965141376021430, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x80a57b246781450b6a83378491234a85b6a744569a10321612530, (packedPaletteRows 11 0x16020e820f300b9103c481e210f10268482c212e060b024)) [(0x7098138a659245082359b4718a3a2475b6497456a910321721530, (packedPaletteRows 8 0x6c4035202e220d090b82814112e0611024)), (0x30b78b2476a154064387573891a2b6726ab854569810321512430, (packedPaletteRows 9 0x78088a803488222111102584814212a090d030))] [exclude, exclude, color 0x8561468a9519a074391247856ab693392a655ba120438032140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76a08b724359a21a7b3304785958ab2b7845682016124564130, exclude, exclude, exclude, color 0x32767649459b18392873a165a9826a9254456a2010321017430, exclude, exclude, color 0x278134a41604b86974598657b879b597a8a7956350316021340, color 0x486098b61428b753674976842b39751b38356a7120512021540, exclude, color 0x75864029a8059137847923a864a7257186356a1120413632540, color 0x2768390b76579b3463a1945547a96425b745618010321542630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x295408266a51645374ba39758579a43a796a36787910312012450, (packedPaletteRows 13 0x58802c015d0422811340208a05c441a1209084b8280c12060897030)) [(0x7b85290a4a7038537412697598576531846a64896410132932a70, (packedPaletteRows 13 0x5900ba805d202e8817410ba045d012a805122028812424161095042)), (0x80a697ab72b13803744729a5ba987523846243596910581412370, (packedPaletteRows 10 0x2f010b40499801c8826241310448480c142e0903042))] [color 0x36891635487a2b0649a7385ba2855a645b49674210123023180, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x6427847b958061368975248bb82a5ab367532a545b10361012380, (packedPaletteRows 14 0x27100d8089a4025081281094043a0104501e1213084b8245411060615024)) [(0x9ab540285b8068ab75379a817893425a973134756714321012580, (packedPaletteRows 11 0x4e802704138023a0855022a804930048901421020a01044)), (0xab25729b876064ba75154273397a4543b89932856410361012870, (packedPaletteRows 12 0xad0046202b0051480ba081d022e804922008a02c21260843030))] [exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x29580a56474b9a5394148657b927a67352836a188b10321021340, (packedPaletteRows 13 0xf8402c101e00a6820d4049a01548802281710868223c10aa060d024)) [(0xab79530b405483624916457824a6998a6258b3166810321521340, (packedPaletteRows 16 0x7d0056102b0405808ac015d102e8417410ba044d011e600f22058842c40a61087024))] [exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x28ab074167a3963b42b76548981ab128769379b85640213031240, (packedPaletteRows 8 0x9c041600a2900d22008a00c412e120f048)) [(0x762807425b4381394592475689467372698a58965610135032140, (packedPaletteRows 13 0x178407c103e00ae881540208a05440a61217050b8245c112a0843024)), (0x1279b842607a56a749917583a38163567488b9235640162032410, (packedPaletteRows 12 0x1c1046008a8207404b98004502e2417110a8845c41261213050))] [exclude, reject 23, exclude, exclude, reject 23, reject 23, color 0x825ba954348096b4543765873946629362587b9110218031240, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, color 0x50892a787146374437695692538739062698b34102514612850, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    color 0x24876045883aa9137396392785517966a579a2756510412012430,
    reject 23,
    color 0x207a681346a45604827991a8767356439258a9a55410231873260,
    color 0x3429720345a745986a17a964857918a8a23186576501326012340,
    reject 23,
    reject 23,
    shareMany (0x2a379814645056a479b29756483819b879a6a2b85610215031240, (packedPaletteRows 7 0x5f002a821540889802488022817102)) [(0x291b4062754836b7853443867939b547952678195a10258031240, (packedPaletteRows 15 0x5e800b0055500aa2055082a8215408aa0154c02a4401140a89054442a2115102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    color 0x25183845a690a733986773916a97a6242a8954656510421021430,
    color 0x31874578416074a62a348395679a5139758a92685620216031240,
    reject 23,
    reject 23,
    color 0x02159736958a4582a8864709687a9790a263a4974613124023150,
    color 0x3a9651671a482263457536485718a4895679274584003120219a0,
    shareMany (0x372a4967ab4041885b8957649782b23089756b376511325012340, (packedPaletteRows 4 0xbc4006102a9017402)) [(0x87344a8ba240b6569791278451b643598ab27a316510352012340, (packedPaletteRows 7 0x5e102301118027a203d021e8085402))] [exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    color 0xa7645341507289246738679a23a968146a5689a45910327021430,
    color 0x399701384a7a4252865765a19382a977465895465610321021430,
    color 0x18470349345a697827569a564179185a7195a6286520236013240,
    reject 23,
    reject 23,
    color 0x2338012596a475a473a46785859765892366a7897910124042310,
    color 0x3a764278853065461904568767835290a78982a4a911234013260,
    color 0x287601654a5493978a8a4576439769286356a5285710231031240,
    color 0x784917145064a827565187393a695935684a39476520261031420,
    color 0x28970236746497a859a7614a5336a98a582164565a10324012730,
    reject 23,
    color 0x98a40265532795a3744a39866a184847a15257933710613012560,
    color 0x63a4298535a1417496720658827a949378a9857a5601236013420,
    color 0x388902144975aa47564a7569659847256382a6985610231031240,
    color 0x21847642a39451783975a9869a3166927a4a56475603125032410,
    color 0x380397154a2547928691a67387a56261784617895640329021430,
    share 0x9b286542b01a71a96b619783a9236784ab5875a95630321012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2068 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2068] treecertify704_2068 (by decide +kernel)

private def treecertify704_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x305b497807b94165674a83247b164b82758068b36021513213540, (packedPaletteRows 21 0x139003c40560402821330098a04c4826221310898824c40aa1205084a828540c2a0294d009640530229600e908)) [(0xa5803450784b1967642364a9b82b134938a02ba96021516213540, (packedPaletteRows 14 0x2b40158085a102d0116805710238483c0c1d900ec1076043ac02d210c890)), (0x91346540937689aa7860843279ba8262578067ab6021513213540, (packedPaletteRows 16 0x5c804e202701034401a04248822280b12058815c122a0616c80b6084244112116890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x376a75a384b8418a4b2490167b8247b73815660021536123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01546a47563934b82737830a695b6269705b9a179721123025140, (packedPaletteRows 15 0x56402f0051420a98024882a2811120a88454410e084ac8086082b00912210890)) [(0x87369251a37905694575420a76b684a36891a894a621137043120, (packedPaletteRows 19 0x4680231011810ba043d008a6005120b8842c2402088b014b6805b202d8216c02b5800244152056890)), (0x037468415a9476b2873685a304ba6520ba915b739321123025140, (packedPaletteRows 17 0x15880898044502221111048881342416108f0507822340c1a028ec8076085b00a92210890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7203ab478396781b6a437589a6a13b06b862446012214813270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8764a34a8592915695b239671347b056478a5826b201312014530, (packedPaletteRows 17 0xfc008c4046021e900f40269101c4802209304898224c108a0616c8066045b009d2108902)) [(0x9b334167868a80342a954073a78b50654782b1a97a21162926130, (packedPaletteRows 17 0x138809c045d202e88174205a085d0112240b090a8244410960606c8036042b0091600c908)), (0x274a817a963b935b6588235a3984a0564875a9b24601162027130, (packedPaletteRows 16 0x5c010d401e900f4087a015c8802208310288484c112e0616c8046013ac01d210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x891670695246a3b4413273ba9806547854781b5201392819630, reject 0, exclude, exclude, exclude, exclude, color 0xb378041966b02856976405b941a50567a582778132413531240, exclude, exclude, exclude, color 0x34794857516786a984829456b2013897293b565102315021340, color 0x2168349b67843a9273b543548b056478a87125b701162026130, exclude, color 0xb236457a36844a83a9812591b30564877864287101752025630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x035982674491780b4a3a18698365a6a9340542a97921532012480, (packedPaletteRows 16 0x3a205d082e441712068420c12060857030b6805b102d8116c0265805a502d210c902)) [(0x0265885469537b0674341b95b4815739460a39241921172072650, (packedPaletteRows 18 0x2f0115802aa014450222411110888244408e0a07048a8215340298814c08660152c0292814908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x0b66835a27371098b449b6a1426a79a083479a92214130137b0, exclude, exclude, exclude, exclude, exclude, color 0x43805907642015821a974852b77985b0a75395b113324624310, exclude, exclude, exclude, exclude, color 0x520965b397a467a9a610883ba1748ab9148b538021672172560, exclude, color 0x07781529283640956b5369843982738084137a9612521041750, color 0x73a09a2749547035988059a546043a8728ab1b9121342812350, color 0x04a7482b671950ba837a573168865a70258a456321312012430, exclude, exclude, color 0x468938525071a45993048238a602758a7596a67121314042530, color 0x1b5673972841a874798a5ba267869a5160a5949042024126071, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x329ab8797580715ba5490b3247143a8540a984566a21312012530, (packedPaletteRows 8 0x8980444826120f0849818332019820cc08)) [(0xa835bba915660259167389071a27b3a05847647b7912321028530, (packedPaletteRows 18 0x2b40158806c204520228109402591034502e2417110b882341212084703066402310118208c08)), (0x3298a1747580715a45390ab248b43a85b0a974566821312092530, (packedPaletteRows 9 0x7810bc0444c00621170489818332019820cc08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x4256a938189372a845b610a4339a486a495468b012521061530, exclude, color 0x8230b70a6519a53859a9376a7b8257648095bb0112321627530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6237b06ab9810485a17a8137b445687b6a0349279712263043210, (packedPaletteRows 7 0x56042e900b22058905424160606c80)) [(0xb184a73b57b93a5268a3429805691058476a574b8921213014720, (packedPaletteRows 12 0xbc083cc01e24011043848341226089304238184310118210c02)), (0x32085a909b35874b1a714638096a2058467478ba7a12123423510, (packedPaletteRows 12 0x9c401e00ae841122058a054442a209308458215c0c2d900cc10))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x986685477517012346420891a4058467b379540321213938520, exclude, exclude, color 0x936855a68aab182876032795a546b795087937a121263039120, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34a90945a26057865a96a341773927598056447121326012530, color 0x6aab9b729315207654304a589456587153729b7012463163240, color 0x53ba6a59740873a9742059a4b57203963467a46121614012350, color 0x8236695ab8b1a34572916482b916892a943a85a003024146301, exclude, color 0x544a30569161a2862374809b590684757839b10821213973620, exclude, color 0xba506345256419476913b7a42a745680a738996012123723510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2348a92ba6915845b4ab65097b15905647849a866831312012430, (packedPaletteRows 15 0x16201f01058023a101d0226600b220788404412a1215084b8285c051d900ec02)) [(0x2134969a5769825ab5837219768ba05746885a2bba01362017530, (packedPaletteRows 13 0x9a001a040d0092600922068904c12020893042381823100d8108c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x942b4676ab56143765a920b153980584767a978231352012430, exclude, exclude, exclude, color 0x312a743798505a4969a32863790564874a71694201152657130, exclude, exclude, exclude, color 0x3a5723689b04296741493b59b4a64576716baa6102123073190, exclude, color 0xa04b1b07893285b35850665794057468861a954231172627130, exclude, exclude, color 0x268548747391974234568692540596875836aa7101293035120, color 0x8294a57846a773b92560435b49068457ba751ab131382028130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x61a8932a5277b935b238960aa8971056487b768a4b51312016530, (packedPaletteRows 11 0x36801b0111220388404410a0a05030a6402304118108c02)) [(0x412b030796a67a654294850378394056487578298b51312912630, (packedPaletteRows 13 0x9a004c010d10068117300a91054480a12130846821540c099006c08)), (0xb294583b9a851ab853074592134a705748678a9b6721312014830, (packedPaletteRows 16 0x4d005e202f02178082a401500aa440110498422c1202088b0423818332011810cc02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x637ab67782918a6b02895a3139ab5084765b8ba201312512730, exclude, exclude, color 0x483156476129649a2095798a56058476a729159301382728130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0137b585a689a4789392064a278359b6208a46815621354042130, (packedPaletteRows 14 0x2b00435001a4025082e2817120b8885c422e205308468241c0c299008c02)) [(0x482a25b8797606359309821b7516b0b4985194a55631462012430, (packedPaletteRows 15 0x5e202284114088a0154881e210510238481c14260914c80a6205304298104c02)), (0x0a4b1893b3956798b283970687254470285651a75621149042130, (packedPaletteRows 13 0x15c00aa4055102a8415410aa0455011a804f22038a03c480e0916c80))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x20a63876486a514781795b647b2592580a536a4103321512370, color 0x472891b9a7b536a8a032769284b39a241587a560311b6042130, exclude, exclude, exclude, exclude, exclude, color 0x314ba75990b18395295738b472838b4aa87b556021a45042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8247b6a33561408a3b95940ba163b490854769257012281516230, (packedPaletteRows 9 0x179008c404602124417140b8825c408e120b030)) [(0x0a8914739732b406845386917ab52a97964804855612621021430, (packedPaletteRows 8 0x3c0855202a8817408aa025c420e0a07030)), (0x564a7832275902a1b7939a0816a39680854678b4b412351015230, (packedPaletteRows 11 0x2e021ea00d480498024881e280f10878814c11260847030))] [reject 0, exclude, exclude, exclude, color 0x56287439a68740954a390825739607298a45680121315a12430, exclude, color 0x938a4b904b20815a13034a569a52890578b7578112324524130, exclude, exclude, exclude, exclude, color 0x3647495b52108284678764979b369368752a556012931013240, color 0x659406b489051746a7243853182487319b79b29132215053640, exclude, exclude, exclude, exclude, exclude, color 0x4873619986203767a5945a8a59845804671a57a021162529130, color 0x6b827903a605a6647083b95a1b5850891a9ab8b132213513260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x857039046b39417ab52234680918a085467456a8b721213913520, (packedPaletteRows 11 0x46801b100b4805a2055081e440710298244c11260855030)) [(0x56a998b117973502a5640325a9879085467367abba21283038620, (packedPaletteRows 10 0x13020b8021a40250412221310498810c24120a09030)), (0x8357497a76b20a3a6911340895986085476ba9646412123028710, (packedPaletteRows 13 0xba008c011d200a88074203a0124c0122409108b88114122e0855030))] [reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3946542a587048a78908364956b550672a67387112213031240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x798648969502564a1530749276075486a846543312123027810, exclude, exclude, exclude, color 0x37120399a6089468ba49a68178b773a0a728656142236013240, exclude, exclude, exclude, exclude, color 0x46a7bab71950569220193ba9a60854767396ab5321253013720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45938614ab3208374b930795697a506547815974b721162026130, (packedPaletteRows 13 0x11900ac40260216901130079104448222111102a84854210a0847030)) [(0x28b40725487a059368a982156513779458a19a645631372012430, (packedPaletteRows 13 0x17a00ac2016009290114088a015cc02e440111008824c241a0913030)), (0x2b96479aa9610523a46507427b13a075468642b98a31312017630, (packedPaletteRows 11 0x162012a017480ba205d082e809322048842c242a108b030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2394609ab7a174b738a42509531460754867b284a851312012730, (packedPaletteRows 11 0x4e801b20058806a801d041a600d120688144242e1091030)) [(0x5b7aa386681179a4b2430597395160754868769b4621312025830, (packedPaletteRows 15 0x2e801700574809a105d042e8117404991054502a2215108a8825440820885030)), (0x8637139aa9850758420487399a374075486b41674521152026130, (packedPaletteRows 12 0x8c0446009a900d408ba011c882e2055090a8422c122e0845030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06b81537357a947a87684a09a3b28250863941a38921129062170, (packedPaletteRows 11 0x5e802b01094206a043500ae600922078482c1416090b042)) [(0x01784536a576a6ba296a7b05b3791290643345b28921915013270, (packedPaletteRows 10 0x2f010950049803c88122409110488454212e0913030)), (0x018b378a5a97b43757340956b5923259b0896a146a21124042170, (packedPaletteRows 10 0x234017408398044880e2087102784854142a0915044))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0248573975a36436a07857461318a6048342a59612215081270, exclude, exclude, exclude, color 0x0672145738a0584a453b867a4b876b508357b9b162213031240, exclude, color 0x0782571a56138359705a4345b994a7031394749621426062150, exclude, color 0x0786543b7847629637405a3b9129064a346a28952191501a270, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x315a932988b60a367407ab32769ba05847667a12b821182069130, (packedPaletteRows 13 0xba003c4026040f010941059802c8812221310498812414220909030)) [(0x574b29a9b1794ba753248509641ab0574868a2b59831312012730, (packedPaletteRows 12 0x5d002e021e900d4087a0124881a2101104a84854211a0907030)), (0x34679bb8615847a43263a50b5b189056478a4b568a21312012430, (packedPaletteRows 12 0x3c043d0826600d22078904c4402209310228485c212a084f030))] [reject 0, exclude, exclude, color 0x765697487358394a20b53481542684b689237b4012213061750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x698593973428b6473820958b390674857a5b2b4121612057630, exclude, exclude, exclude, color 0x08573a36145b3ba62a35b076b7a305a697a1656421742042130, exclude, exclude, exclude, color 0x87546a96026983325079a5437607548696487271a1312015830, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x32175098384aa64556407a686a912567309483699712124023510,
    color 0x5398710869a24737a344362809a859660548761a0221152475130,
    color 0x41265809a3973a795362a35687786398459a74265601412012430,
    color 0x8a394302a278a487956091567356967450a425765611382012430,
    color 0x2174a30a8765592a29534726893415064786489a9801312614530,
    color 0x04759938a6a6215a9727a34905846195076352681821413073240,
    color 0x4726a3094568915a47873a051387a05647858a249621312012430,
    color 0x832943606750915795440892731a4865074865a4a621312712530,
    color 0x41263849793a7538657309268a957a1a8972a8565601412012430,
    color 0x024832599761a704a68683a295918786a50a59765631412012430,
    color 0x932a408567a4619546a365091593a0564878a7457821312012430,
    color 0x578a4327395401a46673048596a450681792a9568112213063240,
    color 0x5793843993601a84562a084916479056487872a64a21512017530,
    color 0x37a6178a4539405545240786a86920238a9891676021134923150,
    color 0x0347826371a90786a2967a35a51389a6840825965641512012430,
    color 0x037462a99a54815a98439872051563784076a7895621312012430,
    color 0x098a238765217503a947235968a81936890947a85641412012430,
    color 0x726334a72a5186094a6a0328955930986574975a5681412012430,
    color 0x23348a16a79095268a70326995743560478162987841152054130,
    color 0x0a743580a6328476463014a5512a6976508476958912123523710,
    color 0x786a1603a96345347324850945a97075486941a58021172526130,
    color 0x2948054a430a17298963258a87569587640a37966a11213035420,
    color 0xa4853967850129278326059a163580564782894a4971312016730,
    color 0x8348a6705722069947809138a63a5476054879247412351a15230,
    color 0x6957784693a2085a38104138952a68504764679a3a12123024710,
    color 0x72192438576a095685a102699847105647885a944a31372012530,
    color 0x3008879492712486a24a35091345956048775264a961312517630,
    color 0x29650a62587393475537480676a1541876994872a812413031250,
    color 0x624845a53208959a21a7024376a13056478891a59431162086530,
    color 0x120a3825460a93596897263a98671794a50a78545641712012430,
    color 0x18359a72a6421a34223475098654a560478471859a01362768130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2084 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2084] treecertify704_2084 (by decide +kernel)

private def treecertify704_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x02365a4b7897481764949106b3b85263769b89835621321012740, (packedPaletteRows 18 0x2b2017808aa8054c02a2815120a88854422a209510248485b40298414c1036042ac0154408908)) [(0x3b86a26a945740546730514698972851358a7a978b21324012360, (packedPaletteRows 16 0xc084e022ea0174807a205d082e8217408ba025d00964403024080a3b0225600c908)), (0x327a570384564b168940815697b49278690b49a65921321012370, (packedPaletteRows 13 0x15a003c105e022e810f300a9103412220896c1055105248292214908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x5628708164585369a404a671a7b6b37a857a3a3214312021860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43b500346691878a27927504b7a857801395695aa512432123940, (packedPaletteRows 16 0x4c0435200e8111220b8843c21060911030b6803308198116c0465805288252406908)) [(0xab42510266309843175974b889a37378a9620769581243107a240, (packedPaletteRows 18 0x2f8015a00ba805d202e8417408ba025d0086280310238224c0c11810cb00b5105a482d2116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x732ba09136b4aa48266578ba274697ab3017898213841041320, exclude, exclude, color 0x160958127a25aa3487583093629843865789549027361761a20, exclude, color 0x503a0491784689a1825078947a27a01946675b8321345265130, color 0x8452492ba80157937a0b532b7890342ab8b7a56113795032410, exclude, exclude, color 0x406035a49b77a964578028b12627a0b436639b9112345265310, exclude, exclude, exclude, color 0x42672035940b9869418a2a354859ab8430b86381512310a5b20, exclude, color 0x06852483950471951765858276729ab8606a9a9331721012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93a5749a24805785193187596a76284a6b870b466b21321012350, (packedPaletteRows 14 0xf80138083a021d0092601122008a02448122217102a8425411299014c08)) [(0x3a257256ba80681634778134b58549a4b298a6949b01321012630, (packedPaletteRows 12 0x3c0455402a840f410aa0114421e120105048223c05098108a20)), (0x968a53785420568617a1340879273944078567a5b021321912530, (packedPaletteRows 12 0xad004e201a900d4086a011c48120496c80b6105b0421810ca20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x6297003a517058541737189623899587604a6a8142452623410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0158987293074a938a74591a625839875015a65423a21012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015b858a94a764a3762274b80143836205a898b36912157075a10, (packedPaletteRows 10 0x2f40158209a405c880a120708438221c05299006a20)) [(0x09538a7674186923478572064948716a49058635b912512021a70, (packedPaletteRows 11 0x4d02268047300a8a054482a2056c80b6105b04298094a20)), (0x0b5a84398493801324527463986ab5618a49096a791251202a530, (packedPaletteRows 12 0xbe0056802ea017480ba105d042e809740248811c121d8206a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x3729a0584b137a58760697454616a49035893b9214512021370, exclude, exclude, exclude, color 0x570088494564b23651162039ba3879b0488b549321276167520, color 0x560088a9477394317574802ba826503489a9489321561216570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74b586a6a3056b870914582456308b95a7175ab213462021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x386ba4a998b056591631468a6528424305789a9b7b21351012360, (packedPaletteRows 11 0x4500926017220489024408a108105076403b081d810ea20)) [(0x2ba5732648394519647716baab89703789a248946401231013250, (packedPaletteRows 15 0x2e802ea017480ba105d012e804b22038843c24260a0104456402b08158112a20)), (0x234b098786105679b1460782576241a204759a7b4b31253953160, (packedPaletteRows 12 0x8c402e020e900740298a04c420620931028842340c298090a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0xa64b93878615023a1b42a65b96083457697ba97112382024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa3893572840826471849a725465706943172ab2101352a15380, color 0xa7897b646506553a747866b9a42543a790b3998121351012360, exclude, color 0x04a681967904a2351587628765938a567056379321241048320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x093843b9b8447072a2785a9469a48a5183b9015a5612132023140, (packedPaletteRows 12 0xbc40560126900d4089a013c880e2117090682454111e0486c08)) [(0x93480609a3b058564ba93468768241524679041a2b12153a53180, (packedPaletteRows 16 0x8d004e201f010f4083a0134c02e220f108688154212e0a17030b80a3b201d8210c08)), (0x023a476848597468bb54970289b353710b8a61ab5612132023140, (packedPaletteRows 12 0xad005e0426880f30069103c421e2047084b8284c110d9012c08))] [color 0x427b346579617a599680b528579a081967165b8312832023140, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8734b9069a058b2730174681586460879554394212193653210, exclude, exclude, color 0x48a763a2945a629317864159475826749037967012153053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4275394683b68071510629a8b83a70698ab47a579b21431013420, (packedPaletteRows 8 0x2a4015100a8115402b8841c411a090ec80)) [(0x014b753a3899246a9a7586014986523705a898625621731013240, (packedPaletteRows 13 0x15810b9803c481e210f102a84814211a0496d00464023042d8116c04)), (0x4872359a9867506b2031479a19478a02b5178ba85612453013240, (packedPaletteRows 10 0x2b00875008a1034480e2053084a822340c1a0486c10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x4a58324698b7a29572948691b8b03879a118756013254014320, exclude, exclude, exclude, exclude, exclude, color 0xa26b2564831043989168a654375089a6238ba9b043251a15240, exclude, color 0x387a493981a2566a27389453877041a68516556012542024130, exclude, exclude, color 0x9834a36839140a2821a963b645b8614798b655b002542126031, exclude, color 0x48539462a98a067502678732a60638794aa5797121431013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273b82a9408965987301576b18b379760841a4565641325012430, (packedPaletteRows 12 0x2c4016020b00954807a01348822221110238184c050d8414c08)) [(0x3824a979a05868194104687a9672424305679563b571321012380, (packedPaletteRows 14 0xf0411408691054502a211510458811421260904c80b6105b042d8116c04)), (0xb6272385b097384b593a06571a896a018246b4565641325012430, (packedPaletteRows 13 0x13810bc0414422a2091090a8425411260615024980a3b2009810ec04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x485a972862512a7471239793863096a75864a56031951013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9658a4297307b920476a5a37940815a639b8256141532032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa357439689706b165426810a97b485a9a34852a87521231013260, (packedPaletteRows 10 0x2b4015820bc0425400e810911048813424020893024)) [(0xb53720894590757814613478698ab3464385093aa421251013270, (packedPaletteRows 9 0x17a00bc805e202f04178105a0414480a204d084)), (0x2370a30b86206549168185697a65824975830b7957a1321912360, (packedPaletteRows 12 0x4c1025080e805530049105450122415108a8814c11120609024))] [reject 0, reject 0, reject 0, exclude, color 0x027b57493656049a86a478152a8361875089a98132432023640, color 0x3a94289a7924015684053474a371053728b7656612516013240, exclude, exclude, exclude, color 0x78450195360561697269451789b374b850274a4321231083260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0368758924514083a54462a387ab99762a510576b912714016580, (packedPaletteRows 9 0x75003a201d010e804f10898425412260493014)) [(0x093875b4648530235a8172354ba9b8671a940b4a4912792021850, (packedPaletteRows 8 0x6a404d081e240f10878810c24160911044)), (0x0298a56354ab387394137401a2849165b30896b949126520256a0, (packedPaletteRows 10 0x2b200f420a9803c881e2415108b8285c1206088f024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4598795a087138a37221743a96899a745816a36025201410524, exclude, color 0x51b2758293924789a34a8758a343890a21a7b36001537410254, exclude, color 0x953784a2b32b5742729b84a4561483a790ab78a013512091350, exclude, exclude, exclude, exclude, color 0x57890531434b7834a27480938906719853a8bb92125120a1540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x239b472aa5905678a4953b81ba18413b0872a6858941275013240, (packedPaletteRows 8 0x3a403d080e8107402b88404142e090b030)) [(0xb85940a62ab075761a317689a7624382b96506389451321012370, (packedPaletteRows 16 0xbd0016202f04178083c0225402290114208a0424c01e440912048882441122055048)), (0x3a8b472ab530562a74953981798541290875a9b86841273013240, (packedPaletteRows 9 0x15480aa20550206809540289105c242e1081050))] [reject 0, reject 0, reject 0, color 0xb87aa39426b46491b710478946858329653ab67021361012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b46670aab308597424a356b8a524184927603617012183283150, (packedPaletteRows 10 0x174017500ba205d022e8097402991034422a1085030)) [(0x52904908b4a0857ab3b9a8748657417439650a316a12152723180, (packedPaletteRows 10 0x1710078108c045d200a8209300991024408e1217084)), (0xb37a604b87508545825a3b6756ba414093768971a812142623150, (packedPaletteRows 8 0xbc0215040e810740279803440820a05030))] [reject 0, reject 0, reject 0, color 0x73b8140a9b875296a02976463a749634a84988a012132423170, color 0x03652459a7b7097a76219583a84897365056bb9112432063410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x692b3a4970858324b143067559b64480256a9a61b012381581230, (packedPaletteRows 8 0x6d0036081701134409a104d008e2109084)) [(0xb39603784856742b92764598a941b1895673058a6512312021340, (packedPaletteRows 9 0x1900bc0856022f00954083a013c88022811048)), (0x306aa09848455624328745a99481615376980ba67912312521340, (packedPaletteRows 6 0x28817402a89054422a2097102))] [reject 0, reject 0, reject 0, color 0x8324a7b94549527379a05841248b371682b855b01a315021340, exclude, color 0x56b6380445a2b956725689a716803759147b919012312827360, exclude, color 0x38547536450679b880193a962b907b56241b906212371241530, exclude, exclude, exclude, color 0x4a7973ab9621852651379534ba20b4a37667836021541014250, exclude, exclude, exclude, color 0x64a50b08738246143976579a3487642590a5150212381781230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0525169863108127576981544937863825b90b79a742431036240, (packedPaletteRows 7 0x2d0216805122018813c241e0a0f014)) [(0x06578676a94525147147096aa2b97395a8062b924831231013570, (packedPaletteRows 12 0xac0415081a810d40289804450222411110888444408e1095048))] [reject 0, reject 0, reject 0, color 0xa14b02812a4324a77435a9b975ab8b195057b65293513031240, exclude, exclude, exclude, exclude, exclude, color 0x917406b705845387570496126894042768a96ba321321612350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x258b16a20758ba96a9b28637638473984038a931013726721b0, exclude, color 0x25631b3908515b97b957a87264a912768073a9a601283783150, exclude, color 0x0a77238705a1481684579945a889a5267029665431931013240, color 0x207786b89954a138924576975aa1b657805ab84103263536120, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x193563049298a7847a24a16785785a6725a69a686502431013240,
    color 0x24387a5297a65059a4701835728963074861961896142a5013420,
    color 0x4937830522964817a3421a48a57698a2936576875601a51012340,
    color 0x0377541a664a95682432460a859a1763580a95898912312021360,
    color 0x0188a27355449a9356496081a27866429a0877a65631721012430,
    color 0x32a57639791490a18479048572846a50875319a56512a32023140,
    color 0x31298a41a97056548a3453087967a840948168697621325052130,
    color 0x05a48389a619458936474905a2728217690a83676512315021340,
    color 0x064a832036150672a9557486978a42a3957404988911231573260,
    color 0x973a2a498692504a830287a9476580816a9255836511463023140,
    color 0x26779a4398a313285301857a8497256827a49456a501621019630,
    color 0x0456273564a98a298391087a83762a82970565647a11324014530,
    color 0x52803067405719a689415867a27947a36284036a8641321912350,
    color 0x049a869239a570235744167598678a3752368905a812431016240,
    color 0x9583402a6a9065571681643879a87642958a02a77431251013260,
    color 0x47568a31a2629063572092617854630497a159a77811342054360,
    color 0x6297408a7a3075584623648739a74245386a0869a511251013270,
    color 0x538a027967a94a47370519862864736982054486a911321052370,
    color 0x013549368a60a487176485a998a576257983059a1723421026340,
    color 0xa38630a74059982a4459168762754296857307865711321026340,
    color 0x1998a4674261527a343a58798537974869301a283600562124051,
    color 0x876890274560567a153164587959a8434986039aa421321012350,
    color 0x40086573548798a327427301a9a93965a30148613912652125670,
    color 0x436a308725a065197841648586294a452873059a9871321012360,
    color 0xa66a0413487805278238796a793643049a76595a5712142923180,
    color 0x53679085706485243284659a461a539a14860a977412312021350,
    color 0x964a46a830581285a801576459a34342057692796571231013280,
    color 0x32807925805a631a41895367a7639794268509a65641721012430,
    color 0x9a6028a2506519764461987a58a742743985079a8531351012360]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2114 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2114] treecertify704_2114 (by decide +kernel)

private def treecertify704_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x81657a4314528992467076a373a86325684659b4b9103290215a0, (packedPaletteRows 18 0x2340159008c010d02068083402a9802c882a240111028244c0c2d8414c0845805288112116902)) [(0x4b58a920b7aa4169173065741b2a92379583674b5710326962310, (packedPaletteRows 22 0x1340098083c015d202e8417410ba0244c0224413110988114212a0a150428680430815810ac02a5101a48212110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, color 0xa296341076582b6a850567445b767a281839492310b21481350, color 0x7368435747a82621a902a95546596a4728a45ba110362087310, exclude, exclude, color 0x489a87146a272358056845a7942604a713459b6315721021380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x369574186798b27505684279a653086719835b8412321021340, exclude, color 0xa55094b340b682b3065842ba89340857839a594112a21821360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x712a50869b6239394bab673485839255a42194566810127057130, (packedPaletteRows 11 0x56801f1017410391004442e0a09042b80a5b20098412a20)) [(0x712a3b86983249359470b6a43186b37574b68456691052102b530, (packedPaletteRows 16 0x7d003e201f02034801a205cc02a440111058824c24261085048a6401308098108a20)), (0x61a9b02674938553ba4b563a79823ab249618456a9101250b2130, (packedPaletteRows 12 0x7c4036081b010f480088844420a1089042b80a3b081d8106a20))] [exclude, exclude, color 0x824735a148698a249609657b5a72764a5297456310381021430, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b104088545967252685a799854b63798447879120132634150, color 0x814798a3763a523796a3158239675748904566a012421091430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2137ab49a863956b23804ba7854568a35769586a5610412021340, (packedPaletteRows 15 0x3e800b02058021a400d011e600d220b8a004442e209710238211b200d8054a20)) [(0x21374396b98a4867a940a2749846587ba3698ba25610312021340, (packedPaletteRows 13 0x178802c100d2006808111038815c242a090ac8056102b040d804aa20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 24, color 0x3457909a84717126858a619a896349a79728a56210642024310, color 0x734692545689a9287608794534a6b75aa328756110213031240, exclude, exclude, exclude, exclude, color 0x95860088597467a34325708b18367a49a634b04121215735620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43256187b150452a9468a96565b4a962ab4ab1987903231031250, (packedPaletteRows 13 0x98804c011d080e81151028848440c22028ec8076103b02098050a20)) [(0x31257286a490458a5479327b687397b489a4ba98b901312012430, (packedPaletteRows 14 0x1740078206c040d0806811122028813c211a091103066402b08098054a20)), (0x261a7038839b4595b621769849876756b1a382975640253013240, (packedPaletteRows 15 0x56801a805530099105c501e1083050b8245c109e0494c80a6100b0205804ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, exclude, color 0x42356b79a48a67514838b7a1765b9826b8734690212130134a0, color 0x621a47332908a9738485a715464687a978a5459103162062310, color 0x2915749746a3b85a0ba74b3a2662ab393976446150124032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x43765b4aab81282b802a7564836577136a89856a5610432023140 (packedPaletteRows 19 0x56201301138023a404d00ae600d220b8a004442e211710498813c2106084f02476404b0425810ec02) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 24, color 0x2183509b8a56a7ba7349246a8797348aa327464510182023150, exclude, color 0x834250673b7a8a2679b68b2139674ab2498ab56110438023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4965a4b93716725a0b2568478b359b678716b56310432023140, color 0x738b0a445827559aa02879ba3435ba2492b7a64118137023510, color 0x798503456a25a42686749a349836745a9285664110132023510, color 0x584b34a715ab760761984237b6638a5286a51ba120231063570, color 0x4265a3b835826707a4b25794563b76a89876b56110432023140, exclude, color 0x8a37b2b893a47502b7a58752481487b3a31976451014a032150, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x128a947b679752415034659839b86863297b53a85620415013240, (packedPaletteRows 12 0x1c045e008a805330008884c40a2108f04878214320298214c08)) [(0x36bb257649a81415b0149867783a9a836959728a5640531013240, (packedPaletteRows 17 0x59003c4035081a810d402298014500a240111028823c122a049501496405b042d8104c02)), (0xa397235a42a6141270149678b768987b395958625640531013240, (packedPaletteRows 12 0xac0856022b0047408298004440a2091084b8244b202d8210c02))] [exclude, exclude, exclude, exclude, color 0x23106981728b6163974585683987562047596a9451324024130, reject 0, reject 0, reject 0, reject 0, reject 24, color 0x294a4072356861287a529791a2839a746853756031915014320, exclude, color 0x3925814b46785a1775028b87614a95b6293a665160342024310, exclude, exclude, color 0x271b38aa9695484707264894b66398a53895256150312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x437ab8789259124560924a6883a57617b959a6385610472023140, (packedPaletteRows 17 0x9808ba801d200e8207404a9105c502e2401110b8845c409a108504276105b042d8116c02)) [(0x175b09a4b264372a8924a875481598a179b6987b5630512021340, (packedPaletteRows 11 0xe200e840f408b91004441a205309028211c092d900ac02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 24, color 0x41a9266b5877936a5b842a2795390a568745656031214014320, exclude, exclude, exclude, color 0x3746a295837179a54069a5ba824bb632b516a56021435032140, exclude, exclude, exclude, exclude, exclude, color 0x539ab789273625840768b53392784861b945686110425021430, exclude, exclude, exclude, exclude, color 0x31a06687a129672a89b7497a3b7319a6892b656440132023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38a7190b74a274b594a0b3615792b38547b294566a10321521430, (packedPaletteRows 9 0x78208a8045200a88114208a084501161093048)) [(0xa289320bb471547894a03895716b3785489ba4569710321a12430, (packedPaletteRows 10 0x2b100d8082a4015020a808f220389034422e120b024)), (0x769a024386bba7a8376158b7343b5a85782ba4562410421015630, (packedPaletteRows 10 0x2740078086a024cc026440111058420c142e0843030))] [reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, color 0x35a94a58b19784a8b2014b9a578b93237a98565120231031240, color 0x65947817863048326910934872a3674956456a9012528721530, exclude, exclude, exclude, color 0x53783619684647b280971b3a928315978645627012524041530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7364280aa5415483b560269874456b736155b2789610312812340, (packedPaletteRows 10 0x1f400f8807c1055200e8057104a8485421220497014)) [(0x3b06874a259572a92537b50a9845613687494ab86a10312814350, (packedPaletteRows 11 0x46400b1007802ba405d102e841740488844c408a1203024)), (0x357b029a95724764a988704a92456136875a9238ba10312815340, (packedPaletteRows 10 0xf04118106a102d0082600d220984254109a0603024))] [reject 0, reject 0, reject 0, reject 0, reject 24, color 0x639710782b852b82694b67154674a6594963782013152054310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25859649a472ab8a04b5892ab8318b4a6197b46130132023150, color 0x526763293a98475a30597a1456147b96a96177a012143043250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82640b454269763518aa958b1983ab587607a9245631312012430, (packedPaletteRows 9 0x19008c403e00ae808114078815424121095014)) [(0x29a83b52b571648914608675412786b9872738a55640315012340, (packedPaletteRows 13 0x15a002c4016008ea0134809a204d02268055220389004440e2097090)), (0x0378259b4366b087564b751a91a87a137b8197655624235013420, (packedPaletteRows 10 0x1290114203a0414480a2115104b84854211a0a0d048))] [reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3780161504694a738ba76ab3821b7420276ab5642a316021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x865302891b79b7374762a985b796145186324356a510412032470, (packedPaletteRows 8 0x8d00460223004d4804a0204442e2113042)) [(0xab286b8a9431473744970a3582a39759b685762803106149126a0, (packedPaletteRows 12 0x6c802e00ae8817410ba045d008e440b10278420c12160847024)), (0x978a082b62a567374170689545ba8283964b6591ab10321912370, (packedPaletteRows 8 0x4c043d2012810130089102c50120917042))] [reject 0, reject 0, reject 0, reject 0, reject 24, color 0x2769156ba6b4937439a859428a4803628a52658017145072610, exclude, color 0x35b67264896b1473b809685297248653943a5a9110321052470, exclude, color 0x281a4a85344313656073ba4a72b55a789567878016724b62130, exclude, exclude, color 0x76a58343644966937058454892217856815a7b9120123023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x61026549974375238970487a31457a6179b8aa5018352412630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9674083b4257b67a417065988529439a62453416ab10321821370, (packedPaletteRows 10 0x2740138209c015d081a8101300588144122e0607024)) [(0x3905a7594b2159ba4760859182ab42736841846a6410321827350, (packedPaletteRows 14 0x2b20078203c014d02268093402098054442a208f090b82844122e0845024)), (0x97a4083b42576ab9417065985269b39a6248b416b610321821370, (packedPaletteRows 10 0x1701138022a203d081e810130069102c42220847024))] [reject 0, reject 0, reject 0, reject 0, reject 24, exclude, color 0x37584087032821a3a65b374659146570ba2681b2416130a5240, exclude, exclude, exclude, exclude, exclude, color 0x059a7a248493843496805a87467689a22915365121573032140, color 0x3278459461a95390315a7a5789507648894a167012321a28430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6350680181497359642784851998765072395a1273412052340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x019a47823590a956273a95b4b746a2856b0362a765b1413013240, (packedPaletteRows 11 0x462006840f4101a041c409e120b04858213c0c2a048f014)) [(0x8325067921b3ab1724798b53b15796718505a8979642413058240, (packedPaletteRows 14 0x2340118083a4055081a8087402a91004502a24171086842240c1a048d014))] [reject 0, reject 0, reject 0, reject 0, reject 24, color 0x4357069847b72548395b68a63518459765274a6210312021430, exclude, exclude, exclude, color 0x245678956a5732493072698159678165a764398014213031420, exclude, color 0x37567614a1b173464527ab8a154b3a56256a889020312052370, exclude, exclude, exclude, color 0x147a9376924ba80b915a3657a38a6b949a17456320261041230, exclude, exclude, exclude, exclude, exclude, color 0x32506b1a31a87247683aba817b671850762988b542413056240, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 24,
    color 0x419972048685397a8232a746a5268365798837a65601a14014320,
    shareSome 0x784523078a9032931b4b95a37845a166570ab29818214130b5240 (packedPaletteRows 13 0xda006c8036081b020f8086c015d0422810d300691034481a2207102) [exclude, color 0x041528b6b79a2342798734906968908a638ab7a126413031240, exclude, exclude, color 0x824a79186a693825453798a7194a56703a7295b012513031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x2a8650167459745918a635847a23549863a834913710321026950,
    color 0x241937a88a3a7679265085319a36892594786465651042a021430,
    color 0x412653a7a767959674180394a22854689a6394685a01213083720,
    color 0x241a83647a95899735a06258744568a75693978a6510312021340,
    color 0x97a65417516346239458349742597128965a68258700213031640,
    color 0x02aa8687439540974745368a87346319760916576512125023140,
    color 0x031a5a42279646287548369a1879a75681093a576982413013240,
    color 0x231a067294812479aa84367579a58568219835966540513013240,
    color 0x3685a4945719813a509768a4429781a8792a72365620316012340,
    color 0x895601699a527573248370a146a24384a76585466410321821530,
    color 0x03a29a48386670148524653a978917557605796a7521413013240,
    color 0x369501348a7427785a6628a594456a4819727a985910312021360,
    color 0x017a5246435a67197487068538a91893761968a56524235013420,
    color 0x7a45320aa4556737401867952948a925364863946810821912370,
    color 0x0a6524539720384795987a264176a79a510a23878613412015340,
    color 0x5342085947646197a8607594a926137168227a389a10315825340,
    color 0x3256476590a929746706842a814a64301899a834a817312021360,
    color 0x5396086765a4828a243371a49524795794268456a210321017630,
    color 0x624a093784558425a18379a614456712a98a37699810253013240,
    color 0x28973248436710a19563758219a5665a7898a7955604263013420,
    share 0x576aa56892871b47303247a528a79392468b63958410315012670 (packedPaletteRows 0 0x0),
    share 0x5a2b953a4614a426747605987681a3786128396bb810315025340 (packedPaletteRows 0 0x0),
    color 0xa9562785775418643634820547158386a792a3969401312012a50,
    color 0x83047838a62947592954a786a9167293681726515610435013240,
    color 0x2503266191588417939847a54a6199a7860583a6a672413053240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2116 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2116] treecertify704_2116 (by decide +kernel)

private def treecertify704_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8930a248b549a637695a407981762911705865836012723132540, (packedPaletteRows 14 0x2301174809a024d00aa221509048241c0c2a0296c40b6101b042d8114a20)) [(0x30ba9972752a8b8647a58a4b01476811307b6b266012435135240, (packedPaletteRows 16 0x3c201e081702078089a80448826281312058884c4226208f090881223082d810ca20)), (0x906a8249753b2883a6b548790147b69130796b966012435135240, (packedPaletteRows 11 0x568017020f480298014481622070481822440929840ec08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0237497ab4a85669b8456809318a749805a371541512123032460, (packedPaletteRows 13 0x158402a8035080a811330069104c5026204b090a8211b08198212a20)) [(0x326a75a84580b6153920819657b79980364649ba7b12135034210, (packedPaletteRows 10 0x2b40094802a201500aa440b10288244410918052a20)), (0x5300aa764528b4631b81945607b677a0348872b69412135835210, (packedPaletteRows 11 0x360817004740828a054482a221510268125b10258214a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa523b1646804793a58069b53478b76b817359652412a9031240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5778246456029938270418675a63051919a58b6312134034270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a8459a450934362b8a46879861bb726a373b6a6501215031240, (packedPaletteRows 13 0x580239102c501624171045881542402088f042b80a43022d8048a20)) [(0x29a7516a455647a9248876353815a032874b78496401216031250, (packedPaletteRows 19 0x1e020b00535009a404d04268113404ba015c40a21201044b821540c2a0496c40b6105b02298046a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb275697a602544a3959a57254638a97479b3864101312021350, exclude, exclude, exclude, color 0x8237654467b658a231697ba95875409892a73a9101253031260, exclude, exclude, exclude, exclude, color 0x2795a9676360847382b75b837a08156951b2969103132a52170, color 0x8a67401a26b753b83740654ba80567482b67490121352452130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x094637248b3850ba949356a8278a4179b30a51b95612125032140, (packedPaletteRows 12 0xac014d2026810d30069103c501e220f10248481c120e0849030)) [(0x714b996445032a236807b64936a2b6809b3ab9765a12127037140, (packedPaletteRows 10 0x2302034041a0144442621110908828440c118116c02)), (0x07364247ba3895a8949b07639726481906a156875612123032140, (packedPaletteRows 9 0xf4207a025488121207042481844052d8206c02))] [exclude, exclude, exclude, color 0x429505ab1a93686948a575782b17685086a717a312723032140, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4136529a83958964804a67327a54b675b896a56012123032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x572080745a32bb698460579358089537649a796112134b34210, exclude, color 0x15a4536686847b2067418382a484176a79a45b7023230103521, exclude, color 0x04b36ab3864684895a403473951a07b67518b56212128032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb185602a86a74238773a84959a4652596b037b586541213031240, (packedPaletteRows 14 0x2f40178109c040d40068109220784854110e084f0149610430225804ca20)) [(0x01887ab496435479876958b3b94172569b03b2986521513031240, (packedPaletteRows 17 0x7802aa8054c02a240f110a88454412a204f090482814091e0294c20a6084302298054a20)), (0x518b786a6b27a236b302459746a150578467a4569431412021830, (packedPaletteRows 15 0x2e801704113008890044122204709008221410aa061502486104b02218052a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7135869a450485b67290467565a12320948a87369a21317421350, (packedPaletteRows 13 0x1840ba1044c0222411108a8215c0c0e0496d00b62003042d8116c02)) [(0x8327136445607ab9505ab6942a47b9b02a7a71955461325021360, (packedPaletteRows 13 0x11c008c8046102302118088c011d080e808740219800c4406210d048)), (0x2458041aa8309b167b7a3925693579786b0782615631542024130, (packedPaletteRows 11 0x5e041290174104a042501262097090981253042d810ac02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x042a8396727a475a3915a069367889062758956141325021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32aa89455437924b1170468368759b620a9768a10501253136240, (packedPaletteRows 14 0x270407802ba021500a6441112068844441160897014a6205304298116c02)) [(0x67393845a26718276b40968a294a159403787a190501328124360, (packedPaletteRows 20 0xac205e041b010f480ba083d0226441711058821c40ae121705058220c0c16048b014b6205b082d8106c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x932774a61156a920847938a413508746645a8a7031512962530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x826716345b7940b3792409a1363b692085647a8b9512821071830, (packedPaletteRows 10 0x2304098105a405c882e240909078243c10ae0617024)) [(0x03652a678b1984b8945ab703619728b74b0694975612a21012430, (packedPaletteRows 10 0xea0074403a1055040e81172208848540c1e0495014)), (0x085994286a1873a396737605912b3a5746058456b612421012430, (packedPaletteRows 12 0x5d0056082290114208a04548826211310498811c242a0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x78684b9b540919517334856193a73a8627a5356021214078290, exclude, color 0x059b843a3397526b3460b8186b9118609a45667212524014530, exclude, color 0x728ba871340946a33089671a932b09467a47556612921012430, color 0x068134b8627ba497587456b02b51740568a5656321312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5268074a4694583a7911936578a26789a608395bb612123032410, (packedPaletteRows 5 0xba000c802e08022813048)) [(0x826b09b54634a81394a763150892ba845b957469b512123032410, (packedPaletteRows 13 0x11a000c8046009e820b40269103c4402208f09078281c109e060f014)), (0x0276857a463492a34b11736508b96580b799b5476a12123035410, (packedPaletteRows 10 0x2320138022a1044c022281110888811c10aa0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x62b4948563750b75053749882498564a7396b48112127032610, exclude, exclude, exclude, exclude, color 0x57a981b46074a82594347058a1795b39b9823ab231218031240, exclude, exclude, color 0x8a70948570225a911657a8345668a970732659a312143034210, color 0xa3b0589b034296a384a692b7a9651780569ba98413612071340, color 0x24358688a36165a73741529ba9962b3aa879559010105230612, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67b3952045a9681b35751679384a5284063829630701247134250, (packedPaletteRows 13 0xda00ac2036021e90154407a014cc0262113104a82854112a0845024)) [(0x63a77a9b45126053b9694681b92572a39858b4150501324124360, (packedPaletteRows 13 0xda006c0446009ea00740259103c481e220f10478814c24060905024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2165083599238576946028479306584746b15a7731482021530, exclude, exclude, exclude, color 0x71b654a4580a9329470165a5913204599a7b6a6231326021430, color 0x297368ba24150739655278454603178968a798b104312492350, color 0x6022964b5719547387136352a8980a52a871b57103651382460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0878a52b4b27405a996a485bb46711963806358a3912915016270, (packedPaletteRows 9 0x15900bc04451022810f220a88454412e0905042)) [(0x092865244357a13a7b643809a358918036a8479279126170a8250, (packedPaletteRows 14 0x2f02158086a804d202e821340429105c441a210d102b8482c142e0617014)), (0x0298a53784160974837b495643a285704ba64917b912326562180, (packedPaletteRows 15 0x6802b20018108a403500aa6013220a8a054482a205109018221c0c160487014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42198063a7b1951a7028a96337498654a8b78a525631542024130, (packedPaletteRows 8 0x2a1044c02e2801050b8243c109a0481014)) [(0x04571b76a8692694a78b04a3ba1373680b98935b9321312021670, (packedPaletteRows 10 0x174009500aa40250212808940259103c241a0845030)), (0xa73520368608145794685b7a67b455a7b80b89a39b13412012340, (packedPaletteRows 12 0xad0016402b01055007a4025041e8047220288814409a0903024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x749b01a6808a92843879a4b149b66570b2a378a231213071240, color 0x698b8392852b376a026749154635079879241a7101352158360, exclude, color 0x82a356b7a60954b087436427a803278537b8156141526032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb4870697a082712943498a7669a511695802a5765632413013240, (packedPaletteRows 12 0x8d005e102f0417810bc045e00928103404a8a01c242a088f024)) [(0x01577662497135b4a2850a69964baa69084b2a458431312052370, (packedPaletteRows 8 0xbc010d0806810f12028883c422e0847024)), (0xb1578696a95025841309a87678ab10278954672b64312130532a0, (packedPaletteRows 9 0x17a00ac2016082f0209402898024408e1209042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3184aa5497825863709536a684936a7497a6556021215041230, exclude, exclude, exclude, exclude, color 0x3196b5495286870875639a4596493a52826a17a201048324103, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3287a0196550428672343a899765aa1795049a876512354041230,
    color 0x0268a3a9975817795643480a91a7324695a875464112321062530,
    color 0x2169752654439a3a7587034689a4517852a89a766801213031240,
    color 0x302646909aa0525a8732764891546437890897a17811352154360,
    color 0x2345635749102495a4187652671a8a687397986a8a01312026450,
    color 0x43278a495a0318785207569489576960738a69256511432032140,
    color 0x2389571089067628904a2635137a55068476a589a941712451830,
    color 0x6734301a5402a99582a97684a8265865470978414511359026130,
    color 0x596781a4203572a5334207a9138940576488a7696941812021530,
    color 0x6a84273557905a792a13890416a348208975a5464211326068730,
    color 0x76582540459438a3847802167939a619a25127a66a01237135480,
    color 0x6278436a5829403576880a1672456057a49a73959a11342021360,
    color 0x342558304569a7a276971658162a88940329a8617001347124350,
    color 0x2954352aa46071374486029597a640385677689a8a11312072340,
    color 0x0467183947a493a873950672a586389504a726a85621512021430,
    color 0x075125968641495733a80576732a5a370199468a6812324042150,
    color 0x035647766745358494890532927a8258a678a269a911213031640,
    color 0x248740569338196593709a38717362aa780458a55612421012430,
    color 0x2a46075874903438971831a95662aa79640598676512123032410,
    color 0x935745766518a032841627357419524a769a92868601213039a50,
    color 0x200865329a478094856498a7346718149a0735a2a912615715260,
    color 0x14960983a73453a4787956a24a618356780782a66521512021340,
    color 0x246287455391751a638056298974a9a38271a697a701045324103,
    color 0x243069477a5887345089754aa21499a1026658a35613625021340,
    color 0x47a236388479251947320568986156a50795698a1901213573420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2180 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2180] treecertify704_2180 (by decide +kernel)

private def treecertify704_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x82363ab7919b40a7810b75a9b28950a9642b84565641321021430, (packedPaletteRows 10 0x1f10118402a101c480e220710878424c108d8206c08)) [(0x6375026ab92918984104785a4a593b8a520397ba8521431037240, (packedPaletteRows 17 0x7c006c4036101b02098086c025c4106121704428210c0c2e0497014764023041d810ec04)), (0x415696a38907abb388340a2929835a025691b7b65621154024130, (packedPaletteRows 9 0x9880ac023d00a66011050a812440515900ec40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x437526a613a7ba105b7969a4566b97253a26b89021431031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39b96288471540a78650834a7926a385729b14567a01324192530, (packedPaletteRows 14 0x2f40078202c043540268113402b98054882a240d11068822c21060915024)) [(0x85a432572916406a3740386a7995a782a4981465b701326182430, (packedPaletteRows 8 0x8d004e0216900b4205a081c421e1083048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x27562a65874183953498a16836959628a5456b9001324142730, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36b7b3a419087a49103857b927a304762a45b56281821021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0148963b4a765053964653278a3a927489a10a748921195052460, (packedPaletteRows 7 0x5e202e900341078a034240a1087048)) [(0x079858264335648356a17a0284b6a2643a019a974921137072580, (packedPaletteRows 8 0x7a100d04166013220b8842c411a1207048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0968855438579734ba72639b641653902836b29412217071540, color 0x72040858430769b78ba72459454185a930a18ba132132532170, exclude, exclude, exclude, color 0x0a67b81a44976b384a24a07365488791b025598312213031b40, color 0x028683a46754a83a494690237548729018976b9321156072140, exclude, exclude, color 0x0b8275849799356816a45077356540281358b49321129062870, exclude, color 0x038454896a5a357925406814636731904a16489712192032750, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3184a56957076448329b01862983560a8427979a5621351021430, (packedPaletteRows 10 0x128415300a89054442a211709068425c142e0617014)) [(0x47a80a389123563742b18309b537890845ba76ba5621451021430, (packedPaletteRows 10 0x2b40178087a403d1026808d402988214120a0885042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x43564778aa96314215987958a7297843a0a5487021231035460, color 0x0183b5b4972847a920a95a92759548702b85b56431371021430, exclude, exclude, exclude, color 0xa6306989732874b983b456265494a8b0512b97810117242a360, exclude, exclude, exclude, color 0x056715a43603794a759b669b4592367a50a59b8241231031240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x069814734957a3b692638704a35684570863978989121520521a0, (packedPaletteRows 12 0xac0435200a820d402b9105c482a2103104284824112e0617024)) [(0x36068045a9a94b4732436705b7a511079456a9b67b12312512930, (packedPaletteRows 14 0x1710078088a8035200a820d40889804450222411110888444410a1215042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0987853478630534154369843695768490691a9212271017230, exclude, exclude, color 0x0388a14397369b9670a82a48697549108313ab9212642074160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x826b3677a190a3b89107b986b93a502985b7a4a75641321021430, (packedPaletteRows 7 0x3e202301054202a0454880e2213042)) [(0x36897a69b108a63491a85497b873525948ab04565421321021630, (packedPaletteRows 13 0x78106a405d021a80894027980448802281710878825c12120845024)), (0xb75324997a8336978693015aa2857142a89574560501426162430, (packedPaletteRows 14 0x2f4017880bc105e042b01178047a8035041e8051050a8240c11220843024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x035a7a94ab90b6172294867a937b6178653908b56521134034120, (packedPaletteRows 9 0x742059802c880a0a15048a8224410ae0617024)) [(0x57b6a54490683427103875161749b283067946b48912295035210, (packedPaletteRows 11 0x5e802aa0134407a0154c00e4415140a89054442a2115104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5968524308b23649049652b68b49706483a467b121185035120, color 0x3b697360765783a44b807a6a6880523491543a9121127082360, color 0x6a97624083a241380562a57894134057983a58a921176036120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x917a468682508383479350479a263a42a97184567a01125952130,
    color 0x3189008672a4577935406759385a6529680148494a21123632170,
    color 0x467a95278a3027123785824a26948831a69475469a01135035120,
    color 0x82750087599645a344316a85a954334a760896810112271637250,
    color 0x3166a5889a824597a70341989273a2489576a546a701321021630,
    color 0x714503aa3639268579085173827952a9870464a85661421021430,
    color 0x786a3637124aa9276240597895a283897a0514565001534143620,
    color 0x5aa03099734267147580846a9269548831a609757621132823140,
    color 0x63a53761a450282987584a0793786a12957a14569701324124530,
    color 0x958338678aa230247a9079a563a79602497814655611425021430,
    color 0x796a0a835683299437687a05a283520459a864565611421021430,
    color 0x068a27495847a0375a953416342957298a6406495811321062730,
    color 0x0468a797367582973358019a9a18319a480674565621425021430,
    color 0x32564a040739256a760785197a46889026a34986a811231934270,
    color 0x3260525878495479a16379a8879369a527160465a901324142530,
    color 0x2354648927158776a1939608a58a93412a987456a801326052130,
    color 0x609801a5423749a37452638951a3875843a904968912172572410,
    color 0x17a53648a3249a62495a918398573792045a64875601621021430,
    color 0x209856a34a8713937754980a6378546805a23a390912261516270,
    color 0x1492465a39a3893673589462685a27a28691027856011a4024130,
    color 0x900945a4a43023a713578619681978a2759405687612243835210,
    color 0x78956134802a253a43a10698a7936026874956a75641521021430,
    color 0x132383984596842975a14783a879072a513099476701204501285]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2306 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2306] treecertify704_2306 (by decide +kernel)

private def treecertify704_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x71960458563029a73563a7484ba762b9a60ba5679341123025140, (packedPaletteRows 13 0x118808a400d0806805710288421c108a048b01426204b04218110c02)) [(0x2a95b264b3175338a04618976a17b8b76957649a9310234054210, (packedPaletteRows 15 0x1600aa9015410aa023d00ae6017120b8885c40820a1104438124b20158812c08)), (0x0169728a8443a08355b9a687ba5462b75603286b6541213031240, (packedPaletteRows 15 0x3d4006900340879803c501e210f10258485421120a0502476204b041d810ec02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x039648875a728a38a0b474195b7ba015a523856142213013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9874328a261504564a9083a971239686a4985456ba10321512430, (packedPaletteRows 6 0x1f401148079803c880e240d014)) [(0x7a6483958402849a5871605793392a629a768465b510321721430, (packedPaletteRows 9 0x7808aa20550406221110888810c24161085024)), (0x73a5287b850493897b5934176a1ab985697184656b10124042530, (packedPaletteRows 11 0x3e020aa0074803a101d022a601122028845c242e1081050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, color 0x32676859b48a63471b034759574b7465b845680012321512630, exclude, exclude, color 0x3891ba4256795a83560a786397582b781597a56210126032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa59527474a0931129a883059ab465b218743b4976710213b34250, (packedPaletteRows 9 0x11810ac012d2016841141028813c242e1097044)) [(0x937a689245059113b8a5702a84456b6147982a47a810312472350, (packedPaletteRows 15 0x4e202704138023a8015200e8087402698034481a220d102b8425c11160617014)), (0x57a813762404828b549270459646539167896257b910312681340, (packedPaletteRows 6 0x17400f480a98054880a0607024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03851b74256b4078a46287a59a657a76530b32a85614162032410, (packedPaletteRows 9 0xf8209c041d100e810312028880c422a1093048)) [(0x38b7925425096a7b1a460735a59b42a65981a37b5641123032140, (packedPaletteRows 14 0x308078208a80452022880f4208a044500a6600d110988104111a060f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, color 0x4386892a475139469a8455974a7a9380a815965021132032140, color 0x235a8658a60b474b0567894578874a6b7962146113342012350, exclude, exclude, color 0x27a62941509843794aa76359561a752983a5756140213031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48b52365a7094737417089657265892456363591a610321912470, (packedPaletteRows 8 0x4d002600a290114048a015cc02e4413024)) [(0x245692467b0836375139a8748b71a7a246ba467bba10123032690, (packedPaletteRows 10 0x1740058084a40250226601314098904442020a03014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, color 0x82607ba7696b53765381453a98784056195a74a012321912730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x46012582378a0374987655687397a56427694a5013132462180, color 0x254498a647a37568a27949a871139865792368b010312612340, exclude, color 0x6938872a83b3761069a742b8a94730587a931b9012621a12360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24563878b6a5ba2460934ab8749281b469263a949710213013680, (packedPaletteRows 11 0x2e802310058027a042c882a281712008283c122a0883024)) [(0x245638789675b82460534789a4729195672635949710213013680, (packedPaletteRows 15 0x5e082b01058024a405d082a810940459105c482a2101050a8243c10ae0603024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, color 0x1456a7981063294547a58a78347638a96a58989230231047620, exclude, exclude, exclude, color 0x0a511867027463847639a918745976803628a694322130a1240, color 0x45727a7830396538310698783695a9274554669120421851430, exclude, exclude, exclude, exclude, exclude, color 0x1567394a378b49023ba466ba194176a99364b8a270213061720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa989287403747634a1709568b826a34689264a595210231631470, (packedPaletteRows 9 0x15a00ac085e0226810512018885c420a2057048)) [(0x375a26940b87b2a64170856968ba4936a8484219a610231431270, (packedPaletteRows 13 0xba003c201e080f010f4207a044d0116600b220b8904c212e0617024)), (0x259587b403966a2751609578b832538649279b18ab10231631450, (packedPaletteRows 4 0x2c0144c02e0907024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, color 0x92a55b4631796a63475187b6945867403a76bb4012293035210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 24,
    color 0x2148a9641607a46835238569a521995784a397a55670213031420,
    color 0x2518449976a53839a09274687a85437894a68a274610132032150,
    color 0x3866527749952714502345a651a9447a689a84379a10213063720,
    color 0x7438829a96045a69491a34875a7612187a6328766510253013240,
    color 0x25394847089a7a649a71894546a73381726912656510235031240,
    color 0x856a93456a029729658310a847a37657298a54564710321821930,
    color 0x3897498145063a82746a1476857965475395a129652023a031240,
    color 0x2a75524638096731769a643785465854129479839810213014260,
    color 0x249589a41607a47a2363258969873357986a83165610271031420,
    color 0x92342366a5854737508719647169a48236a57a89a610125042310,
    color 0x02652871a784735494760398861a754906a94a36a931213061270,
    color 0x955764a443078239501795867a82639654226a19a810231631470,
    color 0x12657589045a2a741738469589a5741728a97468a630123023150,
    color 0x726aa98295046337891483769586a2751786a4659510124042130,
    color 0x7294438a91078158a79835a6944562654173a9256510213073280,
    color 0x138729542634709854aa458675469687539a92765601132032140,
    color 0x9aa627468203863758269a7457481317465745a94510512012380,
    color 0x1357426a579569847986043282a94246857345877601213031590,
    color 0x589aa274653832965071659483a972764837961a4610281031250,
    color 0x9468117603274a37579a4568a879535a821851a95620436031240,
    color 0x57496958164a21645027369aa952771489564a758a30213013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2308 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2308] treecertify704_2308 (by decide +kernel)

private def treecertify704_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6a532583a71590437094723694b3670649a588a7b721412062530, (packedPaletteRows 9 0xda001a2055082a821540898840c12060891042)) [(0x03b856993b7514a7446a8109649a327406a838b91921271076250, (packedPaletteRows 13 0x17a003a801d0816601522058882c420a208909098423c12220845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0b585b734791a7a578b139487a263495804ab89312291014270, exclude, exclude, color 0x01827543a654986956109a3743a1738054a4339921276067210, exclude, exclude, exclude, exclude, color 0x0489ab486136ba1536908b397a2780593434ba9721271087260, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x418708b29530b664a927a845b8a45a568707592a5631132032140, (packedPaletteRows 15 0x26801310178082a40350806804d22098883c40aa109305038243c109a0613014)) [(0x017828449735ab645845026a97b54a6508bb26a85631132032140, (packedPaletteRows 10 0x2f00455009a040d009e600d220988444242a1087048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4a625728958364804a6957924319a7829712a56031135032140, exclude, exclude, exclude, exclude, color 0x0a84b629564a8b79574069762b1087ab731a556821125032140, exclude, color 0x4870b938604746b38749a29a6b6817b0a573856121a23023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x71a305645789627906835ab29372a3460b73987a5641125023410, (packedPaletteRows 10 0x2f01034101a0454c02e211309088241411260613014)) [(0x8a2b378456906b402347b973862102b3678b71985641169023140, (packedPaletteRows 12 0x8c4055402a9015420aa0855022a8095402398014880e204f048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x314b7aa686477a39b8297ab6896437502498ab8021162023410, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x35099084a4872341795638b5126784652a08a6456021123a39410, (packedPaletteRows 13 0x178083c012d082e810f404a8a04c42262093102784254142a090f024)) [(0x49188b763710a7b03847a9b942520a91b85753a85621423032140, (packedPaletteRows 7 0x5e02268813402a91044421a120d084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x489990735a7510576a8356816340a89278a4956221437032410, exclude, exclude, reject 23, reject 23, exclude, exclude, color 0x4b58a765b56717946382817a8a3274b09b76860021126432510, exclude, exclude, reject 23, reject 23, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x413654a875262973089a7478a599a276185a97655601423023140,
    color 0x718604a43525a999038746a27383927608a8a6576451124023510,
    color 0x9136628aa54045707245983a987807a43967289664511a2032150,
    color 0x288535469304a749a7340a959a286a06975827a25611163023140,
    color 0x238535a46907a854970695289a745803974a92746411132023150,
    reject 23,
    reject 23,
    color 0x07a53a06957806682697a446359139784509a1425421132823160,
    color 0x238907a659a9487705612a9863734a57069a72465611432023410,
    color 0x746058450a39368820a459985741390684749127a621132732150,
    color 0x027a825794656538937a0437a68138067a5a81235641162032140,
    color 0x85544267611098347087925669a379760a453376a321312052480,
    color 0x17765299a6395a48528a054683947384679a24786401132032150,
    reject 23,
    reject 23,
    color 0x19755a33845487997386a4a62982367a9504a8676401124023510,
    color 0xa38601944057365279563879286648a51905a768981221303a420,
    color 0x1265a8a60349378208497579a869730286aa89255641135032140,
    color 0x670292578a64795305a4969386519356087a21735641182032140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2336 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2336] treecertify704_2336 (by decide +kernel)

private def treecertify704_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x914537672a852b8073189aa5826b8249a754b6976a10423053410, (packedPaletteRows 14 0x2780138081a400d10068115108b8821c40ae1097044882104050d820cc02)) [(0x62a5436986ab3181592a7bb7593034759a8847517b20431015420, (packedPaletteRows 18 0x2710038106c0436011b00454802a201502228049120b884541222084101486404b04298114c02))] [exclude, color 0x18a4b593735b360713589659877982562867156420641014230, reject 23, reject 23, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x435b2186997883176ab794510724b859a869756120543034210, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0xb67324982b389a36819036aba796b0627a9484565810421a12430, (packedPaletteRows 7 0x5e802f008f22028840c140e0903030)) [(0xa5372646941a95368b39187a742a30289a4764568610521072530, (packedPaletteRows 12 0xad005e042e820f4085a021cc0264417110b8485c142e0601014)), (0x2985b8316357635b4084193739b6874a95286456ab10421021530, (packedPaletteRows 11 0x16080b010f8049a2035081a441711078825c409e1081014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35676494628b490184b978b423a9387b627b595120231031640, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9355a683ba7643475963a7a64b0256786b915b8110423079140,
    color 0x75aab37844b156649753a293b515867096b17a5320124042130,
    color 0x3892846a55441963053798a78a91964781456a6120325012430,
    color 0x28a3217144a6587b0754ab245697b5a15b7a2a8130362061340,
    color 0x7843966944b13a57ba7989a781048ab6a28b756210312012430,
    color 0x785276546943744609815a938605786361837b8120321912740,
    color 0x59a3276b31468a83a4579a679125867072965b9410213013240,
    color 0x571a484689826126095178976405674832679b7130342925310,
    color 0x369a719a82a34884b7a3957a14168570b862796420213031240,
    color 0x7a35698940396a734a903713728161a92554625102524174630,
    color 0xa2b57995b03432a8b840a17546817ab93a96b79102453135240,
    color 0x957256a416732a4764b917a493409a6515284b6031231035270,
    color 0x9b94782417b4733701a955b82305346883591a51205213b2470,
    color 0x48a697552321982701496967a1046758b483678130352624310,
    color 0x14653487461983095871485726a9587298a7356230961012340],
    reject 23,
    reject 23,
    shareSome 0x26548434a5ba375092ab76a7b911b3679457692493106120124a0 (packedPaletteRows 14 0x1740058808a8035021e80513008890444422211110478815c108e0601014) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x30782ba9546468714951b3585293b7607649b94210134863210, exclude, exclude, color 0x74a23665418375987a20456a9b318765a268589014312572340, exclude, reject 23, color 0x2864256593760a6829557896195a384794a75a8710412012460, color 0x69b471a8a3755489b7678b29029b714a174aba9210426062180, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x20a4657459837b4368257a9821617486a5075398b910213631420 (packedPaletteRows 8 0xad0016082a6011220689034408e0a0b048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x9ba7644a85436b0371a6967435265a9b788978b120351051230, color 0x347876b9a6238976ba924a194b538670296b758140312021340, reject 23, reject 23, color 0x4963abb6437625083748794b01876359a8b2959120812312640, color 0x895378b62b742465978178ba79a18b50ab26556410612021340, color 0x07953a1178b6249b6759a67b8179b6306b32956423412012340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x628541639a93a72016387587591724a658954978a310423056410,
    color 0x312189a5694879aa7492857461209a374618537a5620368041320,
    color 0x3276684987a5296535139a84874a2059264874564a10321017630,
    color 0x27563478a9457124903a5768658a18269549438aa910213013270,
    reject 23,
    reject 23,
    color 0x8a362456927837692735a4543910167a95845986a710412012630,
    color 0x02891459417a84341987a6286a465a93820a35695637621021340,
    color 0x26859a444531275680157a5738903726a89a98717a10231936250,
    color 0x0449558972236a932a876581739a786154096548651a312021430,
    color 0x566a289927433897a8316a74a723805a782694567910521041530,
    color 0x76574268249a198472850a73351849318546a395a301312052970,
    reject 23,
    reject 23,
    color 0x5864723a394a3760a6571425796324867598614397105210123a0,
    share 0x396b865425a3294461759854b9792836b50b57187810321021340 (packedPaletteRows 0 0x0),
    color 0x2331592a78487a6059264389476a4681597675915610382042130,
    color 0x5714692a7221748a619845489a5046258376a8318530321076390]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2368 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2368] treecertify704_2368 (by decide +kernel)

private def treecertify704_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x93503862ba1a25847a05497175ba8647930a8426b712431013250, (packedPaletteRows 8 0x9c204e021b00874086a0214211a048d014)) [(0x0951836b57a42035a69a28b42b87987b9a3104567a12134048120, (packedPaletteRows 9 0xd8109a404d081a820d090a82454109a060d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5664847935213928975067928a37019b54456ab012136834120, exclude, exclude, exclude, exclude, color 0x0614a5a768054b952817a2687b43b286708627b3124310314a0, exclude, color 0x95061b33598753b7619046479203a56792276a6412431021540, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x046342a29a7589b7817903b6986b187b09aa3b625612483013240, (packedPaletteRows 9 0x158023a80250812820940828423c121e0843030)) [(0x3749837a45809524a0716945b984110376865b2a5621b35013240, (packedPaletteRows 14 0x2b10078087a403d081e810d40299804c482e2113104988154242a108d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x36048a48a05149a7936488967192b8607536956212713013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareSome 0x246375884790a2bb06a38775a610892a5611984a5631254014230 (packedPaletteRows 12 0xbc08160092820340239804c500e2407108b8484c141e0917014) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x3a60492988b95a04b85a648a59b3a5897562156121436013240, reject 23, exclude, color 0x742380b65674a4367858a75151a98260382a505102a13613240, color 0x3b618749a83b076352156b9725906874a875179102391526830, color 0x069a17b8042b73a58b12871ab254a780a487556315423023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x495138620ab9b378042579785a23720658ba57b86b12314041390, (packedPaletteRows 8 0x4c202600a6811540259800c42062091090)) [(0xa38690b454217a5937850bb763910576892258470b12364926130, (packedPaletteRows 11 0x36402b0815810ac0456012b0047420ba042424160903024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x8952663707144297048965a98353260b97114b78b651234013250, (packedPaletteRows 9 0x11880ac0446012a81074049a0154420a2055048)) [(0x14b97a56201578607ab89189ba634507896689475632351014320, (packedPaletteRows 14 0x2b10038024a4015101e84094104a044cc00a2811108a84214140a0907024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x23a3898280575460415a9767924a97061381569a7641325012340,
    color 0x906083a71a3287524879634a26419a56940714564a13528721530,
    color 0x249657a4a81850863091457aa7294026a7873a865631325012340,
    reject 23,
    reject 23,
    color 0x457973a3a651404208147689a620328765968759a612834023510,
    color 0x42609853567384a70548929a768583170962697aa311432025140,
    color 0x564a875489043a907236a893512218057497a4656012316921430,
    color 0x96536183a4907a5024158685791308765294a5866721234043a10,
    color 0x4360a753519083591a7529187869589a4723026a2612431087450,
    color 0x926394aa86145027587163944587638576a73a285601259013240,
    reject 23,
    reject 23,
    color 0x71328469423aa934257a86698511360857987a965605714014320,
    color 0x69423167a6405a40a29687975828037a564348a97812351051320,
    color 0xa298a7841372436351469a5691484652a90275966901583038210,
    color 0xa62a845970641790143a859857a278035a9892515634261013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2592 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2592] treecertify704_2592 (by decide +kernel)

private def treecertify704_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x259a2b783874769251a072b8843b26ba850344650510631431620 (packedPaletteRows 13 0x7840ba402d0416810d404791054502a2403110a884544086120f024) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x089ab9346805676a5381b74689ab42679036558121243943210, color 0x3214726b89536756801a2a8b2580a653474566701a431531420, exclude, color 0x4b691a56032a977094a3b97ba40875296116256231753031240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79a67b583045485320138497831961098ab296175624257031240, (packedPaletteRows 9 0xf880ba404d081a240d11068820c210e0887042)) [(0x04b1ba492837938a5397a80b6758480b9257529a5612513031240, (packedPaletteRows 10 0x2b1009500aa40250812820d40899100c422a108d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3407a7558a9729b59b3860a8ab3226b781546b9101325821730, exclude, exclude, exclude, color 0x0528617408736435b7469796131687504659bab923214051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x50625869a374376193758474b194789b6509b685b810123432610, (packedPaletteRows 12 0xac202e020aa001440a8a014420a2089084a82854122a0895042)) [(0xb652995276a337512087948a41b0957a463437a5a410162362510, (packedPaletteRows 10 0x2f100f840bc0846022f00978026a0414409e0901044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0xa450874ab629367627a8918b29a386497a0179539513241014320, (packedPaletteRows 12 0x6c08560092810b22008a014481a1207084b82844122e0897042)) [(0x065a3734b025861195ba678b15a46a857b03ab749724123023410, (packedPaletteRows 9 0x38108c0435401a900d4086a015448220905024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x08186199b47639735640ba845350b62829b7856324517031240, reject 23, reject 23, color 0x95057a3675734198256b34692b796340a724134102431612750, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x23b8647ab96ba7513075699583257946028a97150610321521430, (packedPaletteRows 6 0xe840d22088a0444822204f048)) [(0x3b85247539625a7140a5699a76b27946038a96140610231431250, (packedPaletteRows 10 0xf0117500ba105d042e809540269102c421e0a0f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 23, reject 23, exclude, color 0x5ba44271a38b87215b99b751349865702389a78010342524310, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5384929a326aa872176485096a8799105673a4650710134534120,
    color 0x1738a93508464968370914a26a872506978a21935624761021340,
    reject 23,
    reject 23,
    color 0x9256a2a50437375317968446819879245607564aa810123432510,
    color 0x14a095710648a757954a838637a3a819720937856522415031240,
    color 0x537964a9746a89387a56024128532015879289a60610316521340,
    color 0x075a32384929a8374608259186a863a10794a9876512614041320,
    color 0x58a8339626a96579a97024814a2717394108a4650410735153620,
    color 0x17976a82235989a344a91706354a8859623613875602451031240,
    reject 23,
    reject 23,
    color 0x4a975a7864933762978104862973802915a526180310534142570,
    color 0x1a598a13264296a69478a58754975619830387252603412051340,
    color 0x8259642478a8395470159269a41735a60183a9750510362126340,
    color 0x60418a3579475a69487603791a480657a21a39265621253031240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_2816 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 2816] treecertify704_2816 (by decide +kernel)

private def treecertify704_3074 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x217308a76984759a2564369107a931257894a5466801326421530,
    color 0x9652168479345056847780a29135680345796a980a12132732410,
    color 0x278a3951674028358979157a943658750a9245466a01321421830,
    color 0x6408903273948a3743592a0671a530a469157a765812512612430,
    color 0x367a670128829524850a17937943a2469a5784568a01321541630,
    color 0x0a68294a1487796834570691684a5935670a83565721321012340,
    color 0x37429865582a97a531036794a9784654790284562a01321641530,
    color 0x67a853197a295034987a349876127a4264a515464601329021530,
    color 0x638203a84a457873169964120556307856a43a495912172072810,
    color 0x23916347a882a7934789a345a4593657049284565701521021630,
    color 0x5a32469651098178a78a0234463878097a5363569712412032540,
    color 0x37582096757516a83a367419492a82a9684705469801321412530,
    color 0x638a0573457923894074198674a368692405398a5912251061270,
    color 0x27439679165832785594a8014a823836749a2a479801231014750,
    color 0xa136a95379208473938071562a98356847a294566701421521430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_3074 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 3074] treecertify704_3074 (by decide +kernel)

private def treecertify704_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 24,
    color 0x819703824507a9936a4a2617568a4357689a27686541352012340,
    color 0x36552708a2a948473079436598a65217368418a77610124392150,
    color 0x47a32968927028654904a751a587605a2966158a5613431013240,
    color 0x597639a482642a3453180597a9287476a8278a150610361521430,
    color 0x7989624605a7418a5a098543637493078968a5235612175032140,
    color 0x54932a82a7064187359639087a78259a758416459510326162430,
    color 0x787a2809a2054149367249687a54653798136a986810352152340,
    color 0x27aa5984150864827463265a37a191073586387a5694216031420,
    color 0x60547263278690473738a615a85972185695438a9a10423152470,
    color 0x9a823597a81414a764730968654898a6591316785602253013240,
    color 0xa8a94765053153692692048a27986356781468a97810234134520,
    color 0x2565739a74691534a6a41539a89654268709783a8301123042750,
    color 0x3058a274619483567907658419627a36091781955642325012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_3076 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 3076] treecertify704_3076 (by decide +kernel)

private def treecertify704_3104 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3508294275a54731870a46648a9a627985395a637901621312540,
    color 0xa0960385160537447a16955472a72598360839a79821421672340,
    color 0x46025a68573437629685a48a57613a94057752189801132432160,
    color 0xa6458107584097374097a1659a4682703956839a8612321521340,
    color 0x6852a76a39578047378092a519a56548163342899601412312470,
    reject 23,
    reject 23,
    color 0x6462983782963741470a35835a752a73469a74519501521012680,
    color 0x4930635680593745792836a578174819650692a71a21412072430,
    color 0x2a5345a9794248597584a2348a618693570627188601132073140,
    color 0x325947286a40473a3279565978118a64950946a88601312512430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_3104 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 3104] treecertify704_3104 (by decide +kernel)

private def treecertify704_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x67195604275936182a3567487a137946580a32890a10342524910,
    color 0x0851973620972636915874a4769329756801a3855648421021340,
    color 0x48653606782a983713478a95a29717a2958605460510324124630,
    color 0x39524a667810816274973a857a4561825a6a35975602413013240,
    reject 23,
    reject 23,
    color 0x539a2987324767367a15848a759263081599486a0510624142370,
    color 0x48634576267a3590721596659a193a045185278aa910342124360,
    color 0x293a4a243845973785239689365146597806a8945601612012430,
    color 0x7409794802876a3a5487921825a615a379039a685623514014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_3136 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 3136] treecertify704_3136 (by decide +kernel)

private def treecertify704_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x238544647a86a791397602975287a365948a94135001251631420,
    color 0x64880977053293a565681347345a727435980758a9126a1041260,
    color 0x98567a9426541a4237480596526183861923975aa801317027340,
    reject 23,
    reject 23,
    color 0x8786049a051735a46923a79368457a39840247533912612012560,
    color 0x258345048783a7692685a476419157a6490a73926a01312921380,
    color 0x26489416355398a3847502827497501684997a64a901213537620,
    color 0x31a6445248798a324a9605a695793705a68852766701312521340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_3200 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 3200] treecertify704_3200 (by decide +kernel)

private def treecertify704_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa87932977361463a8548a1093a9286825a9175640510524142630,
    color 0x8562719a946037946482953aa2458546a876a7857501213031620,
    reject 23,
    reject 23,
    color 0x406a83276987573276150493a457835a1698529a5a10432162840,
    color 0x9a8376582572a9413569788a39624687950497a85601321021430,
    color 0x36aa9473689527604576188675a28a15039498255710234134260,
    color 0x90378543a5273686081374391688567109aa47965612254041230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_3328 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 3328] treecertify704_3328 (by decide +kernel)

private def treecertify704_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0660391775a5420a7358839a17428469427598605469a1321821530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_6146 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 6146] treecertify704_6146 (by decide +kernel)

private def treecertify704_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x179a7368345564042859a824697893a79172a521a58650136023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_6148 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 6148] treecertify704_6148 (by decide +kernel)

private def treecertify704_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x42652653a89501937407682a5897a374a038693a876931412012450 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_6176 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 6176] treecertify704_6176 (by decide +kernel)

private def treecertify704_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_6208 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 6208] treecertify704_6208 (by decide +kernel)

private def treecertify704_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7567341a45028926452830697a389609a657848a974461312021530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_6272 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 6272] treecertify704_6272 (by decide +kernel)

private def treecertify704_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x61922779814055a38638a45292379a4793a610a6589850315417620 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_6400 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 6400] treecertify704_6400 (by decide +kernel)

private def treecertify704_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x19472a52306a8847657a4069198567206973a8a1835653421012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_6656 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 6656] treecertify704_6656 (by decide +kernel)

private def treecertify704_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5a43a83489065824972790a4679568063197a8a8792651132023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704_7168 : Classical.choose (branch_form_goal 0 3 [524, 530, 704, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 704, 7168] treecertify704_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify704 : Classical.choose (branch_form_goal 0 4 [524, 530, 704]) := by
  apply from_cover_form_goal 0 3 [524, 530, 704] [800, 1044, 1060, 1090, 1092, 1156, 1282, 1284, 1312, 1344, 2068, 2084, 2114, 2116, 2180, 2306, 2308, 2336, 2368, 2592, 2816, 3074, 3076, 3104, 3136, 3200, 3328, 6146, 6148, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 24, 0, 0, 24, 24, 0, 24, 0, 0, 24, 24, 0, 0, 0, 0, 24, 0, 0, 24, 24, 0, 24, 0, 0, 24, 24, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 530, 704] [800, 1044, 1060, 1090, 1092, 1156, 1282, 1284, 1312, 1344, 2068, 2084, 2114, 2116, 2180, 2306, 2308, 2336, 2368, 2592, 2816, 3074, 3076, 3104, 3136, 3200, 3328, 6146, 6148, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 800])).mp certify704_800 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 1044])).mp certify704_1044 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 1060])).mp certify704_1060 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 1090])).mp certify704_1090 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 1092])).mp certify704_1092 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 1156])).mp certify704_1156 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 1282])).mp certify704_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 1284])).mp certify704_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 1312])).mp certify704_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 1344])).mp certify704_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2068])).mp certify704_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2084])).mp certify704_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2114])).mp certify704_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2116])).mp certify704_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2180])).mp certify704_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2306])).mp certify704_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2308])).mp certify704_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2336])).mp certify704_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2368])).mp certify704_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2592])).mp certify704_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 2816])).mp certify704_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 3074])).mp certify704_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 3076])).mp certify704_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 3104])).mp certify704_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 3136])).mp certify704_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 3200])).mp certify704_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 3328])).mp certify704_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 6146])).mp certify704_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 6148])).mp certify704_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 6176])).mp certify704_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 6208])).mp certify704_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 6272])).mp certify704_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 6400])).mp certify704_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 6656])).mp certify704_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 704, 7168])).mp certify704_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [704])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 704])).mp certify704 ht
