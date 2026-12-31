import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1096_1156 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 13,
    reject 13,
    reject 21,
    shareMany (0x094378926254635b12783a6475b874a076b759b85613125014320, (packedPaletteRows 23 0x6102f01115009a104d04064407202888844411a18150906821540c060496c20b5104a5025241290894825a30290894824)) [(0x02937a85695483061278346985742ba79606894a5613125014320, (packedPaletteRows 24 0xbc02554012821530019101c80aa2415110a8845c41220883024480a5b40258416b0075405a882d281692084844241151814824)), (0x024378956b5473ba12683974856824a097bab9755613125014320, (packedPaletteRows 23 0x5e200308115009a085500ae50032203901445022209110278604c2426060302496803aa02d441694094904a42292094824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b83203946a58b749748aa1273758459624a76185602361012430, (packedPaletteRows 18 0x70417500ba105d042e80472809910045022181104498184b401d8412a8095015a50291816842)) [(0x3924b07b57a8854b147366532a21ab975a91726b5604316012430, (packedPaletteRows 22 0xf10118409a1035042a804920208a0342422089104218124340218410c0285405a882540509207484424095180a842)), (0x19842736bb45058767b3a372698a9a548291746b5602316012430, (packedPaletteRows 15 0x5e20070403808491004501e210f104b8601c242a0896c2086015ac025404a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2843137479808a4a7596925a35684958a952865101372021430, exclude, exclude, color 0x1a33298457b0a348495bba378a478a9b4a51865202591012430, color 0x054363a44179a7596287095789a604279a54365123215023410, exclude, exclude, exclude, exclude, color 0x03b167587940a2386a8a5177aba175176285b65424238021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x315b620348a542a99b7878a9b5ab7057659726b36712613013240, (packedPaletteRows 22 0xf10098409a100d00ae60112809910144812180f09008222c10820288c10960122c0195012a0204a002442d2108890)) [(0x8a92576084a1134863a994b258b2a05763b8916a5012503632140, (packedPaletteRows 22 0x1f20118087a803cc012500520278903c441e210f10298484c050e0248c1076013aa015404c908b48152301d1216842)), (0x8602446987b93516587ab937849ab05761376285a712403532140, (packedPaletteRows 15 0x168023010d420ba080d00864041104b8185c052e0240d004540324209204a8c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53094b7a6876b7a644380951a90576b9123a7a7212413513240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9183a24077b487bab798465852960a957a5986120612401512340, (packedPaletteRows 20 0x3d004e202e841540229801ca00e4407202682234092a0246d0036015aa00d280690434811a300d0886842)) [(0x318a4670b7a34935b7895429254908756823951b0612601512340, (packedPaletteRows 20 0x3c025d081a600f280a91054809a240d10248603c2422085702488093ac0115004a0274843a40a91816844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4293708285b73a6b4a55a67a87a872627831406113504142350, color 0x4a28570329b3845957b7b94a10a742b37129a06513109412350, color 0x940137a4849659aa376577683a0794527834608212105652310, exclude, color 0x860394862a85149725734a71720a86135a72806913405153240, exclude, exclude, exclude, exclude, exclude, color 0x371a620884545797b9347b950691859817a3650213802612340, exclude, color 0x5247399461b47398b24a8a97602857781b65906813601512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69a720874356564136ab2b137484ab0578aab8254712301512630, (packedPaletteRows 19 0x4f001b00815009a104d0426804728079103c80ae0890d0095804aa00d441292084884a42252092890)) [(0x024a378a997664a157423a8059b264950a189b375613528013420, (packedPaletteRows 19 0x5e0206840f300191054809e280f10878824c301a0896d00b6105b041d500aa2084905a442d2096890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x703821867a665429714649a95aa40782b893740311203523160, exclude, color 0x40793082598ba1784a33157a2a5b8a591b6542b122304145830, exclude, exclude, color 0x4138982365aa972a8747a8192730a8957645356014521013420, color 0x0962783443a70592834859a5a6a29860859a265111463023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2743b09a443695a81523b83697a5b176a6a152b45602619014230, (packedPaletteRows 21 0xfc008a105d041e8051220889004442e1213042b81844092e0292d0086083aa02d440ea0294904244252050890)) [(0x0187283764a8a096735491526b395b9802594a185642631012430, (packedPaletteRows 16 0x1a103ca01e405114088845c4126060d024b6805b00ad6014a80b5015a422d2054890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75462869b3a9a737b047389a95146585427b66b102318018230, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x26893750446aa9158019356ba98627372819a46103521a23850, color 0x09479a68385a59257438320a9617596425a4746171362021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x804a7635898a2376451239879a4057a28957660161302521430, exclude, exclude, exclude, color 0x0a374859a9ab1b74383102a785a75b4251b7965214352012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b0340697462a1512584928a73567ab95a98537b8b13402123640, (packedPaletteRows 15 0x5d402e8415402a90104411a088504218123340218050a209501325019240c902)) [(0x06937a604457286b4589523a18595ba7823861598a13402123640, (packedPaletteRows 18 0x2f0401804aa8035082a601722078a054422a204f0c098223c10ae0616c0275803a8099240c904)), (0x2506a97624573a6a6894ba8389b15087438741920412403132760, (packedPaletteRows 20 0x2c042d4016840b4103a014c4426208f0c018225c0c060497014b8095b082d804eb00b5104280ad210a904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3924807a2656499670a95a767a2036843957265114135032410, exclude, exclude, exclude, color 0x43b550a96375926b1b9238a407815619546baa6214203134520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07853350446862947a942156b681a978ba2987436b13502123750, (packedPaletteRows 14 0x1f8001804aa012c882a40471089848541086049501286083a8815240e902)) [(0x70324904746a5365821a985459668ab1782a5193b512803137240, (packedPaletteRows 20 0x7e003e021f005330098904c411a088d014b68033082d8216c02b5805a882d4056920b4885a42012096902)), (0x7083490b7465a2958312a854ab6ba5917837512b6513402127340, (packedPaletteRows 17 0xf8089a80150826601311098844c40ae0891042b812330809820cc0245804a88192100904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x46a9709284761a32134a558a05684732465a9a9132703572610, exclude, exclude, color 0x5479a09336836426281577a814789a98a657406213205145320, exclude, exclude, color 0x034834698a789a7617095627a950262587a9356114523023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa24390847bab75453a69826397156967a454982a6011302521430, (packedPaletteRows 13 0x11810ac0405400a8407280b8a00441221213044b821440c220296a80)) [(0x0ab893855a325484297693207a167789a54b6a986411362021530, (packedPaletteRows 15 0x6100300955004a1024882e404712098483c110a0857012b6105b0425500ea20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0157675649498a536848240577386019a82739a212314032650, color 0x4a273096ba86a527b859786156087ba595b7250311302621430, exclude, exclude, exclude, exclude, exclude, color 0xa0988849469762b472375a915697485674b2850311302621430, color 0x5ba49056371268368b787639249808b79165470214302124530, color 0x2934b70468875a98b7339721567a8b655492860011362521430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4513717b8b695a723984628547ba676b9a9623b10603201421350, (packedPaletteRows 15 0x46201308098084c012d082a805520298a044301a0605024a809430421440ea02)) [(0x2973613858bb34684a9b012735796486bab6752965015a2021430, (packedPaletteRows 13 0x5820ac014d4022840330059401c88062103102881823082d8048a20))] [exclude, exclude, color 0x1896478a935852a7327514874aba49381294a06503201421350, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3b997746a5059474526269b81b4697284a17316501213023450, color 0x257838a419085a9a4709253ab9397a9a42b7865142315032410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b1638a52909487a18987aba75915681542a965204652012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a39a396b736578195782870564824a39748253a5616215024310, (packedPaletteRows 17 0x178800c2006012aa00342099404c80ae18170906821140c2d8416c10460152a0294408a02)) [(0x2b965a439a708733429810a95747309b8873a5b25611542021340, (packedPaletteRows 16 0xbe0016102ea0174108a0134c01a500d220690154502a241510418093b00ad500aa20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3652639928408784975a73251879657915468a7014213063420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9306a897a8b534726895145371b0568474b61a98b421203531620, (packedPaletteRows 17 0x138807c044e010e805130069401488124051108088254302a120b04276103b00a15014a20)) [(0x9721330a4b7245aba657ab6386905684757a84b26011302421530, (packedPaletteRows 19 0x4f002740138809c204e082301138049c012d00ae4403202b8904442121217024a80a13080d5010a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x79449a15ab24ab635139263b05784681ba467b8301752021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0799436bab1879642813807bb58287b9662375495614123023410, (packedPaletteRows 12 0xac40061003008f42099403480a2181509088215304298054a02)) [(0x093843b7a517a06475195a3bb26275b60682a9475614123023410, (packedPaletteRows 14 0x2f01134206a0144c022501122069011c409e180502468091b00ad5016a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4a59238831892741086a96977a926537964a256014173023410, exclude, exclude, exclude, exclude, exclude, color 0x0b843799a6790149b8637a2827b86063874b956114623023410, exclude, color 0x086a294117ba398231a87ab77968a082a493656412693032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34b8a98169b2a72365102389a8b056847b154a965641652021430, (packedPaletteRows 21 0x7a003c403e080f01135007a104cc01e441120278904c4202208104428215c04ad8416c1076013aa029440ea02)) [(0xa53864a53b495276a37241a561b0578461427968b801732021930, (packedPaletteRows 16 0xac0456012b004b402898044a022440320248844c301e1213044080a4b08195012a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x762b40a73489a65897a3a38192159065847298745811302421630 (packedPaletteRows 17 0xf8807c0435081a805730039405c88122809108a8484c110a0855014a80903402d8416c10) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x07612853594a927958a43869875608478a459a3211603461520, exclude, color 0x4870aa5bb3479a7281239858910758463b7a45b211503431720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x873a620b5b6ba5436429a18514a05867446529839012903432610, (packedPaletteRows 9 0xfc008c043d401e820f40259405480ae0897042)) [(0x509b27586858614374942a751a94307687283691a011302432650, (packedPaletteRows 11 0x2e1017011730069403c80a61207030980a5b402d8216c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x45310b88bab9244938a157a902786458923aba7213105453210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x058912684345673b69279a51a57b6075469754838b12103432610, (packedPaletteRows 10 0x3801580879105c412e089701428091b08218214c02)) [(0x257b06b2435461487a73a15b8a5a08764693a7829812103432610, (packedPaletteRows 9 0x58080a802d0816804d2027848541119a012c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8950847a9614b57623158ab609b46736ab58957212108632410, exclude, color 0x5b7145943075972369861a636208572895b6383013124624510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x16049858635b423476873129a9774068aba714860621203531420 (packedPaletteRows 16 0x1c045e00a6a017402b9014c502a211310498812c241e0887042b8095b082d8214c02) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, color 0x3b9078545947724838b39165a49857479b82560211302521430, color 0x75b27a488047b5a43609759b0a9b35324951868112324039170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x358a4867764025aab432647085951b0a4132b38917123160b6250 (packedPaletteRows 12 0x3c404e022a84112202901244212204f0c0b822540c2e028d012) [exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, color 0x01a32565b774a3987347095a3b8970a14985a65214982012430, exclude, color 0x5262349a8465375841367896b9708965ab572b8012301712430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0ba834a7236679a4a39b1076916758019897421a5624832012430 (packedPaletteRows 6 0x2e8047108682234109e0491012) [exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3a8b26989b04a553423695b84a0b75614257896102316512430, color 0x09748791a154482a627518a95208793642a9865136763023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa52998644570726b8734708976b1034a66243a858312315015290 (packedPaletteRows 13 0x15a00ac4056102b02158085a8014881a405314098841c240e0617024) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x257948935175aa17b33b8246b4905684768b27418a02301412530 (packedPaletteRows 14 0xb010d8025a102d009e5015220690154482e21130c098483410aa0615024) [reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x7a54820635228179628563871aa7940a579573640916403143520,
    color 0x98763248a49470681635532a791a7984629146586505312012430,
    share 0x377980426a4a361248a9529a83548796195a81460615203135420 (packedPaletteRows 0 0x0),
    color 0x0a37596a7342846924832795a6845076884791566011302521430,
    color 0x54329a0667a785965383721429705817646871a9a012304142530,
    color 0x38a987419a403527361023897390658472158a966541652021430,
    color 0x582a72096361567a45859643a9840a79193674820412403132750,
    color 0x8a484395a03947695139602a6455068471729854a121712072830,
    color 0x687408954896a2a47317293551aa0579642791580631302521430,
    color 0x9372862758a04a124510736968909a765359746a5643521013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_1156 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 1156]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 1156] treecertify1096_1156 (by decide +kernel)

private def treecertify1096_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6b05408372389361158742a763379896147b5465ab12402152830, (packedPaletteRows 21 0xd8206c043d202e82011049860441126084ac20060252c0295014a2084a05248292114904a4604a21290892824)) [(0x0a5329342a481b675867a7b86464186701ab2465b712805152a30, (packedPaletteRows 24 0xe004e4026600728039104c5026240f11098844c4112084b03096404b08258092a8095101a500d240690894604a21250892824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x15b8623a9a233085b5946a963a8b46517845669021412042530, color 0x80241349796a5681376a94782a76085476b726a151302524130, exclude, exclude, exclude, color 0x0988473a5a9270831274649355a8975460456a6121312029730, color 0x6302a7b3798589683576754a989580b326b9a04121201621370, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a25546495778038a419072a3b7810972a5b59b213143012540, exclude, exclude, exclude, color 0x59ab763836418423ab296a89592a41a98246520012305156430, exclude, color 0x5b8a07612ab93a784528b37643705468ba456a6312102782530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a78b094648395872356b36518b877b65a9425675601321021430, (packedPaletteRows 19 0x57002a9005420aa084480822807110986024108a0488c8076104ac0295014a20a5011a482521088c0)) [(0x1938478b678a05432b53a3a518ba3a26584425765601621021430, (packedPaletteRows 25 0x13c009a404d08268213404798034a022404114078903c441e210f104a8223b202d8412b0045404a8825405294094904242251812842)), (0x12967054743b8b3593ba63a715b89a5b692425765601621021430, (packedPaletteRows 15 0x3d20264401140a88244301e109104448214c0c119006a20a4a02a42111814842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x856a96572460487b73248b94b9372b6a93b572a101231031640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91a37854a26b4037736926903ab37076485589a46b12512012830, (packedPaletteRows 12 0x9c402610270111300a9402c80a22417108a8423c0c11600ea02)) [(0x520177399b564251a7b4346b79b6a0864756a5928911302426130, (packedPaletteRows 20 0x5c044d200a8415220788404410e121308448211c0c2d9006b0085403a80a1281091084844230211210842)), (0x736188462a83b03664b952a073937075486ab7914912142012830, (packedPaletteRows 18 0x1f080b8105a085480ae2811120b8602c242e089504258182c0495900aa805501224215180a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x561786032964a95938a2485a9308546774981b8012132412630, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x217645773858906468a04255a4056478b8a56a6312312012730, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a8924a6234780539581589a6a3b58609b14256416132012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51ab72959276a374893476b548a3026b9746491a0613501412350, (packedPaletteRows 24 0xbd0045080a6011220b90144480a2205108a8604c240e1095044682144091e0254c80060212a01d405090804821a302d1096842)) [(0x780933a4b267596447892458a4818309756651870612102512340, (packedPaletteRows 20 0x7c805e201f0117480b94034808e280712058605c242e1096c04a5801aa00d4054940b48452412d0892842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x51ab29537287389683749b598407b498849b206213501412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7815a3b92635974b76525484a60978466493706312102412350, color 0x36740725a43a5696795464b910982735921b7b9213106512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05b72894347560b96183189627a3525678940465b712831012430, (packedPaletteRows 20 0xac041d20168413220790154421a1808c80a6105304298092b00a540528829241491094845241291214884)) [(0x50823a043678b79845731736299a87291486a4656912605152430, (packedPaletteRows 22 0x28095300a8a054482621070c018485c11060616c80461043042d8096b00b5405a882d2416910b48402412d1216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x231684693640b2b95a35480a28ba075846a199a152432086130, exclude, exclude, color 0x470376b256a574b395aa259b66958a76438641a012302432750, exclude, color 0x1a6285a3a7b675b7432b5265464293605796a790312410413b0, exclude, exclude, exclude, exclude, color 0x78b301985684b42572a35b135640a365875a8a61241027234b0, exclude, exclude, color 0x6a2039897345a2a367185198241590842745674012736168a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1289a043834769a37a85a53719b9879a548425765601521021430, (packedPaletteRows 21 0x178082a10150126500920268a004442e210d0c048215404ad900ec20b60822c02d5016a20a5015a482d2216890)) [(0x12894073736864a3a47bb53a18ab88a5427425765601521021430, (packedPaletteRows 20 0x9d003d202e821330099404c8826404d14008885c242e029701296404b08258214a2094904a441d210a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x98bb738647aa9b7263b032a9861497462a98746101342021530, exclude, exclude, color 0x14398643971798a75682067598a386215276865041235021430, exclude, exclude, color 0x7015907847a286a53a6452b9b448617363417b2152302634190, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8ab3a0349485687b46972795a3156709456496a86011302521430, (packedPaletteRows 19 0x47002304058108c0455080a820f40439405c882e240b0c05821140c2e048501226103b04296014a20)) [(0x670438b935b295695287124386ba4086745547b9a811302621730, (packedPaletteRows 17 0xfc006c0436009e901342049402c80a2281110808821410a60486a2075013a482d2214908)), (0x9176b347734b50683b512068a7a8908674556a844a12432052130, (packedPaletteRows 15 0x4f002740138409c10160427004d220b8a01c422e1805090b8225c10ad6016a02))] [exclude, exclude, exclude, color 0x294533668b491658279b8438b9067845b5762a8011312057630, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x028438413a7b576127869605a957a594038675845613126024310, (packedPaletteRows 19 0x5e10268205404b8a044420e1817044b8214c0c1e0293012b6105b012d6016a20b5015a48112114904)) [(0x0849a1b4476375a62b372a94b8a7326b095a952756139b1021340, (packedPaletteRows 13 0x19008a40350822821140499401c301a060ac2025102a80952810908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0728b45459389b6583b2904a983b80759712856113472021340, exclude, color 0x982b75a6a9a3173a18956187209638745b69776013625025310, color 0x9788307b19478a49b3a686a401657934a51b75b122302432180, exclude, color 0x092374948a37a969a782504a818a16703952a56113482021340, color 0x4b3760a79b98b52830485897352980b72a87656115124024310, exclude, color 0x063949477583127868a954a7a720893628a6756315125024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07aab62426580b321a3457a697b1945ba704536b5611326034120, (packedPaletteRows 18 0x1e9017420a901445026211104488211c05218410c10860242c0214410a0284904244092110904)) [(0x0b987a4943a7b6821515a36923132709a4b9a5475616526023410, (packedPaletteRows 17 0x17c000c0825202e8403410898024a022404f140a8905442260850c2045803a882d4050920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x02337a1a78801485969135ab28893ab095a4856416526023410, exclude, color 0x039ba349b257a281667844b815a0769b6874974211203653120, exclude, exclude, exclude, color 0x8a950137593a4694638125a4608549379384527122102468910, exclude, exclude, color 0x0867a3487996146274290387ab58a0963982a56211453023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8563b27a9424596913a602738517b7813b463879ba01215058620, (packedPaletteRows 18 0x130811808aa404d080e5013220690124500a24150c0a8483c2112084f02446404aa0114408a02)) [(0x289714934abba69935ab0b6a12a531b8549682455601236021430, (packedPaletteRows 14 0x1f40074808a10450412600f28079103c80ae0848c8036103b04115010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x80a9175294756137564234561b67a49846589a9102302832710, color 0x28398aa45606935a97872964563a87146918a71104152024350, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a953463b88b79596b804852371ba4764675aa8102312012930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x15845078b62638597384307546b24967018796b2a621413032950, (packedPaletteRows 15 0xe2016840540499102480a6240f04238095320298414c10a60252a0154412a02)) [(0x190a608286b397463a1484357b54576a192b72567b21803432180, (packedPaletteRows 12 0xad000e200a9013410a98054808220870428818530801808ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x27540614a55678a3174a628938457069873a569012312832b10, exclude, color 0x12634597b6b183a74b9768176037489a4a873a8021921036420, exclude, exclude, color 0x058b973686477492832765162103496845639a91a1205325470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37b640829a79853b182319544565037849aa73188a24201517320, (packedPaletteRows 14 0x1b4003410694034881a4053140b8904c10ae060b02466400b08018088a80)) [(0x1943875652bba2387b2327144260368745bab4755601561041320, (packedPaletteRows 16 0x9e004d202284134109a023cc00e405714078840411220615012360242a01d4410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x869360752a415864792486957a490157a63b3197a712302532180, (packedPaletteRows 17 0x11a008c4046022f004942039105c80a620830c0b82124092e0256c80460803012d500ca02)) [(0x24ab30796527581a756815b457484067239396471012301836250, (packedPaletteRows 16 0xbd0025201a8217300994054882e40530c08842540c22048701266405304298092a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2a39675412ba68535768a1748945762078a39ba012513039210, exclude, exclude, exclude, exclude, color 0x985206349a657125873658a8a4087462a718446113203723150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39a7b491258a98172a27486bb960865b19a64a795601234034120, (packedPaletteRows 18 0xf80078203c041e010f005142079800ca01a4045110b88454301a08410145640430105440aa02)) [(0x1ab35748479039a286689317b38278a6540426755691621021430, (packedPaletteRows 14 0x2a901541079801c881e21110c048214c09119016c20b6085b0115500aa20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x26a93773928b9a1860184675897586291469b65402731014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x598a0b93168234776235143798873607a4892465b921501421630, (packedPaletteRows 10 0x17100b804a9403c8822210d104a6405308298200c04)) [(0x0b6a835613834a727a6b1874935b77a0648524659521201421630, (packedPaletteRows 10 0x32017480ba085d012a501112088844b08218212c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2a841ab835a9863a771594b47b0b78342a98260531201421350, exclude, exclude, color 0x25831696477a0872850643948704792638b9769132315054210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x93860351593ba4787a7168a3a7920a74859427655641521021430 (packedPaletteRows 14 0x2708138022a0234c01a500114008885c302e0897042281243202d8216c04) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x9471092b853249478831aa6505964837874a9ba512102375410, color 0x08a8375938152753279b694b7690184567b984b211603563120, color 0x24385b980a7275140795391a5360b928b895aa7162317034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4a271098996743b6482853715360985ba766a589b714102325410 (packedPaletteRows 12 0x5c0426012a9015420aa0805011a40450303812140489840ac10) [color 0x3a64097327349864a029863195869051b586756411852021430, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x7984375076192a68361452a842a35870a634965015126423710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x05648284a7a0667354397a12b1314863ba0a53469321287071520 (packedPaletteRows 10 0x2f010b4805a02348822241110878215b202d8412c10) [color 0x28a3483610b963a1907962579a905648b59a156142532012430, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, color 0x5a407b3937b8218a3452998aa30945b88931a60124201514320, color 0x25a87648970a86b307a59b9404692b786198b4a132341012630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18b8935795340aba536437a0182a807a529627855641921021430, (packedPaletteRows 9 0x17a007a404cc02a44172029890243012084d012)) [(0x2b1873a3956a08465a940795218a990a5b64159a5642132012430, (packedPaletteRows 9 0x74806a105d041e600920278a034481e210f104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x567480227bab3a512ab3a7654963a0b47689831b0614201514320, (packedPaletteRows 16 0x5c805e1017010b8045c011d0122600f2207901445022241110828481c21260853012)) [(0x197430a6a48a983857340619b27486950a72764a5631521021430, (packedPaletteRows 7 0x5e0226901142079401c421a1811030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x05946382b47ba093a9176438a27487ba52075b198912321017530 (packedPaletteRows 10 0x1b200b48069801c881a280d12068843441120889024) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2483a05b96487789149a8123156360b59a7597a60712302a32410 (packedPaletteRows 11 0x3d0812809128089013c4826221510868605c2416084b012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x074a70326356317398758259a195a54981a67654a812402142630,
    color 0x7598a346941826a47a353120761a867548a24a985601352021430,
    color 0x4953a072a566587746898271955970681a338a960612302132450,
    color 0x788790a35490a36a326435786984267a850245765611521021430,
    color 0x385670382a99786674294175439059614386a413a412502152670,
    color 0x2a9365a813789a761338794579414875a20425765601526024130,
    color 0x374306a672875548237528416a989013a769263aa015405126340,
    color 0x59128936a48a77a496368912a75217459808476a6501256021430,
    color 0x89307437a9745a82450256137a96548907a249a75611382021430,
    color 0x83602253a59a897863726541a484a0763583891a0614201514320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_1282 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 1282] treecertify1096_1282 (by decide +kernel)

private def treecertify1096_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x94335ab6249787061278306985ba878396a6894a5615124014320, (packedPaletteRows 15 0x4e082701054804a0854c0064407202a8900c09020284c20b5802aa0012804920)) [(0x7a33580424b76b951268394765b8209837b479685615126014320, (packedPaletteRows 29 0x15c007c203e020a90154209a0855008e5003220390144442e211309008224c0c06048101436401308296014a80a5100250292414908a4602221290892824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b8ab5236358a67147683a7b2859762ba865447210301215630, exclude, color 0x0758938bb341207931626b587a477b804276856214631014230, exclude, color 0x0198428bb2675a2539740569a46540794856956313621014320, color 0x074b9b2632a5167a56433ba919a426189756447120305152630, exclude, exclude, exclude, color 0x4a88a0329b77a32618047659521340787354b56615126014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86a23346ab78017415849b186379a4567974b58a5602351012430, (packedPaletteRows 20 0x2d0046021a84174106a0114a00a4041140b88854302a1093042b8184c04ad900ac2035403a80ad1802842)) [(0x3a4490752876b5941a538793a661a89a4921a4785602317012430, (packedPaletteRows 23 0x1e202f080528008a034422e180509088225c109e060302486405b082d8056b0085404a8809404e920b4845a4095180a842)), (0x13827b48954b0b976a94785321a36764542615875602169012430, (packedPaletteRows 18 0x2710074803a1004502e2417110a8845c40a2121103086404308155014a2094a05248151816842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x741689a24670539354937866ab3167528b61ab8102745052140, exclude, color 0x29a504859375673614a87255496748192368406813102412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2186307539a4a495b5a880732975a980a4a982755614312012430, (packedPaletteRows 22 0xb80174201a0134c01a500d22069015c482e0616c80b6085b009d6012a80b5015a502d2216908b4815a302d1216842)) [(0x368497482a4707b58963902a35b56a847127b9a85615312012430, (packedPaletteRows 21 0x7a00bc0435201a82034024910248082280f12078844c24020893014a6405b04255016a02b4a00244092056890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x657280347936564a4583167ab8abb17848a524012a203123560, exclude, color 0x0a587941b853271794a48729b5a665193b58ab6210403235140, exclude, color 0x8679375a6b74942b33042591ab5476b91465802210312516730, color 0x25796374a35a851782b0468b131686b7b486260150234124530, exclude, color 0x063748a37288946a853ab56b564a071276b5856215132012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2897550a3758639a4a369742b481a4798a8217460613102412350, (packedPaletteRows 23 0x16402f011142079102c5016240b1105884343026120d04498094b20258056b00b5405a80ad2816902b4605a212d0886842)) [(0x25a85409682ba7533b7a7925b4719784b9371b4a0613102412350, (packedPaletteRows 20 0xbc0416009a900b420898034a00e4411202488834301a120d084a8224c10a19016a8035015a40a51092844))] [exclude, exclude, exclude, exclude, exclude, color 0x0236738a84b8a76b73a4b0791b308a748ab3556215124014320, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x51928076385843a47a87a929743a47982391406a12501412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a68a028723348676a5479592629478a374a806113501412350, color 0x4a7b0293574175889a346a979023755618a9768218401512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x497382a7b26a5647916b15a392ab46357a883b960610201513720, (packedPaletteRows 20 0x4e0026801304098104c025d2022804530039402c502220570c0b8485c211d9010b0025404288152206884)) [(0x02348879658a904147623a157972aa93850b67385614521013420, (packedPaletteRows 23 0x15202e8049202889044422e204d0c0684834212a0895024b8095b202d8414c10b5802aa0214416920b4885a422d1212884)), (0x04a89154368a5647852a6237519b824176aab638b710203123450, (packedPaletteRows 12 0x3c4025081a820940279100c42199006c1055804aa025440a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0236897458a806147b2a175b28a73b607635856314521013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3719b02787b34852468bb58629a93167368345b75604215013420, (packedPaletteRows 25 0x1580899804ca00a440d2020888544212181108468210c092e0294c8016102b04058044b00a5405288294054920a4884a42292054890)) [(0x1274983b92bab76ab652058639789358b643859a5604526013420, (packedPaletteRows 23 0xf000740038201c080e02070053480aa1024a0124411140a8900444261097042a8123b201d840ec1076011ac0295006908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8399741847650b238190475a2603787b2538665165124024310, exclude, color 0x5a92b344a56071b43a8826591316982b8b94a60160235125430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04634275768a5996b18287943356725b92a35ba110204537160, color 0x47926042a460a7398575986738a54081a754256182631012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21bb76533785a4b782ab83a16494aa867495182b0610302421530, (packedPaletteRows 15 0x160422820d30068a03c481a210d10258602c11218412c0255803a80952412902)) [(0x2755a348a89891b18365906742b3665b84792b610610234124530, (packedPaletteRows 19 0x5e021e900f4204a012ca0164053110a8605424220853030980a5b04158054b00a5103a80a52816902))] [exclude, color 0x3755a19692b465982352714a684ab8a9b178306210306431520, color 0x087781639a425669a389142a4757462a61487b6310302421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b4926a486a84b3653528a48ab637151a23699b120105312640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0389315a6577903a291b4a95b478796302a743585614125024310, (packedPaletteRows 12 0xbc0435200a804d2809901442122089102426105b00ad4056920)) [(0x36715a04487786bb238104759b82430788a2b3565615126024310, (packedPaletteRows 22 0xf40078409c0435201a8415300a8a054482a221310878215c0c2e0492c2076014ac0254412a0294a04a482d2112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0675a428543b348217a6998a156874a63791889210403136520, color 0x251a79348535a78b3249687b8774a852a78b460130201421530, exclude, exclude, exclude, exclude, exclude, color 0x783a94bab9b5032a804752ba307ab8492537656115124024310, exclude, exclude, exclude, color 0x87320496979a157315a5b15ba03729295b73a56416264024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082ab6a4b457814a75371b68231487ab0956374a5613526023410, (packedPaletteRows 22 0x320138028a404500aa5003220990134501a241310238484c10a60244c2076081300a56012a20b5014a48252212908)) [(0x0231768986a9aa475b391078b277a9025458637a5614523023410, (packedPaletteRows 22 0x2f01154202a010cc0225003220490134501a240d11068841c2422108904296085b00a16008a20b5015a4821210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a3764897a897291a506823149805aa82574956113526023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71592855386b937643873a6412486ab945727b690610201421530, (packedPaletteRows 12 0x7d003e0226601322088a04444161815084a8223409298206a80)) [(0x4782aa937a569b85296380641b136956a12b48590610234124530, (packedPaletteRows 17 0x98803a402d081e820f40229012c4822221510898423410a20611014b64043081d5014a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x284a4687795437a82a01b26b5a63a845534a806110237531420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81523b664780b39398a5a0675249a386b72349585614215024310, (packedPaletteRows 19 0x3e00869003420aa085cc01e4041140b89054442e204d0c0a84804111e0853014a8093b2025840ea20)) [(0x0a72485b3199b781567b69b048438709272389655614216024310, (packedPaletteRows 18 0x2b8015480aa1055042a8057280291034441a121708438221c091e024ac2076081aa0294408a02))] [exclude, exclude, exclude, color 0x04758134685642687431359729271958b9786a9120306251430, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa723921b198075613a588ba7456547896684b7359603142042310, (packedPaletteRows 18 0x2b4017880ac2056022b00958028a0835008e500d20228815c3016108104418181320098052a02)) [(0x167b97532ba038794532a18b2564a5b878ba71595603421041320, (packedPaletteRows 18 0x710118026a4035081a820d402b98044809e240f1080822540c26048901426403b08255008a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3927a5291643a173b04754b76057485764a91b5163521046320, exclude, color 0x24a7799683684792a59a8356804a67a47583603115102625410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09b7439a7318a4942b1385bab28294b80684ab79561a123023410, (packedPaletteRows 14 0x308134206a013cc01e440d202388144301a084d01256402b0095500aa02)) [(0x087657a143742baa6b23b0689a638b64ab9534875619192023410, (packedPaletteRows 16 0xc2006012f0051480aa10150406500d20278a03c42061205030280923202d8208a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5728a19218336a49524815979ba074586635487ab903421071320, (packedPaletteRows 13 0xb8805c043600aa840d40269012444062055024080a330829500ca20)) [(0x397781b451627a1836024785b986438798b293565605612024310, (packedPaletteRows 17 0x7c00ac104d20268409280a9103c80aa2403108a8185409020294c80a6083b00955014a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2ab8912b4354371179a688ab037864b9748a265305152042310, exclude, color 0xa278b997a3052185650698b26087343976a1856135621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5892b09471a631ba2b6874a52398a1a5796376ab0614203534120 (packedPaletteRows 17 0x179005c202e081701114808a081d008a600928078885c421a180f03018124b202d8412c10) [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, color 0x0a92366834b549ab93418569ba51284784b1947120603513260, exclude, exclude, exclude, exclude, color 0x20697a19677358a8258742945684597ab986306311203534120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x054b85996257ab337449a285ab31748632387a416810102312750, (packedPaletteRows 12 0x2c014d20226017280b9013c5022241110878604c21099012c10)) [(0x0b77154468a29853a7986a12536643a87a2469758a10102526410, (packedPaletteRows 13 0x17c00ba401d0826821740279401c4812181309038184c051d9004c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x079a946352586468b568b34a571127395b3657918a10408321940, (packedPaletteRows 10 0x2f004f4207a084cc0124415202b88114109a0296c10)) [(0x0ba5459377235a3471169b429862768536b2a7458910104326710, (packedPaletteRows 10 0x132017480ba1035009a4055120a818540911840cc10))] [color 0x0b416a37589a235676583b994ba79b817b43a89210602321760, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0726a35b9198a21457b8607a9724a80b5839b5615643521013420, (packedPaletteRows 14 0x2f020f40239403488224057110988454408e120908448221320058410c10)) [(0x0b87623958104a9638153a6b3a9478650924b5a85642591012430, (packedPaletteRows 13 0x17c00ba40550806820528079103c808e210d10228480c0c120483012))] [color 0x483765a816a79872127034a536a2b068ba43609105254624170, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0948139657256a8243a8b286197a28ba96536574a910401541320 (packedPaletteRows 11 0x3e021a9005420ba081c80ae220f108b8481c10ae0617012) [exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x47139072859376469ab3ba318a5017a59a5642b75624952012430 (packedPaletteRows 12 0x4c103d081a4403202b88844422620570900822340c1a0481014) [reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x2013483578a69b8475671ba1a94023857693447105427325810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2563a854a27956189779a465b791497a33b9a1420610302432150 (packedPaletteRows 10 0xb200b4807a0834881a4055140a884440c22048f012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a12486375b162a85b83574175367583b9648532b910204324610 (packedPaletteRows 9 0x9900aa084d00a6405310288484c108a0493012) [exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    share 0x3ba49768392763125a3852814948a69a817674530a10205154620 (packedPaletteRows 0 0x0),
    color 0x65a2346287347068197593a8567a998a71984a525602315012430,
    share 0x75a76242a95589743a9839618558b4a17948371a0610302132450 (packedPaletteRows 0 0x0),
    color 0x8728a37465919433194836277a954706892465716502651012430,
    share 0xa63429792756781563859ba47ba4835715328197ba10402142360 (packedPaletteRows 0 0x0),
    color 0x8a29367942523183a9a175827285378604763a196504561014320,
    share 0xa5849b667271446937b9843258a735681627b39a3010302125640 (packedPaletteRows 0 0x0),
    color 0x6894aa62323973a987597481456714850824715a1703162054360,
    color 0x8a394743a56089758a207591a3808594a42957a86512137012430,
    color 0x7103aa4864953873593096215a81670a5985427a6524682012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_1284 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 1284] treecertify1096_1284 (by decide +kernel)

private def treecertify1096_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5896337089b172418a2b4b465776a065478174b54012302526130, (packedPaletteRows 21 0x11c005c0445082e82114026940548806404712038884c30261213084a8185c0525a014c8085801aa02921108c0)) [(0x59a1683097983241532baa4b656b7065478b1a694012302526130, (packedPaletteRows 21 0x119007c402e021e90134209a084d012e80513001940445022241110888813c242e0847030a80a432011280e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07a4b6839832a947316528057a725a969427a56141638012430, exclude, exclude, exclude, exclude, color 0x0632481a1783390475868a563b537560a467556421271021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa07546978a2831b2896375446a0654785718489112502426130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89b1a346729786a37389204865a2bb35a174a3985601126014320, (packedPaletteRows 17 0xf8208c041520268213404490104442e108d042b8125c05159016c2045802aa0294408908)) [(0x917b53a54743a89b43a9602865a87642587298b45601631012430, (packedPaletteRows 12 0xbd004e2027010342079405c880a404111038843c301d8404a80)), (0x39b1574532a376a9a71b204865b268a953746ab55601724014320, (packedPaletteRows 15 0x4f000a90134209a084501268041110788144212a061102486404308215010a20))] [exclude, color 0x8342745b7569691a24017a912897a462b9a6856103b53023410, exclude, exclude, exclude, exclude, exclude, color 0x127208a5399a4478566a279b83397815814575640351a013420, exclude, exclude, exclude, exclude, exclude, color 0x3704764895369ab26531654a9b093487b4a755b112205127360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x619b340a987a2769a8273381695470658479b6847b12302421a30, (packedPaletteRows 13 0xd8205c04050106805730089405c88122207090a812034015840aa20)) [(0x314780791b839046296438b69765845b780a795b5612352021430, (packedPaletteRows 15 0x150806820340279405480aa2053044a8215340298414b00a510525029240e908)), (0x3247907a2b63804a18543ab6876584857b0978b65621351012430, (packedPaletteRows 13 0x34202a0815009e5013102b8604c10aa0615014a6804ac025440e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x310a676bb45845745983728362ba56745824a6a021301712530, color 0x034898b6461723b9b53429086561908ba2b5956131842021340, exclude, color 0x0419a83b3a889472b427a69679790a8ba827b56143213023410, color 0x875696019384627a381b475a370657484179550312802421630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6889a09567185357a2257489ab501a96ba1620b123307236180, color 0x37460363aa41998a7619473ba90657488497679212802182630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x057187563ab434b34a243a8664b86a0351b92b862921172018570, (packedPaletteRows 17 0x178205a402d0822808b40299013c481e2113102382124051d8414c0455805288152416908)) [(0x02668451a1977693a58570863478739602aa892bb921531031250, (packedPaletteRows 20 0x4a8024c01a404914048902444122089102584844111e0853030b68053082d8094b00b5105a482d2116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a038238672a97567a514388916504876719507112302452630, exclude, exclude, exclude, color 0x526b83019b6076397b7a69294a735a8087a29a9121832081560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x098443692a77293aa586736567408a598267452151132016430, color 0x09683547369432167a0b9b4a175b90a4a762429521132017530, exclude, exclude, exclude, color 0x14b830767ba8a4982586a65207548619a61b456223153013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3821425bab936538b9a7604765974764918436975601125014320, (packedPaletteRows 18 0x2380158803c10454022840f4048a0154a00a2405108a86054241e1097030b8121320098410a20)) [(0x93563287ba24a7b512683079658ba49367a7a9535601125014320, (packedPaletteRows 17 0x138809c204e082301174804a0234c02e5003220690114422e121708418122405115010a20)), (0x8a51723a79246358b27380476594b46391838b475601125014320, (packedPaletteRows 17 0x15c008d005e08230115480aa1055042a809540268a014421e108d042b8185c09159012a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x837ba265a92829763178047659b35b287924656101836014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0182b80aa436637835946425b75ba732586768ba9621401512340, (packedPaletteRows 14 0x300954801a105d010e4405202488854242e089702496103b011d5016a20)) [(0x084356984739190873164a6b25b2875639092ba65621541012340, (packedPaletteRows 15 0x450822821140239803c880e404f120a8483c0c2a0294c80a6105301155014a20)), (0x6107308ba438856737945427ba52b7a5386b623a9a21401512340, (packedPaletteRows 16 0x6d00362023080d820aa400d082e80552807901244402208508488214b08018090a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x734a9498357b0986270b38162086b759874b956112263023410, color 0x6895806b5372471712a4458a6a307548914350a132602123760, exclude, exclude, exclude, color 0x4271849653794a386705894590b5871679b6886321124015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025985461364478b68bb705a84a763b8054ab7363912132072610, (packedPaletteRows 16 0x2a8015202a804b30019404c8826404b14058842c4086120904278125320298094a80)) [(0x0965735b837668a9a3241958b482580b79a7b8611912231025630, (packedPaletteRows 17 0x1840bc045508128213402a9102c80922207108788124241a0889030480a5320198094a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5364b0989ba20a662581457b15a5b9409a615a4132432021630, exclude, color 0x0a5b75423898646881067248762350a9635ab39112731072580, exclude, color 0x03527a4b368180584a6b817a46687a20416b779512231026530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06188a5539ba708b3965b1a74359ab8097a6539212136026810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327688479ab51772193b9645ab9098a3b6743ab95601621014320, (packedPaletteRows 15 0x1e800aa00548069402480a2241111088844440ae0601014a6402b01155010a20)) [(0xa17b330284397652967246789686084593b4679b0b51201514320, (packedPaletteRows 19 0x57002b4011880ac104e022b0083420b98044a02e4409202388144300a120f04458184b081d8088a80))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x704ab3985973263254956a8b8a065487489758a112302127430, exclude, color 0x21b7357a4925b9a3b2a59748740543a87ba9b64301921015320, exclude, color 0xb317a80b79825562376413898a056847a895609132702621530, exclude, exclude, exclude, color 0x3679ab3a92517b2316047652ba5136987a65356401527014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87a12964a3b94056b2a0385692b645078193967a5651123013420, (packedPaletteRows 15 0x3f002310118087a103d042a5007102486054242a1089042b8185c092d9008c04)) [(0x0a63958b13b668148934365ab4727048319548ab7921205125860, (packedPaletteRows 16 0xae0006402f0115480aa022d00a6600720298a04c42262049030280a2b402d900ec04)), (0x08b93a45a932428562b2598ab5278104a961a8795643613013420, (packedPaletteRows 13 0x18407c0245081e809528068903c211e088904278123c051d9002c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a76254b13983453b4835a92841761085a4b896a4921273071620, (packedPaletteRows 10 0x2b8001840aa402c88262813044b8213c091d840cc04)) [(0x0471a5b4b66809735a68925434726a98410926855921175012670, (packedPaletteRows 16 0xac802520228209402990154502a2207108a8815c302e121708488185b400d8414c04)), (0x04616527b5384783b499804574a2793801ba3b855921165012360, (packedPaletteRows 12 0x4a022500a24415202689034420e1813090a821140519840ec04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x076459195687b834a632079548736018a8b49192211590a2650, exclude, exclude, exclude, exclude, exclude, exclude, color 0x085862b3728a928547b569277410a6386ab35561314a5041320, exclude, exclude, exclude, color 0x89a43789b075a42b3507a56120a9147b73ba961152213023450, exclude, color 0x0716469b87a436ba720b984225b9301a94ab3a9321167012360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x043862276aa9781289397b45b48389450767a4935651521014320, (packedPaletteRows 14 0x2b08178081a103c809a280d12068843440a61207084a8221b202d8416c04)) [(0x815a3623787905b2a380476567a903b4a784b7535641825014320, (packedPaletteRows 13 0x178202a400d08068095280b9105480a62093084b8184c09260284c20)), (0x2a99673a271035871320486575943509867b36575641621014320, (packedPaletteRows 15 0x46080b01155008a1055042a809540289104c80ae2049084b8214320258416c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47390498665571288a736a562809a74569a34b0112203523410, exclude, exclude, exclude, color 0x0237a976489b3128637b564238495076b936756451521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b823a442b7790a17936a79626579536a0869b35641251014320, (packedPaletteRows 10 0x2f40034208a0114c02e441110248484c211e088f042)) [(0x08672839a293b9071358b964824567a539037b585641251014320, (packedPaletteRows 14 0x2b1017840aa400d080a600d280691034809e20950c0a8485c111e048f014)), (0x8b732095a92607454a71336a75156984a6065a715612392012430, (packedPaletteRows 14 0x2340118808c202608230117500aa4025082e821740249101c241a0853024))] [exclude, exclude, color 0x0b51276469834387537975476a3052868563998142109216370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0497b564638218078a9a984b34a76529340536742912251016780, (packedPaletteRows 15 0x5e402ea0154107a025cc0224413202b8a01c422e209710268480c109e0495014)) [(0x08a73592b34618077849a68b54846372a90674a92912231016780, (packedPaletteRows 15 0x56802f10174806a0154a02a440712038841c40ae1813090b8422411060849014)), (0x05378564138528079b379b64b494671958064879a912312026530, (packedPaletteRows 9 0x178085a014c881a40511108884242112088f030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x062715a378984ba3b4283b45348b690328a48b935921561061270, (packedPaletteRows 10 0x30815820bc020d401a8409402a91014809e180f090)) [(0x0327a57996786b5368415087b4386413029691854912245021670, (packedPaletteRows 14 0x2b2017808aa801d04228087402a98054502a2415110a88454412a204f0c0)), (0x08a775366b180ab361425a8754b36124ba09a2864921748012670, (packedPaletteRows 11 0x56802f04114209a014c80a6204708438224c10ae0607014))] [exclude, color 0x80b13258a7249862947612367a5704684867590139102467530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x068729a32639757291347085b48183470699b3685651125014320, (packedPaletteRows 10 0x2b1017808aa4025042a501122028845430121215084)) [(0x29498b57ba157338172a742964a73a94b58b435a0601201514320, (packedPaletteRows 11 0x16802690074209a0144c022280712068844440961215030)), (0x27394a68a21583a718358b7294583b7465ab34970601201514320, (packedPaletteRows 7 0x56081a900d280b9012444161217042))] [color 0x32870ba594b1734816aa67b7950b98479718a56142892012430, color 0x857b643761029542572809b9680754864b817a9135132026430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37b48298798a512ba904765a72093b78839b756451125014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01724b32a3987a28b34a08594b8a401b8b37556751125014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x1a396204838244a76875a365a979a489751571686502132012430,
    color 0x92776834938950526234a6a029a4606547858a794a11132018730,
    color 0x04a195362847a98026574389729378a6410a94756521165013420,
    color 0x241965093a4258a7876420a8913a7793480a58a66513521013420,
    color 0x4781a902623589a78297304765658765918a39455631124014320,
    color 0x625a3401874974568a953389a6516807945974a80912302621430,
    color 0x63859a7043a7819425783654741904863174936a0a12502126350,
    color 0x3155986a2a9370784a307962a244037586a986536421641015320,
    color 0xa204957663989184368798531457a086457194567412302125630,
    color 0x3a71452929837805923a6047656a8067318857365641125014320,
    color 0x415383658a27a90592318047657607431a87a4935621829014320,
    color 0x49873a2529a4658712683765a7930548a79849635601126014320,
    color 0x091a6738894528464297a0383a95386a079467596512712023410,
    color 0x2857872553a40719368a40679a4067984a549a686431621015320,
    color 0x3417209884259847593a6057687a3a67590418a56512632012430,
    color 0x897320a645281a592380476564939547068a6437567182a014320,
    color 0x93a32864721053628730476545a74509a18a75985681926014320,
    color 0x817353298a6097a2698047657a294a03178395a85641526014320,
    color 0x7540286a3a2954088347990375697019547a8546a612312812430,
    color 0x05439826249769a3127837a0658a774a069a49575631125014320,
    color 0x9847036a7436a058354197982a88192a4706a8415612735012430,
    color 0x79423579843760496a8a802751a0a4268599a8652813213013470,
    color 0x08379546a469a312783768958424390876aa39755621125014320,
    color 0x80634252671653351a924687a9807934865438a79a71201514320,
    color 0x37482467a3259a048519365a87719a8754114a575602832012430,
    color 0x8443301767a879859572a05948628649037a39565612215024310,
    color 0x4658a027237987958a5798143460531849a9513a6912132042570,
    color 0x74a832972a8683692154605795a17569a388a3465601124014320,
    color 0x465820792a67458391508196348953680a7756a8a912132032510,
    color 0x8573256a399867a291346785278197453803a8955601126014320,
    color 0x150926239a80379a71874a86a2468a74130387595641629014320,
    color 0x8a3274983205a42467572861a796940718a491675613893013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2066 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2066] treecertify1096_2066 (by decide +kernel)

private def treecertify1096_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3a49805272735684b97141ba98726413895894b3561052a013420, (packedPaletteRows 15 0x57000f40178203c0455202a841140299805c8802280d0c068225c092d5012920)) [(0x0728a4ba3b564359a3b1723675678940a761572a56411b2012430, (packedPaletteRows 19 0x468026809128089104480922413104386014242e109302496801320218412b0055404a88252410908)), (0x0729a45a3b354378a961b236976798b07541972556411b2012430, (packedPaletteRows 15 0x5e2012a011404888214242a06110248680132021840ab00a540428815240a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x728364694917903a5348b73528376a584745651120512026430, exclude, color 0x307460697813ba5243858246b5a83b675918a6a121402521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7b9320684926b351857497b81a087b966925856342715012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b819049783456257817436b47890a5743b6a548a012203523910, (packedPaletteRows 17 0xda006c1036020f0057500ba405d010a440f09088424c1126048f012a6104a88254056902)) [(0x0679a134883456761293a75445a290a75a987542b418203523910, (packedPaletteRows 20 0xe0035201a820d4046a010cc0265003110188454108e0256d00b6105b00ad6004a20b5015a482d2106902)), (0x723b4089736a5685712643ba96440a57919a6547a021103513820, (packedPaletteRows 19 0x5e801f01114202a085cc02244172024842340c120490d00b6101b00a16008a2095015a482d2110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x214650838394b947376ba7b615a85927b544576a5610321021430, (packedPaletteRows 17 0x178402c1016021e820d28008a04c4122181109088425c108e0613024a6403b08155016a20)) [(0x2346aba4857909649867372915a3715867a4952a5610832021430, (packedPaletteRows 19 0x16082ea0074801a025cc022500d20208a05c482e2217108b882442426048f0127640230829500ea20))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x4126b03789747ab389249861ba3b48677b84256210631021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4128a67637a0594948735129a38a49252547856310861021430, exclude, exclude, color 0x56a80963429798583547283769b46758495644a120312012530, exclude, exclude, color 0x7a4936283476059657a706951a059a74938a528142213013460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a29348b8649307a73b667ba8478a3b98b937645612216024310, (packedPaletteRows 13 0x34801a1014880a40531409860441095900ac20560122a015440aa02)) [(0x129840b99347b835a5368657b94784a913b715645620125014320, (packedPaletteRows 17 0x158202a4015081a8211280a9101c80822815120688834241e089503078123b008d5014a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x4823709435bb8597945a9137ba7ba225b174856110328021430, exclude, exclude, color 0x69301054512847639a84528a6b27681bab794ab120534632150, color 0x41387493952a0547891b92875bb894258471a56021735012430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x012753a8484724971a9a8756a30956784961356231968013420, color 0x4662058834a37957b34657362a284165ab748b5110217028430, color 0x486b0932347a986917841b7967687b8761b3256320149012340, exclude, exclude, exclude, color 0x391299453075b6b273876152ab76297516b9256410645021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3149b087a8b48a674a279a5bb932349b56273b485610218023410, (packedPaletteRows 13 0x78801a403500a66015280991034808228150847818340495804aa02)) [(0x0199a3b4a4757b6946b8a065b57245b0762539ab5613216023410, (packedPaletteRows 17 0xf8403a800d2022821322088881c422212150847821440c0a049101276404300a15004a02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x06537785a4312b5b4a120b7896ba85287b46a56413182023410, exclude, exclude, color 0x34b9803a58647a74716382758247ab62a78b556110623023410, color 0x97ba608672b5379ba939651814035a17a83b220128602138760, color 0x025474374319268a681806739bb509689b54256813152023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05a7843743142982b818097b97b50438795b256913152023410, exclude, color 0x36570348472a589692b34297681b2541b8a67b8120413063a90, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x328710764259b89564283967a9564879117983655640123013420, (packedPaletteRows 14 0xf1015808a8845c302e089704288180c04a99010c20a60152a0154414a02)) [(0x713890456a9bb84826a3a925216a8b59195b43a85620513013420, (packedPaletteRows 18 0x1f800fa007c4026081f010f8026a400d00a2600d0c038483421120486c80b60152a0254408a02)), (0x46885a292396b812748036759b5754b963941b585601123013420, (packedPaletteRows 16 0x4c4055401a8055300a89054442a210f10438813c1129900ec20a6012aa029440ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a658b42347b63a5699268b543680594895a44b121132018a30, color 0x85492a4756a94a8702986365a76984429687a63101152012450, color 0x39758a44367796b32496aab10275844a196b556101536021730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb374236aa9b5058474a69957618ab19476b645725610132012430, (packedPaletteRows 14 0xb20178408c0415400e9007420791004502a1815090a8424c04899010c20)) [(0x964b2374a72505847138a1869538b4a5876859675620139012430, (packedPaletteRows 17 0x13c00ac404e1027040d480a9403c88022805110288414412a181509048120c04ad9008c20)), (0x314a07262965b58468b438593771b495761984765620318012430, (packedPaletteRows 14 0x2f0803402a98054a02a4401140b86014240a109704498213b40299014c20))] [exclude, exclude, exclude, reject 0, exclude, color 0x37aa643997628504948b28ab2749287a2ba6956110136012430, exclude, exclude, exclude, exclude, exclude, color 0x0678537541a48a37a83439672a3820987546596121206521430, exclude, exclude, exclude, color 0x032874641a32a08b577b856a83675b4898b7256143612023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14760457a38bb58689a2b67539b9634ab78a59435620218013420, (packedPaletteRows 17 0x3c00ac405e100701038024a1054a01a4041140288814242610930447821440c0d9014c02)) [(0x147804b52387659ba98b329739a9574817819345562021b013420, (packedPaletteRows 12 0x1c04250802280d0c068223410aa0615024b8095b40299014c02))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03183764a6528479a85ba17a6b7408a572a6865142531021430, color 0x8207436a762931b345517961ba9387b68325a6a012704582310, color 0x407786a3b19a357237594865980ab58a42b97b9112204524310, exclude, color 0x0917356684347957a309589a368a0925a948656142215023410, exclude, exclude, exclude, color 0x064733ab9a3967948a02642595a803192368556281146012340, color 0x5aa0147485b896a79a2b81636568b745289b79b1402510214a0, color 0x27403656982a48794773256359b495815746956180216013420, color 0x2ab98327468014589a7a2a9b645387438967556150261013420, exclude, color 0x67391a537058653ba6459487253478794a6328a120216024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2399708387475a135a95a26864aa06384b8214370651102412350, (packedPaletteRows 14 0x2f005740279804c809e240f10878825c40921817042b8095b402d8412c02)) [(0x2399507a7667ba83519a8426b4840398718236490651102412350, (packedPaletteRows 16 0x2c805e020e901541089102c5016220b108784824211a089503048125404a98414c02))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x539706a348946b478229356189875946135786b021206513420, exclude, color 0x8a9038ba3647878439a7b5617694b249b72a825120213063410, exclude, color 0x84469357a34638271356959a91478a276519aa0012206721430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1379067584ba466948a829a7a854a8971249a7865620136012430, (packedPaletteRows 14 0xf80178401c011d400e9007420794004502e1817044b8212b202d8416c02)) [(0x2807b94953573a63b1892485a463a0b94183924a0651102412350, (packedPaletteRows 14 0xb10158086a1045011e500d22079015c502e2215108b881340c1a0496c20)), (0x843b2a925a095865197a83b21793b87a47193b455640215013420, (packedPaletteRows 17 0x118208c04460092900d4207a0134881e404114068904c240e108f042681834091e0246c80))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26032a8768735539189564a74983a61938a4206451102412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3578056a6a4bb6371734b274869b848735a85243a4102160185b0, (packedPaletteRows 10 0xf40078085a402d081e4041140988414240a0603024)) [(0x459a086712367b9a6743127385a9b382b698ba49b310214048670, (packedPaletteRows 12 0x6c102d4016900b4049940448082280f0c018421c110a0605012)), (0x4867327479430586139a62a985b8a96b247a25765610315012430, (packedPaletteRows 11 0x26082f01114202a08450102280711078484c112a0843024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a3870923470685817a3b62a46a44b597664574120312562830, color 0x35247697a3140898647a1748369184a9ab3799b012263021a60, exclude, exclude, color 0x057346b461a2a759b483097a1334970692a6565172915023410, exclude, exclude, color 0x589043a27586a79849792363659684034613aa3121152062450, exclude, color 0x05ba6283484b6764896805ab7397810b432a9a911227a071460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26390746a854458bb2a8b2357399836a4143856a5610215013420, (packedPaletteRows 12 0x2c4055201a8213404a9405c8802281712098424c11220613024)) [(0x28490342386a657498579b2ab7615a796a4379865610213013420, (packedPaletteRows 11 0x5e022b00515007a0845012a804922008a01c242a084f030)), (0x273804574932b568a688b2a967a9836ab1364b955610215013420, (packedPaletteRows 11 0x5e1012900f4107a023d00aa440114098822430121091012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x053a38b4b918495a459a03b78a2b4a08948a565121325021430, exclude, color 0x086354979383805a2797a46449367827a489556112215024310, color 0x37684a2a265570b2b8836156b5786a49ba38786910213013420, exclude, exclude, color 0x65532942a76097b476ba592a7b740568b6a2794131132015630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b69460a3707859365775148a5989364214235695810321421670, (packedPaletteRows 10 0xb0117500ba103d04228097402489024420e1211084)) [(0x528a47b3360387a48b61394562ab9156298a15467610524021830, (packedPaletteRows 12 0x5d004e0092a00540289404c80822817084b8224c10aa0615024)), (0x9858730a360645426351a978678256487a529176ba10321721530, (packedPaletteRows 9 0x138404c104e0212841140249101c242a0849030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x631905674b99a42b52a61472784513b3751a4a4210536036b20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2981044859746ba7b6912b68357b68791694b2875630132012430, (packedPaletteRows 11 0x16202b04154209a0854880228151204842540c2a0483012)) [(0x128703723463ab487abb95a3397ab9571951b2475640512012430, (packedPaletteRows 11 0xe020a8215404898044a0224041140686034111a0849024)), (0xa29703425865978194237865b9613794673615895640125013420, (packedPaletteRows 11 0x56802b10158408c1056022b005142008a05c420e1211024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8942ba17309a6b32873b69a278769b246a9b26514037a021430, color 0x182384867b07a971437a9366955968a57b29856042351012430, exclude, color 0x49386291505768729587a62a7598a4a17489556130421041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x32157094a7293a4288a25867a996376594a398756510518013420,
    color 0x3784a04256938a5742a9869727a956a8481473955610123013420,
    color 0x857a901387a85564246753a46146a609378392789012201423750,
    color 0x872940a32438a9863168551627a79a79426914a86510536012430,
    color 0x2395a0189876a43987a34716399376a75462758a6510528021430,
    color 0x3499a08314a786a921786675725a8457357249386510126024310,
    color 0x043293174a9756671899684a54a8a0674768a543a812203523710,
    color 0x086348794a185769932a475a38a95240587297466511326021430,
    color 0x471a73262539908438659195876a786748942a165602531012430,
    color 0x02357643481aa2937956a9705248a56033a917586511642021340,
    color 0x13289796a84750492684515a7a845a67994a53186503621013420,
    color 0x031849a548732a4972676058a67596a04924736a6513512023410,
    color 0x237183a4492745564929856a7a8a97368815a9736500125013420,
    color 0x5a8447359627206a73162068543a965047897a828211432015730,
    color 0x9a25407a58698a9473605239365743a08249386a6311172012450,
    color 0x5024318934860767a84a96539a727a649496a5377810125325410,
    color 0x01673a2a7579843846989035a1258760a942a6576542319012430,
    color 0x73620147946548a7257a385216365a89264a46575910231081430,
    color 0x3849076a92a6a48581453652392a9549675924685610318012430,
    share 0x7a468397a2850146b87a2a3629b536b843b685796510521013420 (packedPaletteRows 3 0x26801f100f808),
    color 0x248903644157a758a58379a256178a964983a7456510213023410,
    color 0x975681a037085672694a934834643957a2a837466510218423710,
    color 0x387a468649079a916851387a52749a567a9513866520123013420,
    color 0x763a08252951847662a894318597a586a9146357a510124043620,
    color 0x89620639584a94a625a487523954172863a65478a710213013490,
    color 0x2664028775a389a645335697a79571846481957a9a10312042830,
    color 0x158923946827549741637a58a2748097574368195601623013420,
    color 0x077883903496a552814351676572457864a25678a910123623410,
    color 0x2197943942a387643858736178245680715867495602651012430,
    color 0x270495653aa8748a51276a8992618396441a68535630127013420,
    color 0x6502392764195a3857682a91a3879486a91a27465640731012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2068 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2068] treecertify1096_2068 (by decide +kernel)

private def treecertify1096_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0b3a885243962297196a74165847b6704899857a5612531014230, (packedPaletteRows 19 0x5f002b4001810ba405d082e8217404ba0154a026405110868223c0c0da014c80460842a02d2116890)) [(0x4179309b7564a3877a838a0296b8a256807a96546021614214530, (packedPaletteRows 15 0x26401710178088a080d0082600b28099101c300a1091012b6801aa0252116890))] [exclude, exclude, color 0x40527840369b6575236984b78bb795021a576a0321314614530, exclude, color 0x714409a528657b5983902479845a790886ab520321312714b30, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x02841693a4a9305b65159b2ab48456709538456123162024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0869715b37ab3806b987a5962466389a05326a9b4912125025310, (packedPaletteRows 12 0x7a40450422804330018901c301e1095030b6803a80912114902)) [(0x056b77536a789805825948a73486ab370139a265292113201a680, (packedPaletteRows 18 0x2f40094105a025ca02e440320248883c421e20530c068424c1112060901418095b009d4048908)), (0x03618950ab7547328ab1ab865426873b52396b877912109265310, (packedPaletteRows 14 0xe840914098904c44121809044482154050a024ad00a5801a8091210a902))] [exclude, exclude, color 0x546172b4928ab6195786b84105948ab3a2864380129560a4210, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x026685b15a7370614b3a967b4a3ba0938a75b79812125028310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06385657b17068179753b24763a84093251b4b9412921023670, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb0513297863956982446237574a3604788796541a021105413920, (packedPaletteRows 13 0x17c00bd005e402f02178088c011442220854c10a60142c00d4054908)) [(0xb0a37938a6755685972865ba75bab087316382474021106213950, (packedPaletteRows 20 0xbd004e402f005350039400c80a62813104988154212a0885030280a0c0491a008c10960122c0112206908)), (0x0b563283987b56a97414273547a380479796154b9b21105413820, (packedPaletteRows 17 0x1c006d005d402a8417404298034a01a44051202884540c29820cc0285801a80a92110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x9a7240a9546344372587b68b70859a53281a9b0121503138240, exclude, exclude, exclude, color 0x309970a367456742b45baba44b9a761638547a5221105613920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45329376b81507499478108576a69860459794826512231021430, (packedPaletteRows 14 0x2f1015808ba402d0816805728038901c422e1817090b8421b20298210a80)) [(0x324487a9196b07b88b349013a6568a90768b8a976512321021430, (packedPaletteRows 13 0x78807a8015009e600928049013c4816211504498185c04919016a80)), (0x0247339b571949069b6418a637b6586a470a54896512321021430, (packedPaletteRows 15 0x5e0222808540279802ca01e404712088822c3016120b084a8213b20218214a80))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0245397176949088745815aa6895a47078a5965312321021430, exclude, color 0xa377465b3a60861832580178b7058476542691841223102b430, exclude, color 0x0a45693873a19061538749623a9675a04287556712524024130, exclude, exclude, exclude, exclude, color 0x04933758754784b58b99037a6b4a890b2b79565112321021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x549163048367285ab7a6a437b8905847667a59317021103814520, (packedPaletteRows 14 0x171015810ba102500ae4407120a88814301a085501496404b04298056a02)) [(0x6a51b4672386703ab25a0a78535940786873a5b13821123016420, (packedPaletteRows 18 0x1b00574209a0224c022404914048904c4112205308498225c0c260292c8096084b00915008a02)), (0x74064395a532984b25b71a2b78b0684758671a535b21103813420, (packedPaletteRows 17 0xfa009c205520128409402698034a01a44011049860542126089304236405304255008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4962a80653838a96a7575495079a62a24931679113204124350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52918703631932a5ab789a858b9065487b7861924061702526130, (packedPaletteRows 14 0x17010b8022a1054882e4057102b8214c0c26029701236402300a95008a02)) [(0x9a8107b536782501523460584b8056487874b162b431342627130, (packedPaletteRows 17 0x13c009d004e200b08138089c0155402a9015420aa0855012a804f3007884340c29500ea02)), (0xa80982973675623a4635b32a75a056478192a8475741102418630, (packedPaletteRows 18 0x2b80078808a405d042650132201901144802209709068215c0c2e0283012b6405b00995016a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x9263708939884274763546875605676812759a0112304541230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89446319b738512874120695a3806548765217987901732526430, (packedPaletteRows 17 0x17880ac045d20268413404b94024808e241510858605c242e1094c80a6082300995014a02)) [(0x8139a327a2787358b420496364a0654874796825b56151201a830, (packedPaletteRows 18 0x2740154801a011cc026500b22049011c42022095090a8420411120845030b6405b04258054a02)), (0x683195ab7ab8413268240769ab9076485b71a4289801632427130, (packedPaletteRows 14 0xb020d8025a800cc01e500712058842c40ae085701236402b0095500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69a4839837a563267042574a0564872561498a9121132054630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x295b43a76829a084875217305a79b085a79349585614123013420, (packedPaletteRows 16 0xac2016021a9013420498034a022440d0c0684834212a0843030180a53402d9016c10)) [(0x027b726a98453406a84915a426495893a50658a95631182012340, (packedPaletteRows 15 0x15009e6013280b9103c501e240f11078843c411e20470c018095b401d900ec10))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x4736204aa5b27b63857195846b83658a8a62756012137014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x738342598640a9269a740a871a960a8925a7356112463013240, color 0x051a2692893634548a370a58977a8492975a156341185012430, exclude, exclude, color 0x4590a53b8b71aa87b1843798b70752866a8957a221304145230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x439a6087811395279458b2639ba065487b6581797a21203436120, (packedPaletteRows 15 0x26101302098084c0105010e804d300a91054809a2117102b8212c0c01a00ac02)) [(0x0b6a3504532896946717964b64842a7b8837b24a7921103813260, (packedPaletteRows 10 0x2f80175005a404c880e220b0c058482c2106024ad00)), (0x0369850a47b849a2b71783a9549742ba52391b546921103513280, (packedPaletteRows 11 0x5e100e90154208980444822210f0442821334019820cc02))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x239107a9653977a344752a684503a9a82736106651102412350, exclude, exclude, exclude, color 0x598a0453a67267987321a7a805748669783a5b3121203165920, exclude, exclude, exclude, exclude, exclude, color 0x571201578364ba478874b6498b69059358b1649021293635120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x659140283a9a768693342a97b28076485a3869417051103415620, (packedPaletteRows 13 0x178085a402d008a5011220489024420a181304488185b202d8216c02)) [(0x032b6827b64905745218753695b869470a3517895641123013420, (packedPaletteRows 13 0x158023a8055009e441520268a034421a205108448215404a99014c10))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x028849ab363a9369bb408a9673860994ab38656112124024310, exclude, exclude, color 0x032b7274919054b59985b37a529b7073a854156841823013420, exclude, color 0x68a902815354774b53b62a460574685b7481a40121203638520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04827a7927a063b79498a3668b648091a68275613231a014230, color 0x45829a2853806729304365980654789374a156a171423015720, color 0x63848ba2425a76507936458ba075b8317a2857b102413513240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82367a62935b1502b47850a371a4b085476684924712341016830, (packedPaletteRows 13 0x118808c203d4026901742099401c881e210f10298484c2116060b012)) [(0x46b5273939467085852698a0b3a3508a265184a65621914014230, (packedPaletteRows 14 0x2f4009810ac045cc00e5017220b90114500e180f04478214c0c260293012)), (0x36270473784ba082158b45a937895b8a590952b85612314014230, (packedPaletteRows 12 0xac2035401a900d4206a08350126404f0c078425410ae0289012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ab448623756290872a9172682a68597095713485631153013420, (packedPaletteRows 13 0x17a004a8055202a8093402b9805ca01e4413202489024411a0893012)) [(0x8195239bb653a0794a7630855ba07548679b64516421342012730, (packedPaletteRows 14 0x234011900ac2046021f004942099101440aa1817090b84254112a0847030)), (0x7b95324a89a2409ba2b720596b80754861896b745431513013720, (packedPaletteRows 11 0x3e801f100d8088a405d0106805128068841c40a21215030))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x051765837b4896b98186709324b967304a3264753912325025180, (packedPaletteRows 12 0xac015d082a8043202689034422a20490c088485410ae0615012)) [(0x0598457367a719184676408324bb6830983219453912325025170, (packedPaletteRows 12 0xac205d011a5013220a8a024411a1817084a82244109e0617014)), (0x05284573abb7a498ab76a08314686230b63198253921315015270, (packedPaletteRows 15 0x5e1012a013420498014881a40491204888244112204f090a84244111a084f030))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a72563566843842b608a14743ab07731b82439b21a18017260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71933156872401648740283ba8907648582b5471b951362025730, (packedPaletteRows 7 0x56021a841328099104c808e2415108)) [(0x2946895862a40b6287304279b760854761a7b4857531513013820, (packedPaletteRows 13 0x58402c044d20268083402594024882a2817108a8601c242a0887012)), (0x26769335b91027a48653102947b0754868b51467b481342015830, (packedPaletteRows 11 0x16009a901542079803c8826281512098844c41262055030))] [reject 0, reject 0, exclude, color 0x814378a589097637a3450299a307548679a48b9521412012730, exclude, color 0x3b685394590a6a59607248375b607584a795626112314074930, exclude, exclude, exclude, exclude, exclude, color 0x9318372595793897662836b50874652476b81a5401102412730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3986a29538406a6b803b94ab085476b5a691256121352012830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x8703406a54537128656478196a956387a9328756a921402123540,
    color 0x415968324589370a687a304972a96075486a68757221312019830,
    color 0x27345902aa78686989273a4856693a42914695275601518014230,
    color 0xa038647158643129791a9478a3296507665879a25012403236140,
    color 0x23048a6899729316746245798a556047865974830711203135620,
    color 0x308264a1779845a7926239a875856048789a13749011203463120,
    color 0x0348785a43719275789626a095a93529608a95846511634024130,
    color 0x0239498737a67a04658318652aa5695878241a595641132012430,
    color 0x510987a2297a4315347882396a4065487a6914757a61203536120,
    color 0x4301587996235a47a973348679a05648762845918721102612530,
    color 0x3065798a7498987a562173544a56a01588532619a012203123670,
    color 0x41253a3885a9939847304972a64075486789a645672151201a830,
    color 0x69052467782643958593a2389737a570486a85240911102416530,
    shareMany (0x086ba59419759376b632418554b75048647368b9ba21203134720, (packedPaletteRows 2 0x38015500)) [(0x0b14326a8523a8969b4780952a4945ab669ab8315613528014320, (packedPaletteRows 8 0xbe0006101f02075007a405d041e808f402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x28793456a2a805745260973a95806a79813a89455641123013420,
    color 0x913a29572970a6a57424803985706548736a48954861413013620,
    color 0x8763194aa56152032583302789468085476a56817491142026530,
    color 0x982702344a78a0536a59846a2775865703196785561341a012340,
    color 0x25678a233895405698a73926164560478741968aa901312412530,
    color 0x489729466253705aa81a6087a570a37858371a645631124014320,
    color 0x824334a8590968a7592097a36755804769a571247611312024830,
    color 0x20848915875a13963443279a67a07548679a1625a631402527130,
    color 0x09475682632a2495879338179495a760485a8476a012301516230,
    color 0x3568071494a77085485a23968755796408642395a912213023410,
    color 0x03457842678a9a513596915819a560487a4789638621203137420,
    color 0x0972956a268529359883241aa875704866a381591741103436520,
    color 0x044620a889986a3674897125a7959367a651a7247a12501251680,
    color 0x306581576943917a25189a239a4056487a6187548421203736520,
    color 0x720a3738658564296510a978a72684a0593418765641123013420,
    color 0x17246a857659019527704123a6808547668a49354a31283036920]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2084 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2084] treecertify1096_2084 (by decide +kernel)

private def treecertify1096_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x14824a058b3973989b37876569b071346897394b5652215014320, (packedPaletteRows 23 0x56402f1003808aa8025040a6005280a8a054482a2215108a8825440ae181708408220405220254c80a60252a02d2114884)) [(0x148b520a7937279aa14636858950754689a698375642213013420, (packedPaletteRows 18 0x2f40038081c0225200e8217300994054881a40530900822040529a006c80b6025a422d2096884))] [exclude, exclude, exclude, exclude, color 0x043b3867ba702a74592a328915a749b0891b756241153013420, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4281b036269483ab79a49b8a8a9a7b382b2a37865601146012340, (packedPaletteRows 16 0x4c0415201e44032020888343026029301236802b2015804ab0055402a8095210a902)) [(0x4321b0745736926b65a297b5893ab9273b5928765601146013240, (packedPaletteRows 17 0x98804c0455010e804f280190104442a2095084a80a5340219014c0275801aa01d2110902)), (0x439a80259654226876b4978a87318a395b3217565601146013240, (packedPaletteRows 19 0x56801301178023a085d009e441520208885c40a6121704278124c04ada012c8096012aa00d4056908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x276573484819367a8690956a83752a9423a8765101524024310, exclude, color 0x728b56373a688a946079591b698153a31952659102512023870, color 0x4157b3843728b6a5707baa9593a6288ab265356201461013240, exclude, exclude, exclude, color 0x4132942897a73785b0b26975876b396b2981756301641012340, exclude, exclude, exclude, color 0x341802564537978a87a49a79813a766973a1556201624014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01678854a986b76163b24507a4137b08653b47822921235035810, (packedPaletteRows 10 0x2f08158089a404ca01e44130c048482405198054b00)) [(0x096b775318a5a80b458a1847648546730237a9563912132026580, (packedPaletteRows 20 0xbd0056102690134209a084d010a805730049105c809e240f108a8221410860256d00b6015280ad2116902))] [exclude, exclude, color 0x52667149814473952785aa480378469378614b8021531036250, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3695a8434762068819a9a03a450597646245775112312024630, color 0x0957868337a8706246aa695642ba70132579849521129015760, exclude, color 0x086375322941807758443641a78465431579859912269063720, exclude, color 0x01557638a868734b78a0574ab650a7637a21429421231015680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08a7511b9960545328ab464954a390732548929321128087510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90aa4638245b54b75a32792b98740a69b16385747021103913620, (packedPaletteRows 17 0x118049c0135402e840d300190134480e121108458224409220290d0066013280ad210a902)) [(0x04314398685760298792a6b72a574986078695435621153013420, (packedPaletteRows 22 0x2f01158044a4025082a808522019015c42221215084a8223c10aa048f012b6805b01298056b00a5014a422d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x083b87422a1a0954831a9795417958a059a7856142253031420, color 0x3291a68583754652a4a79972574698a46897370021103413620, exclude, color 0xa70497836a554b52697839384096ab14385760b221107613a20, exclude, color 0x623945a871558a2a9368a7470635983857964b0121402643510, exclude, exclude, color 0x413b6024598b795289678a85074b63569731409321401613520, exclude, color 0xa66320973829bba814b878ba0974b8634537678112201463920, exclude, color 0x2738045b82a19ba27ab792a0384b57651437856431851014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0269743853746809b41675913451587649089524a912132025630, (packedPaletteRows 9 0x17420b9105c481a085702478095320298094a80)) [(0x0862863a135757083b959176b49457896a07a598a912231021530, (packedPaletteRows 14 0x2f01114209a0825011a60052026890344212208908448222409120296a80)), (0x0b6a735b13a95846976a7104847254670ba492766912231021530, (packedPaletteRows 13 0x17c00ad001d402e9017410ba0124808e240710858602c10a60486c80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x015b84353b667a53846a854b26708ba58624ba9712231021630, exclude, exclude, exclude, color 0x0152836734a67483a579194aa68950474695889512231021630, exclude, color 0x036979463258974a32704a4b45ba709615b79b9521132012530, exclude, exclude, color 0x3698059a7467b18a37a84b7425068a91a328580512203125670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28315379495397a8a675592a748ba7438682a4370601102412350, (packedPaletteRows 16 0x2c4045082e8083202688124242e109304468215c092e028d012b6405b00ad5010a02)) [(0x23a954726b27573aa639b56984b183472739ba640601106412350, (packedPaletteRows 16 0x9d0016020b0057410a9102c50122411108586054092e028f012b6404b00955010a02)), (0x472a93685396b7588a57952b651187a9428349160601402142350, (packedPaletteRows 16 0xad005e101e820f402398054a02a404714038900c212e089704226405b008d5016a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa528601139a74864839476540683a59835ab6b0271102752310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b9a3a4a93878b6b638689441490b3a583416ab5621126014320, (packedPaletteRows 15 0x6100a900542099104c809e280f0c0a8483c111e084ac8076022b0095500aa02)) [(0x023843b9a8676973b53a748941590487b97814b55621126014320, (packedPaletteRows 18 0x2b10018402a4015081e8215280891034500e2087102a86054242a108d04236021b00ad5014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42987b9934a3a85a8b75b510358b9678a139465021124014320, color 0x95a8507714334698b4385b209587a1a8724190b132204125730, exclude, exclude, exclude, exclude, color 0x4207aa38b3957873b64855753028abb86234706121104542310, color 0x80b60747ab543923a28285156b4a875347356a5127601361420, color 0x091868724697a35923a870a4748069a3459865632112a014320, exclude, exclude, exclude, color 0x0719a75633a729a232594a6430a958839465a56421167014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x410b553727ba89a79439b598a79204ab663a29480621501413250, (packedPaletteRows 15 0x5e8013010340269012c481a20510c038483c111a0847014b6405300a95006a02)) [(0x23785129a96b9768737a58b46034758a94893a625601542042310, (packedPaletteRows 16 0x2c405e0206a007480198054a01a4403108a860340902028f012b6023b00ad500aa02)), (0x463a73588a4229789ab96398702796a5819a62875601143013240, (packedPaletteRows 14 0x13010d420ba080c80ae2207102b84804052e0256c8026021b0095500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x4a1975323847569a13489b8a5068478a7649509102213573620, exclude, exclude, exclude, color 0x513980529877489644675678026a79a47268306321501413250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45872796ab3a5345a08b29843578ba723b81556101642012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93ab2394ab89708485a70ba361518705ab941b985652213013420, (packedPaletteRows 10 0x1f08138083a0114c022440d10878603c10860488c04)) [(0x0b75752a6394183746989408849263450a731695a921561012380, (packedPaletteRows 15 0x5f002ea017480ba105d042e809740279802c881e240f108788114210a0294c80)), (0x0b6a45a8637b18052596947284b5792a3b0719ab3921261017560, (packedPaletteRows 10 0x2f8009300a910245012240910448814c2429a006c80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x2b56a428483a09b76b304578977805ab19b7856331124014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0571504b34aa8764278a524b86b372a478a4b39621105625710, exclude, exclude, exclude, color 0x527105a360874ba73496ba49368472907386589921135025710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a76254a89187636b895b3b434610b3a853b16a77921205315620, (packedPaletteRows 13 0x1c00bc0445202a820512028882421120889024480a4c049d8096c02)) [(0x0863754b65a8349b5223a71495706b134b3741584921208187520, (packedPaletteRows 15 0x6402b08178028a103cc026440f108686034242a089504298125c04a9808cc02)), (0x037b25947a1865643a4836948a6504987531874a8921201617520, (packedPaletteRows 13 0x1c00ac021d200e8097300b9102c808a2405110a8225b402d8096c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x085560b7a1743a67224a8b4787465b631485749321201318620, exclude, exclude, exclude, color 0x076b7011889853969a52439538ab72a3b526839521106a62710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x095a17b2313708648a82b74922486a93078b29565631147042310, (packedPaletteRows 14 0x2f10134806a104d042e500d220a90144442e181708438212b20158094c02)) [(0x519b20a738736b4835827698b607328ba326781b0641401512340, (packedPaletteRows 13 0xb8805c202e0217008b802aa4054a00a21150c068124b20258092c02)), (0x034a9b4859870376386852b9415237690239165b5621148012340, (packedPaletteRows 13 0x178087a1054a01e441520298a03c4826220d09088215320298094c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x094b73482a705a5746a9389656a79013765ab56221143013240, exclude, exclude, exclude, color 0x041a63896657495ba7ab12958729a046285a956143321021430, color 0x3756449a89067a89582a5247892a67176a85956021145012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a895b7734987a665482948b43167054934b6975921152012680, (packedPaletteRows 10 0x2b4001840bc041d082a500d220a9011444262105090)) [(0x0a7885695346174897536ba934b26907384b47234912501216850, (packedPaletteRows 11 0x45402a9015420aa025c808a2091102584814212e084d012)), (0x06a7759223b64807183a3a895469673ab5089436b912218016720, (packedPaletteRows 8 0xad001d042a404f12078812430120883024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a576b423588a67a94927b4a1540698b915b889721162012570, exclude, exclude, exclude, color 0x05864a376470889439a546471508267335a9779212219315840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b59482a8468703453b675929713596073916585621148012340, (packedPaletteRows 11 0x5e802b10154806a084cc02a500f202989054302a1215084)) [(0x09a43829274349058b7ab75962714879075a1b835631125013420, (packedPaletteRows 9 0x15a008a104d00aa501122038845c24120857014)), (0x418702a938b5603a79a4b78929ba57b80958b71a5631541012340, (packedPaletteRows 7 0x262013010728068a034301a088d042))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x024979a83a79a84a8363601785549b784562765112352021430, color 0x23153585987a794873b924ab4a3b48489a23706701102412350, exclude, color 0x3895762295770b461b893a1915697848b635756042213013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42938583415797a34872aa7bba239532175a906901401512340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08381506574726b59794a374ba638904723649586912912a48510, (packedPaletteRows 12 0xd0056012e840540239802ca00e440312018842c212a0895024)) [(0x026745a8b3386a8341a708143768b50a3936a7255912512027610, (packedPaletteRows 14 0x12a01340269403488264049140488824411220570c0b8483c21260853012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x038257bb6476a7643a4089486a40b563a741b59821521018620, color 0x56730911b4826b68463a4b0648537a83b5a7229721102375810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4872911728593a6438a765b5a23a56798386a2490601104542310, (packedPaletteRows 8 0xbc041d009e600d22079014c42160845014)) [(0x49a9b2382b15798b437a54629278a539b53178a90601401512340, (packedPaletteRows 10 0x2b40074807a081ca022441714068845c409e1205014)), (0x468219b721593a7468ab7595a23a56798387a6420601104542310, (packedPaletteRows 10 0x2f100d4103a0144a01e440720228825c302e108b042))] [reject 0, reject 0, reject 0, exclude, color 0x417962382657958b4863493873956aa27356906201401513240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2169898433795a6b29284a45b3789ab3a461806501201514320, color 0xb3968572a25a1657a638a701756849695b371a8102903193520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4698278941573538a964aa75395867328769506201401512340, exclude, color 0x28972a8431735a8679245a5364987a341759806901201514320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x027a832496482387793685a94a595103a86936725611647012340,
    color 0x478a330468259a939a8529a7657738a6519672585601142012340,
    color 0x9204334188478a7569a5a7935167a09457589a210612302521430,
    color 0x32796013448758a364a9657988a069457a5937244012102527310,
    color 0x732a90357862592458894764a107298659a816235641163013240,
    color 0x2315a74896748403769a0851a9340a95726827a96513521021430,
    color 0x2399508657a3a35486a9657274aa0673818273940641102412350,
    color 0x41a78039629a95a3a834826473905867a53728190621401512340,
    color 0x2633579118598a37a7862a94870453698498a2565601142042310,
    color 0x376250a4a498489756837691807861549594736a6a12203153420,
    color 0x0428583aa781a3973625967453960574863a92875611942042310,
    color 0x84252038a7933a9675a4987264503a6879597a565611142012340,
    color 0x8275024379a690a569a9633a5135746a064318755641129013420,
    color 0x479210393298753a7584a66585a028367278364506a1104542310,
    color 0x047253a8293a05856a968774623a7684069832755611145042310,
    color 0x4aa330867249859396740728675183760a991a655621142012340,
    color 0x05a73498798283a69a3567254a780a579123569a5621146012340,
    color 0x0aa468933578730486947629a1752a83092315685641156012340,
    color 0x982380657628512a64437964a3709485aa5973410a12701413520,
    color 0x4a28902a26157aa93457686787903586a83175920631401512340,
    color 0x4a920113277859596a678a85229076a35a7486320631104542310,
    color 0x6725068174a998533574a13559a8a971064389a74312263021850,
    color 0x29a38075975865343a94789252602398a1832a760641107412350,
    color 0x5497461379386085386a069a52a70639883a5794a812214024310,
    color 0x21a483a945927a94563607782197564a86a374955602513013420,
    color 0x3658201a72075968499468a487594683083567414912231031520,
    color 0x28a703129683945746642879a3068719595381670641502152340,
    color 0x1504383a87907447627692a86834a6150679458a5621259013420,
    color 0x89032727966593365878a5a84105687a992715865641142012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2096 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2096] treecertify1096_2096 (by decide +kernel)

private def treecertify1096_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x61b84934756b4072576b302189b75056847a91867912352021430, (packedPaletteRows 22 0x23400d808aa014cc022441520298a04c4226209510248601c240e0615012a6804308298206b00a5101a48292214908)) [(0x4236b175474939bb5836a9b032983078546895b15612672021430, (packedPaletteRows 21 0x158101a80550406600d280690154440621150900822540c2e049501488095340298414b00a5103a4801220e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3798408aa370798b2472b899b5259b705193a65112453023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0493786445861725913392068a7b5b671b69456812352024130, exclude, color 0x90480b93576654a9635672b76aab87598372ab7131201513860, color 0x4ba7809155263a785235749b9a0ab71878b4a98121304234150, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08748153675b3b86349792a8a4926b09a5359386b912671021570, (packedPaletteRows 14 0x2b01035008a0224c012500920218811c300a0494c20b6022ac0294408908)) [(0x0b493183ba766937251a495b87429a04b373247a5615125024310, (packedPaletteRows 14 0x2f8017480ba014ca01e441320268a054301a0890d00a60242c0212410904)), (0x026a865b77a3436935b1b89a14887405b63536a73912752028610, (packedPaletteRows 12 0xad0015080a821322048a02430221093024b8095b402d4408908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x01567638a7980b2384772a9941893a6034b96b9412632021870, color 0x7a8350549ba07862318896bab92365a02469a56113628024310, color 0x01548639a97908638a44134887624a90b76a829721231017630, color 0x0964387554b796958386782b27308549a273565114126023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2396572a8347b9691a430a5b98a78482a511b2575604139012430, (packedPaletteRows 14 0x2310058102c043d401a601128069100c809e280f12088605c11155002a20)) [(0x34a6b79284bab869821601839ba9426397a139a65602148013240, (packedPaletteRows 16 0x3d001e021ea00942079803c501e220f108788114212e088ac8056102b0415500aa20)), (0x40976184375a5646a725823791a5926178a94836b801203123450, (packedPaletteRows 10 0xf100982079010c42221216c8096101b04195016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a1973462435806b528749587161879b53078b565623924014320, (packedPaletteRows 20 0xae005e082aa015480aa1055042a809540239804ca0264413202b890443006089703048095b04295014a20)) [(0x8143b458267a0647594390a7315b92087a6a87926a21351012450, (packedPaletteRows 17 0x7a007c1046042e808528039012441122053090b8425c112e049701466402301195016a20))] [exclude, exclude, exclude, exclude, color 0x0547a0b2435b678a3157469936a9b5726b27a78123401612340, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x479a3a8651707438b4502875874026932894b96121351032450, exclude, color 0x32a7859a534b971a8198a745407b9a358953b64021421015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x694b98121238035a38745b614563865a792756b82a01241096340, (packedPaletteRows 15 0x5e802a84134107a015ca02a4411140a89044421e204104458183c04919006a20)) [(0x81443235972b7a46587bb781a2809675b433b84a5601521013420, (packedPaletteRows 15 0x5602230093480994034880a24130c0984804111a0614c80a6104b010d5014a20)), (0x0799b835a342205b82143ab965941ba896018ab55624183013420, (packedPaletteRows 16 0x7e0056201ea00f4807a103d041e808f40299404c809a21150c018094b201d500ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x65391207b98a3439851823678a065847476810a145102462530, exclude, exclude, exclude, color 0x2148a7bab3756467824362ab8a3957147a43840051206513720, exclude, exclude, exclude, exclude, exclude, exclude, color 0x71690a8325742b9864b756340489561387b5995321207413820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4296850337418a6b691578a2736a0398b5698ab30612102523410, (packedPaletteRows 15 0x2680130097420aa025c881a404b14058842c40ae061502498094b2025820ea80)) [(0x429b7a0338416ba7a81587b2935503874ba87a630612102523410, (packedPaletteRows 10 0x1340172029884343016108b04458124b20258212c04)), (0x429637093841b5a864158ab2573a03b57969ab430612102523410, (packedPaletteRows 13 0x98047a8034c01a501122069013c441e205102498094b20258210a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x589643077387b92493268a894078b6a99634b06112102523410, exclude, exclude, color 0x3a0146398367a582925971a67897a8634879606512102523410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4039a3498a7b5627a672b4553775801a93b6a06112402523140, exclude, color 0x03144733758a0b7ba9618958684ba7508ab5356212152023410, exclude, color 0x4098634935872978327b4a7b357061897815606112402523140, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x062a357929a8b03712189456478943678508b5a75631521014320, (packedPaletteRows 10 0x1a900d402b8a01c40ae181304498125320218208c04)) [(0x234b657348260857a290147589a17903a68a54965613625014320, (packedPaletteRows 14 0xb0107420b9805ca02a405309048420c11260615012b68043202d8208c04)), (0x062a2596394780a91718745a74b47a38950b35a95631521014320, (packedPaletteRows 14 0x1a900d4206a0835011a805720288a014480a21070c0b8091320218214c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x073a5a9398480b913149758b7684a950425ba56221531014230, exclude, color 0x489180727439a85165697a39703456916745806321208513420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0285a49a7a08216189457678748963509457a56331521014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a04057b352476b85259364a84ab3286a41741389a26107613250, (packedPaletteRows 14 0x70411808aa405d012a8041104b8425c112e028f01276804308258200c04)) [(0x5092108335a4792a8b871564b4776ba493247b9a6b13205425310, (packedPaletteRows 18 0x2302074800a024c880a404314018900c422a181109098183c092202910128680530825820cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xa795048b109725a76872ba998a4687951056461142612024530, exclude, exclude, color 0x0658693a74a95329183ba94517a06b8431789b9712852027150, exclude, exclude, exclude, exclude, color 0x0a65759204831427824a6b4967481950957ab4912185a067120, exclude, exclude, color 0x5842637358077148a34629a51079456a61a89a9024213613820, color 0x0532647a375474a427b68ba8849076535b83a981b1201a13520, exclude, color 0x0845619206936715637a234267193a8085a3979a21785085120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3709846732574a2519241386b6a198056474a7690851203613520, (packedPaletteRows 17 0x15820bc043d082650152204901445022240511088844440aa0615024b6405b082d8212c04)) [(0x463a37782308429a8b1089a5b2687105a4394ba65651529013420, (packedPaletteRows 16 0xbc0435201a840d4049a013ca00a240710838813c301e1203030b6404b082d8216c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x812743ab782523ab6678041349a47285b528a56051631014230, color 0x924341786054a86736358a25165976408749176102392a21430, exclude, exclude, exclude, color 0x3409ab75857472941a834951b84716822873b89051203123750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0394b2764608749829735a28384957608763b56151521013420, exclude, exclude, color 0x79b28348b754a121287ab658301ab485a765306431207513420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a3485992748bab597229a7b81737089436b8a55614215013420, (packedPaletteRows 12 0xad005e080302095003a401d00aa440d20268813c112e048d012)) [(0x0192489a74a3a6965783298051b728520973257a5631541012340, (packedPaletteRows 13 0x178084a8035081e500d2209901244812210f0c0884244111a060d024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x03a741984899b52861364577968076b95b67865123124024310, exclude, exclude, color 0x0b3954aa89227b841b213805a4763a5b736b956921541013240, exclude, color 0x041a4783ba7564926ba6184a9b80271a7b29368231206913740, exclude, color 0x016497582536958b228b041a7448b5767486556331271014320, exclude, exclude, exclude, color 0x3489787a35a47486512635b658a4b618b346706201207513420, exclude, color 0x0b3982772a564b4578a90812738b3095ab45756341521013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a743296492a6a72719510688ab956430a7b43755631521013420, (packedPaletteRows 8 0x8c045500ae404710848604c11260297012)) [(0x0b84483b637292b15976a798275394057b6756935621651013420, (packedPaletteRows 12 0x1a105d00a2501120248a024482a2209102a8480c0c2a0295012)), (0x089a4253a83428bb962a30286b973b6904a198b55614a61013420, (packedPaletteRows 11 0x3e0112a00f404b9103c411e108f044b8183c091e0287012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a384345bb2a8516a10672736985704347a6856721651013420, exclude, exclude, exclude, color 0x7b983ba46a076a24941539b402a639872937838106321721640, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x759a43628627089239307a48b811980a765a46796b12314054230, (packedPaletteRows 8 0x4c803e02168051280b8841c24061085024)) [(0x0437729428391a795bb5a04869884735ba9ab8515613521014320, (packedPaletteRows 13 0x178100c021520228089402391054809e240f11068843c40ae1211044)), (0x3416b80a6b945619b324a158759096487538b359a712302524610, (packedPaletteRows 11 0x1e200300854104a014c88224057140b8883c422e2085030))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x874320896a753b6b9215a9baa704b69369a780a112302634710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0487a8456b87a162584ab63b16a0358776b5359321402723140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x956710638b0967528a2b8793a8bb675389034586431231202b510, (packedPaletteRows 6 0x274013808ba023488062403108)) [(0x02781542344a9936a88673ab54967a0b859b8965a912301571230, (packedPaletteRows 11 0x15080a809740239403c881e4043110188144241a1089044)), (0xa0579864362178621319854775b407a569369872b413402325610, (packedPaletteRows 10 0x2b4015820ac08560202a01330059014c50262109024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x794820b5a8a31691a46b5854048365b9653a856321621014320, exclude, color 0x09a7604387562351785239b6498b59674758659112302628130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x678976035ba7a19643b624951053497a573298a024312415760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a7736328b642569a39805192b4835a0768a4975641521013420, (packedPaletteRows 10 0x2b400d28078a014481e2111102b8605c11120487012)) [(0x198702754ab92482ba325b96298a014b5986b95a5634a13013420, (packedPaletteRows 15 0xe080701158047a403500a250092206901045002220d10278601c241e1087012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xa16828769574268a5724859b9a59a6133746a90031207513620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08729a57a41846265b73ab26a4186b5936a5856431523013420, exclude, color 0x073b92795a6b451b219703862a85407a9b47556341521013420, color 0x089952846ba964a727635327459b76807634956131521013420, color 0x35a07a682764783846935985409875622794a69121301412730, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x19426503aa82485736894a16753977529a8875496502a31014230,
    color 0x26934408934a957a578387a162516a07645721a90618302521430,
    color 0x42789013a8977533a6190a825649346a087a83796512162024310,
    color 0xa26695103438687a54487a923590398756198a737012402123640,
    color 0x026854395a94a033987a937862786671589405644112412026530,
    color 0x3104257a8937564278949843256a84957167689aa601203513720,
    color 0x02869574a397864941521a3987247a05986743855631521013420,
    color 0x910847956389564785212754a5426401798437890a31203623150,
    color 0x09138734498a2a725956283a7a983a06947a75696514612023410,
    color 0x194a672328746325784a165959480359a67765986503821014320,
    color 0x37274058983a076a18962a6975693851a49709285614a32012430,
    color 0x2598a304376265464795328a8a9048657917a9844011203713620,
    color 0xa973804a565644617212397a387640537987a9350921201513620,
    color 0x74890935a75648216714732aa6403689745934566a21201513820,
    color 0x038948a2a524269917653780626297a93804557956145a1013420,
    color 0x0778824929831a761253a510494a7465078964575633521014320,
    color 0x87433029a4687a925467a539628093456a79a7685611521013420,
    color 0x57286407a2597546a93a426893880937651485a90911204613720,
    color 0x094178053651725a796423589a6867a431936847a712402326150,
    color 0x4a98733945a076517410896a728037a8495894535621521013420,
    color 0x3a877842439aa966473515602992a235718285675601546012340,
    color 0x74378029a3980a44516719a3586983567a068a475621521013420,
    color 0x82982a943947752671583682a5741706a95156375604613013420,
    color 0x3556240968a7754746a3675887a09482651481399012103213470,
    color 0x7a890397565172685435264797a4805369163489a412402123870,
    color 0x0997547538574846a112869546a2870169464283a031203123750,
    color 0x432074a5286a98267978a365976098547a131a895614523013420,
    color 0x25082367a487932786a0492579a9a348017497565613516014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2114 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2114] treecertify1096_2114 (by decide +kernel)

private def treecertify1096_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7b263156848a3a78b3190475a4b9a43282a743865610125024310, (packedPaletteRows 19 0x3e801f040f808ba405d0426809740269403488022213084980a2b40258050b00b5104a80a5240a902)) [(0x36749958aa537b812a860475b8123467884273565610925024310, (packedPaletteRows 16 0x3c105e0206840928019104c4802221310498813c302a1094c20b60152c0254412a02))] [exclude, color 0x4099a7568a4b97236b458091a7b91335471ab60216325135420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x04965437753a08281a99857a8769503728a9456113624024310, exclude, exclude, color 0x4b26583498a73718604752aba70b2889a35b656113529024310, color 0x365a1b388a9a95928167405b8a2946389258656410125024310, exclude, exclude, color 0x375a936abab5b216a047597442637824b357656110625024310, exclude, exclude, exclude, exclude, exclude, color 0x34175347b7bab26810a65294a2763868b4a5756810125024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43862b757b949618761305b869a34149852258b4561023b024130, (packedPaletteRows 17 0x158083a400d011e500d202b89004442a210f0c078483c21260852c80a6105304295004a20)) [(0x43862b74879a9817a1930ba648a3914a627267a95610238024130, (packedPaletteRows 16 0x4c045d400e901730069105c502e2401110b8845c410a024ac8056102b0415500aa20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0736a424957b81136899587328b569087156458212304164a30, exclude, color 0x3782069143a6754856a586779398472aa472956210a31021430, color 0x054b745316aa0927a8a397559b9725b06a97227134213083410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x218873a4a469967b37250a5b8647b83a2653a7845610215024310, (packedPaletteRows 19 0x5e080b00434801a101cc022440d20238a004442a1813042780a2320218412c1096014aa00d4416a02)) [(0x21487386ba94973a83b5097b5647b46286b5a9825610215024310, (packedPaletteRows 22 0xb40034801a1035008e6011280a89004440e2087102b8603c211a0855030781253200d8408c1046013aa01d4406a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa426b0b356837a281757a8b87863a59375a6456110524024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1427a7873a99328b2360ab489496176984ba15632016a014320, color 0x187304869a43529732aa9814a97364846a37556220165014320, exclude, exclude, color 0x049a7387648562a857530a11a8647987134a656231625013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a8b92654a379866421937b812709487685163795601523013420, (packedPaletteRows 17 0x17a00aa8025202a8415410aa025500ae6009280b9104480921806c8046105b00a55008a20)) [(0xb124a267a39b9a687b94635179b04375834a15b95601526013420, (packedPaletteRows 18 0x230411420494044880e4053140289014422a121508468183404899004c2086011aa0294410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x491273a3864657734568512a970745a65264756102831021430, color 0x638197624630978195372569a5517857482a1a5403142082360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3148b0b49735a68487725ab9b852974586a728535610213023410, (packedPaletteRows 13 0x138801a403500a6500d20208884c300a048d01256082300955012a02)) [(0x0738a35ba84590648617b635b2a2687b0652748a5614123023410, (packedPaletteRows 17 0x178087a8055201e840922098a01c40a61803090a8424c108a0492c8096081b00a55012a02)), (0x07b893949581a06467183675b752573806243b795614126023410, (packedPaletteRows 14 0xa8091300890154500e21130c0984254108a0494c8036081300955006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x39417394815a8bb627025a969ab9a625a871356012543023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3542976143bb45a49706589b6b8973786352956210185023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x739a02492b5846715b78937a62ba58674956a35b5640213013420, (packedPaletteRows 15 0xe081f01074801a1045010a501522008885c42261203024880a4c04a59010c10)) [(0x23980a65745993a618a2b74829a8741935a174565630216014320, (packedPaletteRows 15 0x5e040e8417410794004441e181709078424c10ae0617014b8095340159016c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x80169844398357753a6276318a675706294659a124201521430, color 0x8526b78268446337b5a0a3419a4247659635873110123058620, exclude, exclude, color 0x031734849a6897794286a35a566708299856756124213023410, color 0x61347653a27982b63048ab9ab99ab417574b27921043201a630, exclude, exclude, color 0x067397a438029287639a481a874b86a012ab756241369014230, color 0x84ba3683a295b82b8674690737196724184659712031a014230, exclude, exclude, exclude, exclude, color 0x1389538460796a92340a671a54760a8995a6856242831014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x869b247aa73476b3b805298641b9136541a465975620817014320, (packedPaletteRows 13 0x11802aa405c808a2801110288454302a121308498121b20158214c02)) [(0x1a983476234bb2996a0529877ab6185b447b35865620519014320, (packedPaletteRows 15 0xe02070047500aa4055042a809540249011c500e2401110388234210d9012c02)), (0x968802ba2534367b184ba962a451948a571493585630216014320, (packedPaletteRows 14 0x2710138087c0135081a8045280790104441e205702478093b4015900ec10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1474392ba3a87980b867aa8986b3196a1b79456230214014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x801a57ab346377a69226b054b489746181b576494920215815720, (packedPaletteRows 12 0x5c8046082300474809a025480a6208709038421b080d8206c02)) [(0xa875265b346471867a0439529b7ba864771b93584920213013620, (packedPaletteRows 14 0x2b0215808ac01452006840b22008885c211a0843024b80a2b400d8202c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x23190a4ba775863a7589149187942668275a456130625024310, color 0x87394a84635a2a946025983a536475817254656110872021430, exclude, color 0x2a1437b7989359386075482436847998435b665160215024310, exclude, color 0x32870a4470756495a6938973836970a2935676511412a023410, color 0x78398763576a17526934854a1a4690452a917a9012653023180, exclude, exclude, color 0x3209387b7a789a241a8955469804b7a75b49306125103453210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9718053286b391a9b22769a84566a8534a8497615640251014320, (packedPaletteRows 16 0x3c404e020e900f4207a021ca02a405714008885440ae181504268125b202d8206c02)) [(0x13a9b2628776a2841907639aa988974614376a985640123013420, (packedPaletteRows 14 0x700575003a405c502e2401110b8845c412e204904256402b0815820ac02)), (0x72364ab4838529a153054972a9b197ab631576b85620614014320, (packedPaletteRows 14 0x1f80178807c103e022e900d28069104450022209102b8481c10a19016c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4377a43a88676a193028765985598a256a81956110236024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72326489105659a81640973a5897a5683647586101324534120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x296703a87a3445635694b17928a92827916126755640135012430, (packedPaletteRows 10 0x2f02174108a020c8082221709088425c0c2e0297012)) [(0x75b5629a28374058b49306a842a971b5679364759413214016320, (packedPaletteRows 11 0x6042b010d5005a105cc00a501122039013442060481014)), (0xa69426755b378b47548908932617a45861736475b910213013420, (packedPaletteRows 12 0xad0016402b1015820ac0814c026501320228900444161811042))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x763457a219798a48a230689358a4a4281756459120316067230, color 0x85a427315323482a4684061a3b958b59689729b0162510618a0, exclude, exclude, exclude, color 0x827b6b8ba398124a340826797167a18936475a401361407b320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb728346995874a689a520726a7b1b547861948755630513013420, (packedPaletteRows 13 0x5a00bc405e082b01178021a02348082220710298604c24261083024)) [(0x268437299b75146a84750b86b9a7384b545816735610526013420, (packedPaletteRows 16 0x3c8016200b04058089a4055080e601522008881c422618130909842540c2a048f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3b872a5453ba79782499ba52a367b319436b756014521013420, exclude, exclude, color 0x067a39441382078a63867a9787a920975268a56124193023410, color 0x2418a7264578978360892a95739a1683a6417563106a4014320, exclude, exclude, color 0x5b891a33504774826284a87ba40617692b71546102965725180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x762304a78b399273a9ba2846a2b173685489b6a75610814014320, (packedPaletteRows 8 0x7c045d04128045280291004442e0617014)) [(0x2b8374864a599533b2082976a9b1736856b95a745610614014320, (packedPaletteRows 13 0x5a007c8016200b0109480ba085d011e601128089013c4802220f108)), (0x489623073b4a64972809752a15659a7b8b864973a710213513420, (packedPaletteRows 11 0x16400e901740299105c80ae204d0c058425c10960497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x843a01a778bab5298b745529923a7874b853a65130124024310, exclude, exclude, color 0x67423575748a4695889603a156a9673486972b8210213013450, exclude, exclude, exclude, color 0x862539732586765573019948b46728468925ba9110243043610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0674a2964a8b1897140a68529a6875485371956323921014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa0697694359574b27a25814653bb7065317523b98012401321740, (packedPaletteRows 10 0x2b4009820ac0856022b005740469011c302e1097014)) [(0x46980a7436ab7729a3b70548839286543192b83a5b10421321670, (packedPaletteRows 13 0x98026a105d041a804130099403c880620550c0b8485c0c2e0283012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39140b483665aa7684718a952568a9516b95a8435620123013420, (packedPaletteRows 13 0x15820bc01252026840f410ba010c8082220f090484234109e028f012)) [(0x1649ba97b2783289360a7281ab48a967434187a95630261014320, (packedPaletteRows 11 0x160822808d402b98024a02e281712008885c412e20530c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0a47bb9759013821a7198452285a7085b397a56143529024310, exclude, exclude, exclude, exclude, color 0x27a4761a49b86480891273568597a6578926aa9104152652410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x826740a9135aa7837498921376596a458417852a6510352021430,
    color 0x473a751689a60952893a04758a432047892543a66516125024310,
    color 0x038a9437269468a25957a08612a76851991485a36524513013420,
    color 0x058734a64791975821933a4067a95279a65628a96511324024130,
    color 0x182a673248935823967a7045a22a9a78694786a16503194014320,
    color 0x2713839449a6a535a678068752494673a8752a696510215024310,
    color 0x9845a83932a6a244712a327826717589671684956500513013420,
    color 0x036793744a1826978558297aa1889052692465736514513023410,
    color 0x2719745a36249a835910a2874a684756959683146503861014320,
    color 0x13490256736a58426187a7892598a8a4593a73966540217013420,
    color 0x24130468879539a82aa975469a27a369156397186510824014320,
    color 0x5069687434397728a181905394342a6572a37564a710128524610,
    color 0x031925274aa866a98783609275a97681a18a63975644213013420,
    color 0x85420163934674854378397a526a928719668594a710215026830,
    color 0x463203785a377492796aa98265986948781495a3651051a013420,
    color 0x7a8408936952427124755a38a373764a991364575620615013420,
    color 0x2a9809473164458758738a96561a7654284923656510213023410,
    color 0x7604418a36597a24758590416932765839a287163810a21526740,
    color 0x1aa745653979893816086a474273487a589743615620126014320,
    color 0x0587a0643285986497a22831967a9695187463755614203173420,
    color 0x356a098443a75698275178935a520a891a6497129014203123450,
    color 0x2a74956a4298a7668714135989234075817358465601526013420,
    share 0x75b328676a854a74633620b59b489537a541ab87a710312012860 (packedPaletteRows 0 0x0),
    color 0x3a29630846847a584146253994709a561786591a5012503123840,
    color 0x3778828a4329695a1742569869519a760a46937156031a4014320,
    color 0x1702487935a7848269819a652536854a794576135630621013420,
    color 0xa10a3869a43788793614795a45294531873594a65620126014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2116 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2116] treecertify1096_2116 (by decide +kernel)

private def treecertify1096_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x807935981a646a7a56422a1789b9635087678a936012301231540, (packedPaletteRows 14 0x1308118208c042cc026500f20248a05c4212180702428095b08118206a20)) [(0x8037a4561a52576a7638b612743b9980b5a57ba36012401231540, (packedPaletteRows 18 0x2340118408c0846022e8213404498054482e221709098221410ae0613024980a4b08258212a20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5173456a6926758935443091778293a6987a260012481231540, exclude, exclude, exclude, exclude, exclude, color 0x3978789847ab5946b0612b749615069a2b6796051234b231540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x825a41484960b57638b970165ab3706489761a835621325031420, (packedPaletteRows 15 0x56802700454802a1054a026404f11048604c109e061301256102b008d4408a02)) [(0x725a814749604b763895801657b37064b9a6b8535621325031420, (packedPaletteRows 15 0x3e008a9005420198024a02a440310288484c10a20293012b61053008d4416a02))] [exclude, exclude, exclude, color 0x0a157b82748469372949085649508bb84793156321523031420, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x413a57b247894a3724a70b158987bab8a153956021523031420, exclude, color 0x39a0b0747a29858b2b0352485860977519438a4121413537920, color 0x4257341a9b9568a95801a73937ba4917ba94556021325031420, exclude, exclude, exclude, exclude, color 0x9062059a2b5b237a95341689223ba96737465b5164701471320, color 0x077426918aa854391848350769807965237ba56412316032410, color 0x3784056a274a79256980953698407a78a315656121325031420, exclude, exclude, color 0x479a172b560425976a047316068745b3a54161b321b23053920, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b09a847a83642732781529615a065847485691a2931302165430, (packedPaletteRows 18 0x2f800d8407c043e00aea015480ba105d042e809740299102480a22101104a8602c2429440ca02)) [(0x379a72095a86834b5361123996806574842817568041102462530, (packedPaletteRows 17 0x7a00bc101e0216900f4207a0854c0165015220a9015c482e061702456104b00954416a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x357a0028b914b7a8321a0b576457a40b825879349812193b35210, (packedPaletteRows 12 0x3c083602168095300a91054809a21090c02821330419804aa02)) [(0xb9716207568358a4b97a54136450a9456a8326798012103436210, (packedPaletteRows 16 0x9e005e800f0817810bc045e008aa013480594054808a281510278483c0c1e0286c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x820a556764564134994128b4789b53138279669012301732540, exclude, color 0x3152946a9570149ba6ab364558b9648b649354a021283035120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41593604a87298a2533841597690758465291867b071302621a30, (packedPaletteRows 15 0x4e80130109802aa4054a022440d120a8601c24160854c20b6084b00a94416a02)) [(0x8a7b92084b295563a93217a815608574973941856a41203531420, (packedPaletteRows 13 0x17a008c045540129015404aa015cc02e440f20228904c3019840ca20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x84307026989532798201975567a650485847379141263531420, color 0x410635182a5496a27297453a7967ba3597a617a021305431620, color 0xa372b89ba897896ab0217635695a7878516b956101253031420, color 0x367863949257928714085a56057846781549319201213453720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x839628754b47795862493ab90758466594138b4101253031720, color 0x7542036685a997880953658996205736a91722a141213073480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x014a375b837b91a9571a48b0526392980ba7a4595621234024130, (packedPaletteRows 12 0xbc20452006805128099101c481a21110c048483c109e0250c10)) [(0x589a78094a7631b3b58427439114b0758269ba58b021203127540, (packedPaletteRows 12 0x6c2045200e8409280a91034501e210f1024860341099a00cc20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x03526a958a98566498347209173270a5a674889112134042630, exclude, color 0xb10839a7853846a641843a765b056728471a69a521204625130, exclude, exclude, exclude, exclude, color 0x97480697a374471a32634893ab0568278691ab0121204826130, exclude, color 0x0754532a5728ab342a7864015b31806a6ab4779112634061230, color 0x069435669a1523743597a48a915708263a8798a221403176540, exclude, exclude, color 0x45907346193573958273481b69085726571b9ab621204126530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b78708935aa9b829402139a6519a508b184ba275631352021430, (packedPaletteRows 11 0x5f001308174802a103cc006404f140789034421e2084c10)) [(0xa24b180479535265364789b196a0758466b587438021103637520, (packedPaletteRows 12 0xae001e102b0213808ac0115200a820330079400c40921216c02)), (0x06413786835291a71ba89065b3a4b50a2952a48b5621538024130, (packedPaletteRows 14 0x2b02178086a1055041a808d40219011c4826204f030781224051da008c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x869950475678a7635124924108a93746a39287a112305234610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x093638ba7497582796281095a717b50a615629875641238021430, (packedPaletteRows 13 0x158089a0234a0064047120388424302e1209044482114050d840ac02)) [(0x0a21b59b849a5237b838107567289704a75431895641325031420, (packedPaletteRows 16 0xae0055202a8411404aa014ca01e4057140b88834422e209710248603c108e0290c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0132b97a496b248a89025b7a867a3b35ab98156741239031420, exclude, exclude, exclude, color 0x023b874b495a23587805a97287a04ba5b718956141325031420, exclude, exclude, color 0x9012573a5476359871692a87068745547618365421203831420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04941b76a8389a4275833a10b6b69768049614b85821372021430, (packedPaletteRows 8 0x3c08552026501322099010c421a0845030)) [(0x867437b994bb906a356420713915609a4764157b5621352021430, (packedPaletteRows 12 0x8d0046402308118208c0846022a8407300794054882e0885030)), (0x04342875786a54916593b7263a69a560749829659a12381012430, (packedPaletteRows 15 0x1e800308018104a405d041e5017110288454302e1215044a8210c0c2e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x06987035b7748131946237598459a549715648b126302125630, exclude, exclude, exclude, color 0x08589744512489a69319082a7674508693a6565123172023410, color 0x042347658986175833520a68a97680496a29896a12371012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x793b03154b8b847a684b679315680957b24718655021302621430, (packedPaletteRows 14 0x1f40158207c042520268413402394054882a240d0902821540c2a048d014)) [(0x0817431839b950a28347b97569a7ab490a4b95285621732021430, (packedPaletteRows 8 0xac012540229011404190134422e0615012)), (0x27430498369a8548b2a361751565076499641a72b7a1302521430, (packedPaletteRows 10 0x320058409c013d082a1807090a8224c109a0611024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a88574643273bb2a76b05894656b043135624a4912817016280, (packedPaletteRows 9 0x15a00a9405c8826210f09058223c0c16048f012)) [(0x094775a16835847b83863b45a48350b4a23756a11921126026780, (packedPaletteRows 14 0x30801810ac044d401a90134109a024d00ae440920278903c41161807044)), (0x0497756a8961803a395634b7648283460b3541683921725025170, (packedPaletteRows 10 0x2f0049480ba0144a026405710258485c10aa0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65b278349492b8a2612734a9ab908574615943ab9401603763120, (packedPaletteRows 15 0x46081b004b4805a102d04068057300b9100c809e240f10878811424060851030)) [(0x349782b6859472834b627159156a8765b749b5380601203531420, (packedPaletteRows 14 0xf02094804a024cc0265011140888454412e1815044681854092a028d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x68437369246752a8389a7ba50785467516482ab101302521430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa023476584617258579a961498469083743879a55021305136a20,
    color 0x5803207a95646a96527321489a464893516745894821307137620,
    color 0xa24390548757284938a60713926574a90788679a5611362021430,
    color 0x4a2153183597a4867945908a738964925287a9515601327021430,
    color 0x3286a048a7985949734209176a249a78574a16385611623031420,
    color 0x063978414923a08728469173a5787549014569785621253031420,
    color 0x041823753599a0878429687a56a7a9620a8974536514213023410,
    color 0xa63420a77985a172a9384125864075846598137a9421103563720,
    color 0x8427306aa747a4923a9509813695865904a497625611352021430,
    color 0x0827389697a6a4835779103215aa6509824a81965641352021430,
    color 0x86045a985921636a72152748794a80793437a6890721305135620,
    color 0x0937864588a477249a2910a3657a79058348a5975611253031420,
    color 0x06a7845354635976934123708598a786029287644a11215028630,
    color 0x0975143a389679a8254628a069a3785a79a725415641236021430,
    color 0x3aa90418673465992863798a156807a455897a267021302521430,
    color 0x34250934a6870598a79782565164a86908659a436a12213013470,
    color 0x5036089458a166489719a24343596a357725a698a721702132640,
    color 0x3249489a66a58267a387913515658794aa8619427001302521430,
    color 0x2487306a65409474386978123a957a98650a25865612351012430,
    color 0x83a4384979559069578660528150178494762a132612273013450,
    color 0x249813766a737497a9358a32a9845086785149265601652021430,
    color 0x8567a0795934831a2506327494674103a231a4983912258087150,
    color 0xa943048936854972a36a71581565076498641a927021302521430,
    color 0x407498685295415237a2613898a076845865a4195a31302126430,
    color 0x837096957094aa562328a1673786758901248a79564123a021430,
    color 0x7a0498384405a69a53a361581569578405841a628621392021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2180 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2180] treecertify1096_2180 (by decide +kernel)

private def treecertify1096_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x043642597188906978241a76b5838769450a657b5612231031420, (packedPaletteRows 13 0x178084a404d0812804f280a9015c4222085303038121b082d808ea20)) [(0x064839521a43978278a4b103758483a9057ab7485612251031420, (packedPaletteRows 16 0x6a8035201a840d4106a023500a6601312098884c420e0857030b80a54049d8414a20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x87443082560a279a66193364a53746809673a5a112281034720, color 0x423a556641108bb8127874679279a6353675a56012a34034120, exclude, exclude, exclude, color 0x0b4a3591789b9724b81a37584897a3503874956212a51031420, exclude, color 0x01432a9978790478469838564865a3903568a56a12251031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a58a194b6979ba3871604756784276989487a565601125024310, (packedPaletteRows 17 0x58202c041600ae9007420aa085501225007220389024210e0493012b6101b00a94406a02)) [(0x473178596a5a837b296104759a6269578352a4965601124024310, (packedPaletteRows 19 0x5e08270111500ba103d00a2601722039015450222411108888134302a0897030b8121b082d804ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4326591a8bb08518b37a2794874a5b2748b3956031172024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x509b81b77a49768a371426083843920ba46895a76021135235410, (packedPaletteRows 17 0xbc00bd005608128057280a9105c80aa241110498603c2112084503028094b0811808ca02)) [(0x72589975b4a064848a713609a1a08793553846176021326135420, (packedPaletteRows 15 0x3e101304135002a4015082e5013102b8605c21120496c20b6025b00ad4406a02)), (0x50ab915676a974ba371b2b0638b39204a4697a256021135235410, (packedPaletteRows 16 0x8c022600a280894024901444126180f0848822140c22049101486104300a14410a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x35607898a45ba8925970bb7401923a194b7a520421385137480, exclude, exclude, exclude, color 0x698558b9a4927a3482a093094b7528437ba8550121136236410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0637428595149a78461a09b59a8964035372a4585612132032410, (packedPaletteRows 14 0x2f01158046a4035041a804f30099403c882e2115084a8125b011d8054a02)) [(0x07394296168490a8ab68a9b58a84b9630372a4855612132032410, (packedPaletteRows 14 0x2f01158047a803d201e840f4107a020ca02640490c068183404ad804ea02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3906a57724496aa78548987426a097135692708121305135240, color 0x0832469a5638049a8b98665b9b8650471a59356121253031420, exclude, color 0xa892556b7130456b93a4b878a29b56532476997012173032510, color 0x423b597a188b8ba7a45398105b793897812ab56012432032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b2a91756a7357361a04659a847539a2825389675601126024310, (packedPaletteRows 16 0x8e004608130097500ba405d082e8217404ba0154809220870c0484204050d4408a02)) [(0x892a5139674733768a0465ba54357a92829a34575601126024310, (packedPaletteRows 17 0x11c008c0426012300534809a104d04066003120b8843430020296c20b6025b009d4416a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x84234592baa779a5297b35780317954aa97b56510132b031420, exclude, exclude, color 0x28578a1a3964146a9985a79625803a394587647031124025310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0263159a846983a63714580974247a6508ba3864b921179072610, (packedPaletteRows 12 0x2a4015040a80872809860241126084b03058092b402d8414c04)) [(0x0571356a4b3b896a38b1928574226a0547b69b5a8921178072610, (packedPaletteRows 15 0x6102b04075004a4024a00e280711038841c410e204508498184c050d8414c04)), (0x05613574498980a734a22398648871a2490b8134a9212530b1750, (packedPaletteRows 10 0x16900b420ba013c881a2113042b809334019840cc04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x257749b9344905b260835a873068b749845b765131125023410, exclude, exclude, exclude, color 0x8a2454689a03398a604752786093a5287398656151124024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b66157a94b489a3847289a4327a036b4839462a5921138027610, (packedPaletteRows 15 0x5f00030815808ba801d082e8217402198034a006241308478092b40298086c02)) [(0x056b85a443a7819ab969b51439740ba32238965a3921236026810, (packedPaletteRows 12 0xc202d20168091300b9013c5022241110448603c10a9a00ec04)), (0x0867152b2a6684b37a5478943b730426aa3b46724921138085610, (packedPaletteRows 16 0xc205e012b004b4108a010cc01e501520218904c422a0857024580a2c0495a016c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082b13793697893518a7024563865a07927a69385641152024310, (packedPaletteRows 10 0x1e5013220b90154441a1805042a8185b082d8094c02)) [(0xa7b915348073623879b9068566037985449638275641152024310, (packedPaletteRows 16 0xae0056100b0411808ac0256009e900542018905c440a0617014b80943082d8096c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0723854a497683a729605275a85690436958765141321031420, color 0x298156780763893714b02a5706b857734682956341152024310, color 0x04728ba65a673561979b2992075ba66b3749aa8131204524310, exclude, exclude, color 0x862ab9a89b1a5982457457378945607b9562856041162024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a8854263717a4438b6ba0794726b380a434b865912631012870, (packedPaletteRows 5 0x15a002a0234a02a4053108)) [(0x0648752a543174ab35989831a4b26a0897b379848912351012750, (packedPaletteRows 8 0xc205e082b010d5006a4035081a8209220)), (0x091845a75468703235466397b41a6139480738943921652021850, (packedPaletteRows 12 0xbc045601268403202b88444302a1095044281854092a028d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b3387594749a627349694b841a0b76575b163a5621529021340, (packedPaletteRows 8 0xbd0006101a8217300388254212a048f012)) [(0x4a6390613ba89571237b0475b7a736a9828754365651124024310, (packedPaletteRows 13 0x178089a8055082a82054029980348822281311098844c40a21801014)), (0x4892307574a078b68534ba9219b2a95b0a5b71385631248021340, (packedPaletteRows 11 0x26022b00514806a10348826404d120784254109a060d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x85a09486957416945476374a32517863891a2a7201306132540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0868154396447a3b267a0354b2638a094a3752863912217075810, (packedPaletteRows 10 0x2b005148099405c882a4043108986024109e0617024)) [(0x0a47257698568b7ba91b065433698a075835ba197912231015820, (packedPaletteRows 11 0x55040e80853004940248812404512068601c211a0847024)), (0x0b572543978789442a1308a463658b07483647156912261015720, (packedPaletteRows 9 0x15808ba804d202e821140259401c210e0887024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x943708b2a88b4674aa67368503765a8b4b67856121321031420, color 0x0a2650a574672b798189b3478b9a579347615b9412901514a20, exclude, color 0x042860aa751784b4267645758b63a483567b159312201316820, exclude, color 0x08a765314b83b6453a76413560ab84732584649212712075810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a821bb3a3978738156b02958287350ba4753a285641154024310, (packedPaletteRows 10 0x2a840d4102a023c881a2213108b860340c1a0289012)) [(0x076219b3839869381549028572863507ba7536285641154024310, (packedPaletteRows 13 0x158027a403d040a8095402b94034882a4055102b8605410a60489012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x079314ba29081738a8ab2b57827a50a28753456341154024310, exclude, exclude, color 0x26873a967084529076a39543a05689985472356141152023410, color 0x06b287a99b87516489225ba8b76290932658756141754024310, exclude, exclude, exclude, color 0x023ab969a3971634608b59389b602a823a6b956141824024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9644805915678137a638a2864520746897a39245a021103235710,
    color 0x0423498a278974678652a5035a783a59047697a86511321031420,
    color 0x3876459175898061269804752a6039a78a9273565641125024310,
    color 0x824a595793803a7721984a057608359a73a764895611624024310,
    color 0x48398751a433a9712a786565a2073586a792a4585601124024310,
    color 0x02748395946a90748a738656a8256a4903a694856511123023410,
    color 0xa933745978685621a30475298402693788574a965611625024310,
    color 0x082574134a639856a39529a4a7693508a76879255611472021340,
    color 0x37a86419a37890629a047597820659378452a3765611524024310,
    color 0x4398806149a7612a74025675a63825097567a928a721134035910,
    color 0x8235094a61a6362781047597474659038a954876563182a024310,
    color 0x9081a56259a473824759341a76868a01537374650a12204371920,
    color 0x03359a147868905645934678a7885967012786355621421021340,
    color 0x056a14383a5790883916a5a29286793a097235685641124024310,
    share 0x73ab1a56874380521b0475b482094367845b73965661125024310 (packedPaletteRows 4 0x9d004e401f080f808),
    color 0x8a64095851376326744328a56760a481557891a69021403135720,
    color 0x85690146703a5127867a459a72748a630a4835765631125024310,
    color 0x5667901249a08572374a8a46346a5386490857697912231031520,
    color 0x236948a18933a65126877405a5975a938945a3865601124024310,
    color 0x34960a5267a807323176a845879635a8047a39565812214014320,
    color 0x655a70293478756943076aa84931850642483a954612312012970,
    color 0x6793a4913866718253450785772359a682a478565601124024310,
    color 0x251884976836aa237146757a9349a876067a35985601125024310,
    color 0x1a078337a90166531aa5627848245937023679a45641286024310,
    color 0x7a17393a480569821a6807a5402567a34236587a5641128024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2192 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2192] treecertify1096_2192 (by decide +kernel)

private def treecertify1096_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x013847a2681b0957a8482973275a956b7103498a5612953034120, (packedPaletteRows 14 0x2b008d480798034a02e2809110484854212a0887042480a5b082d8214a20)) [(0x09473278456a015829682497876391576a0b69735612354034120, (packedPaletteRows 13 0x1740219105c80aa2805108a821340c0e0497012b61053042d8086a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x01a4308ab5563682498471a645756ab3726858b212301731240, exclude, exclude, color 0x0732507584b87498416a368446a579823b875a9121203635710, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04234a779a9835712a820498769587a3658a756112354034120, color 0x04237aba74b98729592b395838509a474b78a56112351031420, color 0xb75a081397759ba9236858692507a68b6584aa0131203623710, exclude, color 0x0413a7a96085162a92483278387561904589656912354034120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x013b9a977b486284a53570a162b92507847a53b95641523023410, (packedPaletteRows 13 0x17a001a805c8822281510838484c2126088904298124308298050a20)) [(0x3079481bb9756a981412634545964572926385477a01203523810, (packedPaletteRows 14 0x2e9015420a9101480a22815120b84834212a060d02476105b042d804ca02)), (0xb08938a463b5642ba92a5b977913647811596348a701205153420, (packedPaletteRows 12 0x4c105e022f0049420898044500a220f10828481c0509440ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x346585471386923a8012386297a892457965a65104a91021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x356b6894b54198a9a7153a92836ab228a3b9605102105236410, exclude, color 0x258a4696a79b574380173893657938a6947a2a3104251021450, color 0x859a1a3486566291779185aa399782276854304301205723610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x095b418982a4aa8314671095723a640983946b525621635032410, (packedPaletteRows 10 0x2f401582089405c881a120d030b6103b04298090a20)) [(0x3257b61a4698097864a87951509458a36b4958631621321035420, (packedPaletteRows 20 0x3d0056040300854802a1055042e804f30049403c80ae2055090b821540c020295012a6105300ad4408a02)), (0xa253b078465b684971981ba656745b83073869451621321035420, (packedPaletteRows 17 0x15c00ad005608270215804ac0115200a840928008a04c241e085301478094b08114416a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x365a973ba24b97146896358029465b24b6a9116021351052430, color 0xa64535742a086a43b7058970968534871b46ab8121321037620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28997ba81ba063a2b95684ab240356789681435a7513421041320, (packedPaletteRows 14 0x13008d8025a084ca00e440d20208a05c412e204b09058184b00994408a02)) [(0x9374386a78567a41b51ab8b21082349752547b865601526023410, (packedPaletteRows 16 0x9e004e802704138089c011d200e8207402498044421e1201044a8125b012d4406a02))] [exclude, exclude, exclude, exclude, color 0x839140ba742863a1698b497083695459486b206253102524310, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x342788596aa74a961b7273093a74b58a74b6956101526023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7507689ba150328180b6949783b596a49635a722012132634510, (packedPaletteRows 16 0xad00560413010f4807a103d041e8093402b940244222109104498215b01118048a02)) [(0x51a964b5a5430738039a7bb72890765242b4a9766012613234510, (packedPaletteRows 18 0x23008b8021a403d082280932807910244222209108488221c10a2028501286085301118056a02)), (0x93b06768451506a51724a8a498a457630b5942762012132734510, (packedPaletteRows 16 0x3e004e802702118048a021d00ae404f108b8814421220897042b8095b042d8090c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x028685635aba49375146509ab47179a3062319687921378028150, (packedPaletteRows 15 0x5e020a840941069404c882e2109090a821240c120287012b6805b082d8216c04)) [(0x0862a5b9b5717931b457369a74338a045216423b4912946016270, (packedPaletteRows 18 0x2b20018108a8045202284114108a0154c02a2815108a8811c2116061302458095b401d8214c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x057960343514a31b58547b9b488ba34172a8339212a07817250, exclude, color 0x03756232694b63ba484b594a75804a23a1937b9121561057260, color 0x075640a5a346647283745873b3856a2136859ab121204123670, exclude, exclude, exclude, exclude, exclude, color 0x3826071796985218417395685a958672b637806441203523410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a87b32834a544b9256a976979450b68116345788a12103913420, (packedPaletteRows 15 0x7002f2015420aa025500ae600f280b8a05c441a211710238484c110a060ec04)) [(0x43992087a765486973268ab5a6805974117483650612103513420, (packedPaletteRows 13 0x178083a4014c02a5013202289014422a108f030b6804b04298092c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4308369a87546471a726598b7a3628295b8737b012105253410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x497307b984a8542397b85a1804ab75b73954106212103513420, exclude, exclude, color 0x097314685414a651937a8734705682263457897821209523410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x043a3b68980152497965b8b782894367092586b35614125023410, (packedPaletteRows 16 0xbc043d0412804d280a91054809e220710878484c1086060f012a6105304298094c02)) [(0x024986618a07536a4985a1179b893562032a54965613524024310, (packedPaletteRows 20 0xbc023d082e809328079101c80a2280f12088845c41222049090b84254111e060f024b80a5b082d8214c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5aa456b737b9898324a89b247158607184a350b102413235790, color 0x29a9568317a95762a184566378a54938657a450014102426310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x654a046334bb88725a958b6418523798410a82937b12316016250, (packedPaletteRows 11 0x64027020b4809a082480822813090b8225410a60615012)) [(0x0b78950158b846324b46a298a4817564a9335a6b2912302635180, (packedPaletteRows 17 0x158080c024d4012821740479803ca01e440720298a04c4226204b09018420c11060489012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x458386934567962b42073851b5586419a629479012312018630, exclude, color 0x0a1769ab898163782825a54835607a199b57329712362035180, color 0x394948564a805a8a01639273083a9425739a856121526023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x937065964b7a5834368598b72471986051497b8121325024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b3964788aba097825259b361327359b048659b75612516013420, (packedPaletteRows 8 0x2a0825008e404d14088483c211e0889042)) [(0x0a177836465ba8524939807192125807a63ba4855641523023410, (packedPaletteRows 11 0x3d402a901542089103c501e210f10238485c111a084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07178353944aa5b946910a7b21702b23ab79556941523023410, exclude, color 0x014946797ab068a155b67231795a403745b6956a21526023410, color 0x07859a6439a47b438106592b258067632a8b956141523023410, exclude, exclude, exclude, color 0x379254065aa85b1813b494b9b8537294857ba0710217a234510, color 0x877064a9a81495a09157623194507a654a97356321526023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b293086a78049a671176885a7b45962068549725631253023410, (packedPaletteRows 12 0x2d0026081f0097500aa404d082e8055280388154242a1093030)) [(0x0b483a1584b709b614195a62b24987a50a5276485631523023410, (packedPaletteRows 9 0x138208a405d012a8053220a9013c500e2045024)), (0x8347608a743b925194916a13709538467a4965235621652023410, (packedPaletteRows 11 0x46802304118088c013d202a8057140984804112a0841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06782549493a89a7172385b4a86a05934538461a3912301514620, (packedPaletteRows 10 0x2f010d48029803ca01e404512028842c10a60611024)) [(0x0b7885a4a619b6b72641531493702468a435a6785912305234710, (packedPaletteRows 14 0x32011500ba405d042e80974027940348822281110898224c108a0605012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x047989aa728231524a05796b531790a8a356b65121534034120, color 0x4786b8a69b5629713694bba49487a2a75421830012301214760, exclude, color 0x6547469143788a29863a512873a0949328a673a012316074210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2319068b7b745781971a627a9a05b496363245ab5641652023410, (packedPaletteRows 10 0xe9013410aa02045002221109088424c0c2a0493012)) [(0x23a99247bb718b7687156264a73689a545146b3a0605201514320, (packedPaletteRows 14 0x2b40074803a10450412501522098a04c48262213108988144242e0891012)), (0x16894139ab328a69572a8174693876a54a2345890605102524310, (packedPaletteRows 8 0xac0135041a805130039405c50260897042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x01721a53859574828307167a984026439876556341295023410, exclude, exclude, exclude, exclude, color 0x49a87279357218a5342896790981465753476a8101203534120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x07a8243541a5a97538318062a962849506a694856513291021430,
    color 0x64027384879561a957341268a5195276a723a9459801203653710,
    color 0x250a7a48369699874373258a54980576184957260611302125430,
    color 0x04aa24389865676549873a1978360471935971466721205153420,
    color 0x3297a0a54388948607139a6279874a025a5498765611523023410,
    color 0x374695a1437a71481a89658269024586728957435601523023410,
    color 0x0a76134883a567481932179a95a4a906725965486821203523410,
    color 0x24a9630491331798a12764569706549388436a290518702826310,
    color 0x0276894a5a0356215187499a67392648048375966412135037210,
    color 0x023a4789790786953589a162a47a85620a9453875611523023410,
    color 0x629a05a8475322751974839a8975091a83636475a811604364120,
    color 0x4a17056378a946245880176a2319a4075a8749635631526023410,
    color 0x73493081a75872a4768a6562905a4968794265a35611523023410,
    color 0x297a40899736552783a16434a580347a2a7386490611206423710,
    color 0x43a970646389a71527915861a8509472656482930812503236410,
    color 0x3a647a49508a57949830617262045796a89273455611523023410,
    color 0x246a59643578045832703a69a7303174a68798329612912017450,
    color 0x924764897438aa861515306723173942a39a57685601526023410,
    color 0x6485401759a983726a0a8279579568043a8739462612312035410,
    color 0xa329359a6484798642265a7188410a65917854935602513013420,
    color 0x3894235874a04726a72089659406a985189a17635612153013420,
    color 0x10429a785576a41584a139986075496822539847a931203723510,
    color 0x39207a9844857429732568a566804791a84673a10612103513420,
    color 0xa49047673082158318a249476796583a08519a675632951014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2240 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2240] treecertify1096_2240 (by decide +kernel)

private def treecertify1096_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x036a59683a5687498317289474a2504697347925b921501421680, (packedPaletteRows 10 0x6820740289405480962403090682153202d8216c04)) [(0x0a5756b1346480b9b32784a5647b67a5140834763921238086120, (packedPaletteRows 15 0x57002f00834809a10550096600328058a04c480a220b10828484c0c260497014))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x046b08a374975115765842a84a815a475a76379321206368120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07a684845195072a53249a779a879260497a556131385024130, exclude, exclude, exclude, color 0x0793231aa809854b68243345154a63905364949621258086120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x317804aa9289449562602718b5674a58039984735621351031420, (packedPaletteRows 14 0x2f010d41089804c80ae21150c068483c211e048d01468093b082d8214c04)) [(0x3174245a6780b6958780a612958048976a5b96575621291031420, (packedPaletteRows 15 0x1f000f08078203c081e020f009740249102480aa181109088095b08298216c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x84052461246739687138592a785789b69538776021301931420, exclude, color 0x014ab4877809439ba98b7b5737a94b509354a56221231031420, color 0x32065849847658298365457479402561a643706112103739280, color 0x473365b994285a4908216657174a63958a65356021278031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x071289b35a44908b359428157a6739a1720a875b5641235021430, (packedPaletteRows 14 0x2f040f5003a403d082260152028890344222209308448215c09260285012)) [(0x0173a7985ba6943b284338901597b2590ab42b7a5641521021430, (packedPaletteRows 11 0x5e082aa00741079403c881a2815108686044211a088d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x23839a4751904a65748819279315879aa692756041852021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9570391294784365837367289438a5794165484201602162530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0974645351989a6b72631079a2b2879405646b755631521021430, (packedPaletteRows 12 0xbc1056022e841340279801ca022280d10838602410ae0617024)) [(0x0764945b51889a3478a3107b32b28b7405aa27b55631521021430, (packedPaletteRows 14 0x2f1013500aa0134c01a500d2206901445026241311098844c41220845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3140b84983b867874656a13a57045ab825b4756721352021430, exclude, color 0x0987657aa58482574108639b648950374963556231721031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0457a39836428419a776a0956451596a034b86a23921732026170, (packedPaletteRows 10 0x6808940259402c80aa210f09088425c10860497012)) [(0x05674a9738ab805a4b2617b514585931a709b52a3921632021860, (packedPaletteRows 14 0x2f08095007a4034c01a500d22048a0244412208f0c0b8224c10a20493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x706887192aa268184957a3544a7063519a24350231109439280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08334797a424a86a55037a867a5860924827a56121361021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a34085b747a58359218096a2567a948063978655021321631420, (packedPaletteRows 12 0x1a08550082601728039013c41121803090b84224109e048f014)) [(0x6a34057b947958372a19827625678046b95945635021301631420, (packedPaletteRows 8 0x1a08550126805728089104448121803090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3a1886644075873940475965795086215678396221923031840, color 0x41b784566874867323b1a256306b7a45a45b679021321031420, exclude, color 0x02a469489775928875061634983720643475956112835034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x873079a464a97b2169b7a2563ab4679095ab350421321631420, color 0x4795612364984278a32951685094876138496a5021503631420, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x46375a4981a8a752786310796a396247695a59425601231021430,
    color 0x8a63908178a427693764741592550462983694a80a21301231670,
    color 0x273a59814274a78378968195692906453a78a3965601521031420,
    color 0x6209157589a43865a28736197a4a96072853769a0412103837210,
    color 0x4728547135987a7139306a456982a9581679a6585601324024130,
    color 0x84a7096736a59811674335278994262049781564a021305152630,
    color 0x08389477415a7039251593676a8427a98602a4685631521021430,
    color 0x839746a4a2a096284370598a93805476891a29465611732021430,
    color 0x065a8931772a489a53379062a87147980652469a5641382021430,
    color 0xa09668375684891139a732759857a8950a7615640421302125630,
    color 0x08953a41468a7052953673189a8a925a98062a455641321021430,
    color 0x0847a3934957348297a850636a792457068826975611521021430,
    color 0x0567369a41348759841380977a8924580a6894655621321021430,
    color 0x37822a4959a04a58977058a268904958736436895611231031420,
    color 0x357291a968907942a8201a86a7208364a796a8475641631031420,
    color 0x722443615a768943a687a71085938856742845a65601531021430,
    color 0x5793a2574914065168a989306740863a951346756521127083a20,
    color 0x1264347a368289475398a51689647905628985725601531021430,
    color 0x6587401a374789192836852494320175439549670912206365180,
    color 0x25833741a49a694875691873a86726985a049a755601321021430,
    color 0x24a57987409483716a98602563180a56347487635612512032410,
    color 0x826951376098aa567330579827a784056219a8765641329021430,
    color 0x259381367026837a947a1056897608a4952a96485641531021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2306 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2306] treecertify1096_2306 (by decide +kernel)

private def treecertify1096_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x39768b4a9320456758a318527bba942b71a2a7895610135012430, (packedPaletteRows 9 0x78089a1025011a600d22088845430121089024)) [(0x325769598a35946a7893127854b4a43781a862390610102412350, (packedPaletteRows 12 0xac105e020a900d300a91034481a220d10848425320158416c10)), (0x2188a244a370536746b8975b8ab17372816695725630415012340, (packedPaletteRows 14 0x270205808aa800d00aa6015140988854421a204909098181c09260294c80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x40328687a954569413127688a964b879b64359b120103532410, exclude, exclude, exclude, color 0x182a47b5a3073843568256b89b6b24a87265a56340615012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x129634ba387985b7a8826745456b3571a56782310740102512340, (packedPaletteRows 15 0x56200a9017404398034a026280712098604c11260857024880a4b20258212c02)) [(0x52b48ab7498a9653651752a4ba964b879928a7b60610102712350, (packedPaletteRows 17 0xb8082a401d081260092023890444422210f0c0684254110e048301418091b202d8206c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9783542435a5867410362784175817a487a496a120213093520, exclude, color 0x7a6135a52343a93642615962296574847296a5901017a472310, exclude, exclude, color 0x5368862740193762793a4a49714850195243898012653452160, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19235762a6389798ba875461a4b468a39b8319420650102412350, (packedPaletteRows 13 0x15808bc015d008e600f22058a02c48162109084682124092e0256c10)) [(0xb50a637278a943498115286a79446a3799382a740612105452310, (packedPaletteRows 18 0x2f8011840bc105e041f01178025a102d009a6007220990134501a240d10868814430220890c02))] [exclude, exclude, color 0x4592318b159a75a63a742b84a8174b379ab4506120203453120, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x9638a2283a6b145375798a29b9a862582934606410105452310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8527973b634a9683249803625764a187364485797a10215015820, (packedPaletteRows 12 0xbc404d402e900528098842440aa1817090b8425411120843024)) [(0x857a462a9489b862634902735813ab87a146b5793710215015620, (packedPaletteRows 14 0x230115480ba023cc01e440d20248a02442122055090b8424c112e0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x658a692345493a98375589217a378014a278674012216016350, color 0x3256684731a876b8404935792575812b87b5665110423023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28497a6327083a7a53b5286195b85917a685956310612012430, color 0x936254534847624b705637971887692467b58ab120315018230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8b47b9924561874b9a2056129a16b45735a16985630523013420, (packedPaletteRows 13 0x15880ac203d402290114201a023cc02e404912078841c40a61213084)) [(0x87a36a8256947933b5670378b951b86959417b565620812012430, (packedPaletteRows 14 0x2b40118023a103d01268055280a910548092280d10848602411060493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x498354b5122084387b9a5a97789a431749b5856021375031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47b28ba98340956a5453872615664b82a37a624b2610213013450, (packedPaletteRows 12 0xbd003d2016820d40489804ca02e441112088841c40961213084)) [(0x4659b377856805494a0389a5156a4968737a84962612213013450, (packedPaletteRows 11 0x5d401e901730088a05c48022217108b8813c302a0881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x53884229646317a954276a397a791865a875906110203534120, exclude, exclude, exclude, color 0x3689618b49a7414a7045379ba827a81667ab879120324026130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42a21a93578b65a9848b6547b769b7a62638b7210610401721340, (packedPaletteRows 12 0x4d002e080a8407280690144440e181109038424c11160491014)) [(0x95b81764a6a438439a026397a3938b92426438b57b10215025810, (packedPaletteRows 10 0x27004b500b98024a02e440520218900c421a180d044)), (0x2069197359a377324585a641b6a476583576a429a410402326710, (packedPaletteRows 12 0x2c085e0222820b40219800c5022220310898604424260891012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x793174350836524aba596476a9743b493ba71b4210521621350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x43779a8938458416a4522659a75a6291881927630210203163450,
    color 0x3724aa76198983a29318654a546843769a7834620510102624310,
    color 0x0318487496a2607a75529638a7974589098235476513512023410,
    color 0x103978a26485779a52a2571454647593668134a98a30201691320,
    color 0x72543659346a8725637201a4594986975a828a678a10132014630,
    color 0x2436a8759749408a6380951235605a64778a54266711132025430,
    color 0x5012763349a8636549673a584852975a1a9851728410206721930,
    color 0x2a8507a39349841638572a1996409475889576a4601310a452310,
    color 0x25a4975613838a98a42603627546178a614768595910219047820,
    color 0x29a38454786753a9461a0179586a2967a18527965630148012340,
    color 0x481734556390a68837499876a1796471a7256a416520932012430,
    color 0x04477363152a6895a493608258189407a6a8594729122130a3410,
    color 0x4586574a3938639421026397a16285a64783a9456710219025810,
    color 0x372a98465a9874586702539a61579a4269834a575610213023410,
    color 0x0795a3243585a91296a47296a8681389651465738610207173520,
    color 0x658a43739a597145486923786a5a418297294a610610203123450,
    color 0x527827a6385a58947a6395a89468376143a614720610102412350,
    color 0x048332527349a815646987535694986717869142a510702162430,
    color 0x196837a27848a9a524023957a167a9518834957a5640213013420,
    color 0x045867a369a357689582614a3592578194792815a910204124760,
    color 0x3aa962485538a897a572546195746793868273490610102412350,
    color 0x723a46945487aa35890a9831256987562842a5175610361012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2308 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2308] treecertify1096_2308 (by decide +kernel)

private def treecertify1096_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x314947b8b966907b864520385a5a5064827789560621213523410, (packedPaletteRows 15 0x1e202b00834801a10550122501322048a05441122055084a8225c0c2e0494c80)) [(0x368b40a8ba99572a726529736151a967b857398b0612103513420, (packedPaletteRows 16 0x3c4025401a804930089405c8812280912048822440a2121503046402308218208c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x634465287615035927a0153b075946189a374a3712923014620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x98346774b8078a234a55068a80ab167265ab756121245021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01427b8a8699a37b766b904a4378ab092823a4675631216024310, (packedPaletteRows 12 0x9c200d2006840f30098a01c2122085101256402b0411808ac02)) [(0x0a94265175683746483b798157480b19595374b6b821203135420, (packedPaletteRows 14 0x38015500aa4055082a8215404aa014c808a221104238183409259016c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x709558ba843675784361a4a140785228674a560123206124b30, exclude, exclude, color 0x958098634237721217659b306745b863a958487154102426310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3296107864857b7348a57921570469b589482b630612103532410, (packedPaletteRows 20 0x3c205e082b0217420aa0815011a441320248a054441218150909821540c2a029501296105b04298094c02)) [(0x310b8946478a92437ba582795497085a197ba5430621203531420, (packedPaletteRows 14 0xf08158101a40550406805130099013c50222411102686034241a1096c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa57818980543169029765680459673397564856241312032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a47903167bba8434b8a2351875058ba726756296012301251430, (packedPaletteRows 11 0x5e1026a01541049802480a6281312098823c408a1217042)) [(0xa0b868a25494956367541357895946078a2839a67012301231450, (packedPaletteRows 13 0x17a00ac40560426808d300b9405c882e404311028600c24120847024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04597856498961764745038a2365b09161b7938121327025640, color 0x64b07587a5867348620649598759b01353ab8ba121312032760, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x021b384a3799a06b76a9645781485473a71486395692126014320, (packedPaletteRows 10 0x302075002a4015080e600f202b89044112e0611024)) [(0xb78aab93514097a173b8605492420689792a73b85641215024310, (packedPaletteRows 14 0x234007880bc083d201a8213402394054481a221510438601c211a060d012)), (0x3b2b68a17a89073a81930964b547098b28237b6a5641216024310, (packedPaletteRows 9 0x7a00ac10148826280d12098213c091e0291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b383915943958a718b207596854302a428a7b95641217024310, (packedPaletteRows 13 0x17a00ac1055081a8097280a89044441a208d08468221c109a048d014)) [(0x0a6397835147908126b32675b4835629087b54395641517024310, (packedPaletteRows 8 0x9a8055202a84154048a014cc01a4045012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x03a25b15979bb7a4189a2728473a509473a8b56413259023410, exclude, color 0x389568273405494737956a41908652964278168102137512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x476a0a73982859bb93132678520b867a5a76b5199b12301512430, (packedPaletteRows 12 0x4d0026201308098044c0105400e500d220b8904410ae0615012)) [(0x3a84047489297656351623785708964b52576819b912301512430, (packedPaletteRows 7 0x1e2002a015480aa0855012a804f024)), (0x98740a83a964b956a3132678520678a95a842569b612301512430, (packedPaletteRows 10 0x1f400150039403c881e404914048601421120883012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4074758a68a4ab613276858a6027452678519b0312301512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a941b7ba8ba4752642765835480657ba6a439510612301531420, (packedPaletteRows 8 0x9d001e011e8413280991044500a120d042)) [(0x3a741b6b287a4987352b678a54a0876b3658a4b10612301531420, (packedPaletteRows 11 0x4e080f00534202a0825012e501322079014c480a0609024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x398a07a22869792687a655607985a34563a7806112301531420, exclude, exclude, exclude, exclude, exclude, color 0x39a7a647852468b10867557504863b86479b368012321531420, color 0x457359a605686b4372078359836079146824978121312042650, exclude, exclude, exclude, color 0x07359a8a061849624875a469a83450a59823656321512042310, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x218769a9a748745a45269387340a7398253498a66501215023410,
    color 0x3600957a4219586a9671308458746902a28754364612123837910,
    color 0x49275a6138497a81932a7865630475a6987635245601512024310,
    color 0x0a5483523963a046127a78165995967a180649734712823015a20,
    color 0x01a435aa89697033696284574793846a085437a95621215024310,
    color 0x37a99064948a7258478213a95074589a6a6328576011203523410,
    color 0x31089a67449689a467758a32524a59780823a4596701213523410,
    color 0x908aa96624551373572828a79174750a893375640614201314520,
    color 0x09627549a68a301871a314867545a4690284597a5631297024310,
    color 0x27a30386a57389195a16059847984302a8469a525611265024310,
    color 0x3867834a4987a0652909523754076298a92457862611213053410,
    color 0x7932067362837842a9517846a6084593246381599a15401521370,
    color 0x278a91953380a9316704967a6703a6982a5623785641214024310,
    color 0x2578875a48947069316a503678606432859a495239129a1012470,
    color 0x24a5376739868a4973141a805655963a781695744602124015320,
    color 0x1a84a6938412147678512759975306948427358a5603562023410,
    color 0x3527713a34958066a980a5744062453799485a726912918082310,
    color 0x29834a7a746699564818735a364308a1971895465602125013420,
    color 0x2493496a78905a5618085763760814a7937185645612325034120,
    color 0x827983475490a674a108a5192a03485269564a875613127023410,
    color 0x819a32356690a372a808764171087936aa5374895642124014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2312 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2312] treecertify1096_2312 (by decide +kernel)

private def treecertify1096_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x287479565375029a926306813b81650478994b87b814132014530, (packedPaletteRows 14 0xb10158203c0455082a440f12078843430160855030a8121b201d8414c04)) [(0x35467232867b28319754ab92456068917b583b569710142056340, (packedPaletteRows 16 0xbc201e080f009541018903c421e20570c0a848041106061501488092320258414c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x594435391628a3278287586908a746197549a67110732024130, exclude, color 0x2843a892075318654b587456713b58a6a726156630142012340, color 0x027b7b456a83a43b718a545693a06b1785a7b56312142012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x682a2975a7b3ba87b8152449b08654739b5a83979710162065810, (packedPaletteRows 14 0xf08098086c012ca00a2805120488414408e180309008225c048d9004c02)) [(0x2478924783b65b4ab715a839804a3589bb385a795610127013420, (packedPaletteRows 15 0x16200b01178029a80250812805330068a034301e120104468210c05060254c04)), (0x896b18329380327ab76ab24563405689772469585a10142746310, (packedPaletteRows 9 0x118087c011520268217300b90154480e0484c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2946178a58594781953876b160734862949623755630215023410, (packedPaletteRows 13 0x178089a403c88124057108a86054242a108104488212308298094c02)) [(0x024197bb57538a2b58896746538607b94693742b5731102824310, (packedPaletteRows 18 0x38015820aa10150426600322069014c502a241310868813410aa060702488095b08298094c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x57624a35037878b46b3424188905741647365a6120213815720, color 0x45b56834074672a61135889a697854638475aa8210123023710, exclude, exclude, exclude, color 0x298a48a789745393a6b61703b57489984b25756150312032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x954686215377b3832497289664903716984a3547b810215045320, (packedPaletteRows 10 0x1f080b41089805480a22111102284804112a0855012)) [(0xa542275973a843536498682a18a05648913739a4b310217017520, (packedPaletteRows 10 0x2710158049a402d081250051206848041122084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x50694778956b1a7234328a498761409534576932105138a4720, exclude, color 0x85328a97680691ba647a9a277a9143853745669110426057120, exclude, exclude, color 0x9a72964b61035762a9753ab16aa1984635467b4710423031920, exclude, exclude, exclude, color 0x782991753a826523b2ab9b92049637854b56156130541041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1985a3238740746641957b28b39469875294b7165620531012430, (packedPaletteRows 13 0x17808aa80350826821130069104480aa2815120a88454412a2041044)) [(0x189a297b93504673574a6128a38746895486251a5620531012430, (packedPaletteRows 14 0x2f10038208a402500ae5013202389014422e1817090b84204111a060f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a7a85b52b860a4947b768156086479a2394627a2613213013450, (packedPaletteRows 16 0x7d0045402a900740259404c882228131208884044122204b0c058484c0c020297012)) [(0x7b89a8792a6605b452598b156086479a2347b98a2613213013450, (packedPaletteRows 14 0x1f080f808ba802d042e8087402a98024882a281510808822c241a0841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x035584284681a34796975a62796054814569897123723016420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x957b47238638bb243128761a6086329748639a45a410215095310, (packedPaletteRows 14 0x1f40138209c042d402e840930079015c4812210d0c008225c0c2e0485012)) [(0x7548379b26453193b82896a31026b895395432b78b10217067510, (packedPaletteRows 11 0x36102b0113402498024a0124415108b84804111a0845030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x89055b366727834465aa4652084b676b287417a110321425830, exclude, exclude, exclude, exclude, exclude, color 0x6a398734524614a8524578915678b3472639878010712523610, color 0x241108693965a82758985750894736974638506734102524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x34779869168a854a95253856702a45769843a9676510213023410,
    color 0x261a8278a7976493619a25156049a357873549a65630412042310,
    color 0x56948352356407831479087a76a9a70456172495a812132012930,
    color 0x321803a968742154a967127a450674839894367aa715902526310,
    color 0x8a6a039782954527847236356430756a864938a59011102523410,
    color 0x128a49738a2648674176a9537049568a349568726530152023410,
    color 0x429579829a40815a163587146a23756849a374655610321037920,
    color 0x3a879424869065aa254823795164a5768798534a6510213013420,
    color 0x2419456672aa874719588693a0a893641857439a5630127013420,
    color 0x364879a94376948726a5295a801a2674882463a72510213013490,
    color 0x25a65748369359142a78933410369a45247396a58a10217027610,
    color 0x186a98213430a74a510968a97307856949734a825625512042310,
    color 0xa73972a286104638234968919a54391a865463575610127047320,
    color 0x3a75258982447a6649171875a294658a981794565603123013420,
    color 0x42a82978a15064775a41569856753489a9476a523910312062410,
    color 0x624778a2a9353685638a47364083169459518246a410712052970,
    color 0x7a8343a3586592451961789710928a463a2496855610625023410,
    color 0x4627518358546748a93576a9708964a5262a43989a10213023410,
    color 0x1569848258247718422765a930437956897465135630691013420,
    color 0x492a89287a8747a21619386790174569a846a3955630123013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2320 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2320] treecertify1096_2320 (by decide +kernel)

private def treecertify1096_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0159a7573a8683583a578092b49264810933649a4921247027150, (packedPaletteRows 10 0x2f010340268a054422a208d0c0581853202d8216c04)) [(0x0571296836b78b4ab7962318b4835a026476843b4921109372510, (packedPaletteRows 16 0xe005e0216a00b4805a102d00a2501522028844c2422108f04298181c09260254c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x015663a44835285567a8494537041a62a489389721208327150, exclude, color 0x0583a69731794548a1360a5a29a74069695a756241123023410, color 0x08a9541479470629757a8693724639a086a5956331125023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x743b059ab86b4984192863256640289b538954ab5021103632410, (packedPaletteRows 13 0xfc007c203e041f010f8047c01552006121508438213409298214c04)) [(0x634b095a8837b9b4197b63256470296587b284955021103632410, (packedPaletteRows 14 0x23080d802aa401d00a6440f20288a0543006120908448225304298094c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x9b6514509743a24076863a3a9654b185a6419a8021238136520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08677099348a83145b2598b634516ab7593b14975921602362180, (packedPaletteRows 15 0x561003008f5008a100d0112440d20278a014441e21150c028485410920609024)) [(0x07b82079341673a495568a2734815a98463a64898921502352170, (packedPaletteRows 13 0x17a000c023d20068097300994024882a404d14068600c1112060b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x056ba3837aa7057b8841394525376ba03b61a19621821026780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x079b3b6a7318a5642a1380b6b5a2780ba62a48b75641123023410, (packedPaletteRows 9 0x13a008c203d081a805330099404c88264047102)) [(0x389b094a7317a64467107b69b9a2390ba62ba7935641126023410, (packedPaletteRows 9 0x7a003c0445402290114208a0845009e0885024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x47a59493618a6891053872988549a6374865956021123023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0197384a476750926b8ab9695b2495a7048927b55631213023410, (packedPaletteRows 12 0xac405e01069017404a94034422e2087102884824108a0611014)) [(0x094737978152486b4680951366985407aa56847b5621512023410, (packedPaletteRows 15 0x56008ea0134209a011cc02e441520238881c410e204f0902821440c2e048d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x49b2b715a384a5425767933064b72a674a95b56031215023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x314884bb907a4ab69082736597490ab8629a378b5621312032410, (packedPaletteRows 7 0x1e011e80892204901344226060f024)) [(0x41780546937a8ab3206958b579348705a89a52435621912032410, (packedPaletteRows 9 0x178088a0134a01e440f202b88434301a1093024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8315465279a974675b87989b217830238974164012534031250, exclude, exclude, exclude, color 0x4a9bb6870a93520859b35803945b6a784ba5156112237031420, exclude, exclude, color 0x468054751796a490816b5783a64057396724556921832032410, color 0x4a207851765461064988a99853a0423945627b7231137029510, color 0x613679954a3bab962175b847856390289b76380021182732410, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x4728539a3178464a209a571983a64975897835265601a12023410,
    color 0x02584a66431920a86a1389727a8a79356409457a5631152023410,
    color 0x0139375975a8406872683aa592a96457068a24755641218023410,
    color 0x26a479857074842a8930a5a83305a498793475a65611126023410,
    color 0x075a39361890428712a875a85374a859064287a35641162023410,
    color 0x0798763a451429828a1320678a56598304a94a685631152023410,
    color 0x076896a8451a2492891320677a358306939a45685641152023410,
    color 0x0568369143542088a47a697a59348a560a9834655621912023410,
    color 0x3948057a54292a8616327487960a817595a793187421603163520,
    color 0x238779453098646a6a7089a83308a947294526a35611216023410,
    color 0x0837513a6a2956799a207579a843790a6259a6435641612023410,
    color 0x7047a836392285a5a89617848460529763a5a4933912301617280,
    color 0x83a7348149642089747529a669a6579a828a96735601512023410,
    color 0x569738a7321084549560a9437154093a78473561a921126067520,
    color 0x19a53476a3878949a425988762480567a43698a75601513023410,
    color 0x758749398658424919273aa35348679506234a755601162023410,
    color 0x24738648a4907975085796a51601a458337965815612329031420,
    color 0x67736938180a429a19a068a250a24796338459625641178023410,
    color 0x8963413750a7829a32806595aa0584267782654a5641613023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2336 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2336] treecertify1096_2336 (by decide +kernel)

private def treecertify1096_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x875426894ba351a269078465a27b34a76816957a5610125014320, (packedPaletteRows 16 0x8c4046022f008f42099405c410e181309098425c110e0857024080a5b20298406c04)) [(0x0234375b86795a746219a63582976504a1b5ba646514123013720, (packedPaletteRows 13 0x17880ac1006040a9017280a91044420e20530c078224c10a19012c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0634ab96b84275339102817a94ab10677b93a8a216243071620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7849163a597562b8b3071539b08754936623b4a94610142527810, (packedPaletteRows 18 0x2b10178107c043e00a290054208a014cc02a500d202a8485421160845030b80a5304298084c02)) [(0x469a926258437175075b69ba48b473561713ba645630129014320, (packedPaletteRows 12 0x2c4046012a500f20288824c40a20891024080a43202d8092c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3475987b5288529116029379a08653947649a358a210142347510, (packedPaletteRows 13 0x7808ba4044881a404d10228605c242e1085042a610530429808ec02)) [(0x427786a345795b61190364a8b029456876b39548b610123823510, (packedPaletteRows 11 0x26020a840540279803c881e405312056105304298086c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x59a418358763a2918234527b4a6289928654b70016305421630, color 0x92757835674a691846ba4626804931153694a80013125425370, exclude, exclude, color 0x954a5936683911203477a90786394586a5479a3210182782610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9845a29124365b65a703617824658736a49365747a10321081520, (packedPaletteRows 14 0x2710138209c0455402e8409300b9105c482a2215108a8815c0c2e0481014)) [(0x6a89297924518452a603786178554637a8936475b710321019420, (packedPaletteRows 10 0x1b0115500aa40550416808922039011442160881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2346ba369787ab9760354b9705214839a34b848110426926170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2719382432b956a94b0b6982a86ba967181a674356401a3013420, (packedPaletteRows 9 0x58083a803d201e820322089015c11220841014)) [(0x39742a889b5a66742b0235a8156b948a648563975610213013420, (packedPaletteRows 10 0xf10114806a104d041e600f28048815c11120841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2534b9b52794a93b20196376b77593484637537160521016420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1ba33647a158628ab1684594b094583674586a295620512024310, (packedPaletteRows 12 0x7c400e020ea00f480ba025d009e500712098841c409e1801014)) [(0x3869978249aa64a1720385b1615a478967835a495620513013420, (packedPaletteRows 12 0x3c405e021f0049420294024881a405310828603c1082028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5940673a79a1875871649830768a95286395a06123102524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x389745229baa87596273581560498756a58a67b9b610213013420, (packedPaletteRows 9 0x78803c0125401a8209300489024409a1201014)) [(0x3a8259a2937964577852a6156046857a96789453b610213013420, (packedPaletteRows 6 0x1e8215402894024881a4041014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2867b55b63a4974095273156a397b63824a6b63410312012450, exclude, color 0x3a676997b26412453878154b785930584327995120312048610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7649a9336879347816074a524087653292b3a168ba10a21821340, (packedPaletteRows 8 0x4d002e021f004d4202a012c422a20910c0)) [(0x45951373627a32b86b8549ba90896534786b34527910412026310, (packedPaletteRows 12 0x4d002d081a8213280a91044808624031088821540c2a0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x75a898438943608735aa67236a7519653791432110264047180, exclude, color 0x6a7b65362713b4752a3497b19453a7459ba6894010412325610, exclude, exclude, color 0x24a336678695419365a98a50a948327452138a3015201821460, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0xa25407562873543a6297364858970689a156948a8911423037120,
    color 0x2784495a63794927076258356534896a181563a96a10132015470,
    color 0x2964453847a537a1872a393560a39784669a8741a110152026450,
    color 0x1435887616a2a19604a957984a297453879245365630726024310,
    color 0x729863a4a955289a2704827621936758a1936475a510614014320,
    color 0x477a893a2893725317096248615863a9793584615610254014320,
    color 0x738a32992a54624875973aa16087a419556914786510523013420,
    color 0x3a42795896a0778aa680355162078564995473a26814213023410,
    color 0x67a449836872163502875a9a175a649835827a643910512024610,
    color 0x9a83aa1877958341045627165476853a932957686520412042310,
    color 0x72592913587846a587063491985476a159846375a410123063720,
    color 0x3172268947315a89674a502165a89a73689a54675603294014320,
    color 0x956a32953484974856827a635061478952764859a810312012430,
    color 0xa37534887966a94825792a2161a604875481a7935602513013420,
    color 0x87583962913466746a3245a670541873992a48377310512052860,
    color 0x768993556a7629740426355a8378145a923147984810412023760,
    color 0x3815781467929156a769389530394567262738455640218023410,
    color 0x98382794aa62a63762748954640a937858794a310615201514320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2368 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2368] treecertify1096_2368 (by decide +kernel)

private def treecertify1096_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x042b35a89b33705a89b495a82164719a8307829b5621145012340, (packedPaletteRows 10 0x2f20158204a403d00a2501714068845c410e084f012)) [(0x06924373978470578a65859621b3a186940a59875621135012430, (packedPaletteRows 11 0x5e0222820d40229804c880a2105102486024109e0495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x859a313587615476b2b5769a98b6174a7948306102203423150, exclude, color 0x42596875a3819287437924a59687a91575a4806101203435120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4892356a8370b7437b54106875b60485197b79855621932012430, (packedPaletteRows 12 0xac4055201a8093280288154302a121508468220c0c1a0497012)) [(0xa3823abb78a10466b4979058796042897564b9825615531012430, (packedPaletteRows 14 0xb2015840ac1056022b00874803a1014c01a4405108b8605c242e1083042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07965b4532618074a3269ab7a483782a590b57a88912631012560, (packedPaletteRows 8 0xac041d0126600b28068900c10920609024)) [(0x2743a85649a906882b094256a5918a0379bb64585613216014320, (packedPaletteRows 9 0x58803a803d201e820f40289101c500e2413042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x451a9053775366873b26985a8740381492793681b012206421350, (packedPaletteRows 12 0xac802610130409810aa802d082a600f140a88454412a204f042)) [(0x69808a5371236438977529415a1ab0458632567ab014402325810, (packedPaletteRows 10 0x1b020d8087a084d01268051280a84254112a048f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x87408337529674a13a658ba595074ab2a918709214301521430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x974652536308b58673039481a4b17804596b4a658621123014720, (packedPaletteRows 9 0x138809c204e021e900b4207a0134420e0857012)) [(0x1863bb572a70498b3403a79529540598ba271a985624317012430, (packedPaletteRows 12 0xbc4056100704038081c024d0812808d300694034882a1817090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x075a2898947387513547902a6a49413a0781a6955623215014320,
    color 0x54320868939546a741a1276396a04a92685764a88712103532410,
    color 0x42a03879a38751379692584aa59790a3641682a70651102412350,
    color 0x6958073712aa4592387a37618945998a257644650a12301461230,
    color 0x2a4532a8537047237964605192a98604857749a89811632061430,
    color 0x724298593a704385846a0751a5616704598854693a61123017420,
    color 0x8a94378718507694753950a2561209a4587a39486512213023410,
    color 0xa4496013721365826772845187a607548a3368790915502324610,
    color 0x78405396725988276394265a63706984a51a54675a11432021830,
    color 0x916832527a84506197a4328795a8669478a75a865604312012430,
    color 0x6798294295304574827a153086770834619a46975631125013420,
    color 0xa367298294345061a675537287a3174a8969167a5604215013420,
    color 0x05a90257381283564846719a64a37462a58597438912109347210,
    color 0x1a6972874353a8592642758a29a31506879a84565603614014320,
    color 0x833570447721624a566823594a9906a3871a78940916502123750,
    color 0x738523a2445671487392685aa8727a4805164a875601136012430,
    color 0x920854258674a189a705a392796a149705881a975634213013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2562 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2562] treecertify1096_2562 (by decide +kernel)

private def treecertify1096_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x041a58b835478193745629a8647279014639a624b912a05625180, (packedPaletteRows 9 0x159003a1044a0264047120a8823c301e084b012)) [(0xb48245932747905a2b10836597a05a68147657495631623013420, (packedPaletteRows 11 0x5e202f0817810bc045e01068211300690114422a0603012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x183206974580849ab7971a28b5345a79069a78135632251013420, (packedPaletteRows 9 0x178087a404d040e500d202b884341092048d012)) [(0x096b2a44839370585925486a796a7b96014653895613218014320, (packedPaletteRows 13 0x17900ba8045082e6017140b8905c442e2117102284824210e0885030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x245ab98572734ba986ba297b679641b84736507101205615420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7a9308684b22947b420b67619486a5013137458a5625517013420 (packedPaletteRows 11 0x3e400ea015480aa100d008e601128099011c42221217024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x28082a6a9370649a51987a97135980357948656434126013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79106b43745a6867537149a8969a857b22436598ba12203523610, (packedPaletteRows 8 0xc803e021f00415008a10044112088b030)) [(0x0b535769b68a483117806aa4b26a8305473684524912237027510, (packedPaletteRows 10 0x2b0117420ba085d012e804b28038844c30261213084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x09627b38051b9857364a4b27354960534672969412618087210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5398bb61a241949612b78a784098547366b28a54a701602428510, (packedPaletteRows 8 0x5c401d200e820740299803480ae1817084)) [(0x0ab79257a390889b47829561598ba4510135487a5642217014320, (packedPaletteRows 9 0x154201a015ca02e4047140789034420e1807044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1785259b907368904b687a947048594879b1556323521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x8639a067415767823298a5a94407589a156143870421203513620,
    color 0x238328a976984a79170a3445650a42789945a7287601153453210,
    color 0x09a28758463734a94a61a92335646309875a63985712201816420,
    color 0x4731034659a29788a9a82517536687a597289a569a01102526410,
    color 0x80723566538321a984492a49a56704938a7258460a11602475310,
    color 0x0a57389385169144913a7687646709852249a578a512203623410,
    color 0x8730498372516527426a58a966085479376a43899a11302524710,
    color 0x47928368769a4a391097285367854906a254a3768a01152652410,
    color 0x6950689732a287637445138694a80a1495757249a712306451230,
    color 0x613a4582739450879698726a8a749a71319a43655602215013420,
    color 0x2168245a578790498710a3659075a386948396175634621013420,
    color 0x48a87293298640725436579351573489a7963a585601126013420,
    color 0x3a92347629885a2514507878985163a794785a965601624014320,
    color 0x254a07867584398636918a74367054a3283a59670912109327510,
    color 0x62a8493a74758256853967792389750a1147536a5601126013420,
    color 0x70249452a80a32a7197586a866a837950945387a5631124014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2592 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2592] treecertify1096_2592 (by decide +kernel)

private def treecertify1096_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a6459a78387653678172354942264039a8b864a8912501312650, (packedPaletteRows 9 0xf48049802c882e405710278421c10860617012)) [(0x0b7857a46a8495348916235a34627a08369962786912501312750, (packedPaletteRows 14 0x2b0811500ba405d082e821740459104c80a221150c0484824212a0843030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54a68573717a621849891243b347359ba9a61b350402208315720, (packedPaletteRows 14 0x1b200b8084a0134c02a4413202689034441a210d10488480c111e0491012)) [(0x4b708293717a5839b469134a5a625647891a678ba602301412730, (packedPaletteRows 10 0x130109802ba805d2022840d41089104c109a0605014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa87356963107842a810a76b3828b05473972a4685614526023410, (packedPaletteRows 12 0xac2056022b00938024a104d008e601710838810c30260853012)) [(0xa693014b4086742b59175887a74258a602593846563152b023410, (packedPaletteRows 10 0x2b04158026a403d010e2107104b8605c2406060f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0978549b348052a717624564b56a38940a3746193912231016820 (packedPaletteRows 12 0xac01454026900b404898044482220570c0b8485c212a0855012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x52305674a6488b70a695469a417820934729b97123315015260, exclude, color 0x4363a8a7071829b095698782906473798645a56151625023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4275936b647174680871596a395374026a28b6938901128523410, (packedPaletteRows 14 0x2f08098029a0255009e404b14058902c421620570c098425c112a0855012)) [(0xa847b36238717b34649152b6a0536498792463b85801102726310, (packedPaletteRows 10 0x2b0815820ac085e022b00938028a404c809e210f102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0245975a3867971908569a8372904ba53b74256142135032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x29872a770988a463015a6946554309a7839a78526513142042310,
    color 0x36520599404866738a4873528a7a1867940574a97912213015620,
    color 0x572403636738592a75891a43a89617482148a7656a01205421730,
    color 0x485937835650717265946886a72a648912a67143a001123423750,
    color 0x3550439a748597a882976576a29018a649a826136011203423150,
    color 0x6852907a746935a674615845880a549733178a590a12301431260,
    color 0x80a47677a621956a43918237806853947956834a5221102493610,
    color 0x05830694868455376227159a9487641a98394a78a912205371620,
    color 0x57769033426a715287438259984986541a1345968a0210a613720,
    color 0x36a23745840678947a08a96256a90481774168939712213013420,
    color 0x759136aa347056145889628a7329478a529a85675604216023410,
    color 0x766a3573405878529a30678792014569858946a24912213013570,
    color 0x61a98a68735123754597a8741378046922a584765603215024310,
    color 0x528693423871a975a4716298349075638758a4936701102324510,
    color 0x7869a37a45615a9423814692749305287576238a6801106423510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2688 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2688] treecertify1096_2688 (by decide +kernel)

private def treecertify1096_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4756b2b980847a68321957abb2883694570375649710321431620, (packedPaletteRows 12 0x4c1026020a901542059402c882a240311018485409220287012)) [(0x5b69223790475724a81a068386a47a3689537564a810321541720, (packedPaletteRows 15 0x2e08170113500ba405d082e821740469101c80a6280311098844c40861201044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0263a43787589a8974918065b9789261717695425642135012430, (packedPaletteRows 11 0x6102b04178083a8024a01a440320238901c422a0615024)) [(0x0739ab58aa9b3431982830956731540ab819b64a5624518012430, (packedPaletteRows 13 0x17880ac203d401e90094207a083d008a221310898821424220845012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x098632587a976415923096b7a186540a773a69415624153013420 (packedPaletteRows 11 0x56102f01094209a023d008a5011220890134420a1807090) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8934470356b1a384a572a1a5b73829573b92879120714824310, color 0x29613a7089a97411076b7504978a233827649564a3126023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8620349b8a057b923297a815697a85b40734b9855b14213013420 (packedPaletteRows 15 0x561023010d4806a0835011a8045280790154502e24090c038484c112a0857030) [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x5b1963a764284945a276a97301a89b4871b5306312205453120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x724143754768ab53a80b5696a69784a23b2a36870310321621450, (packedPaletteRows 13 0xb8407c103e022f00514204910248096280311098840c40aa1217042)) [(0x7a494370236638b128b65719756384790b47358a8b10512624310, (packedPaletteRows 12 0x5c024d402a8405410aa024c50262213102b821140c160485012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5a9667407a23458365097b72047a3918ab3547b121326046120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x28843a5295728695a736a9729a6719a6048375640410413613520,
    color 0x238055a277964987a2109385a6779301a3169a576544125013420,
    color 0x7982a9324014542598036aa873a408765643a9875615621013420,
    color 0x85790a2385471a92297a4836801649873478a1956013205453120,
    color 0x658733798565a291329647a184789526029754a80410413623510,
    color 0x84a92734a05738491098a5657093568a43758a925621172042310,
    color 0x97428756104383a2895907a162a83a1976447563a610125345820,
    color 0x7082848a3637597563526478a4930684a39276410615102412350,
    color 0x9aa61347905462867986372555702a849498637a7210213583410,
    color 0x597381a782396924356751456643095788625479a701142028310,
    color 0x06a27958378343755428a6496839a764032184976710512412350,
    color 0x4873785a4a7296a5145968926a72896306a984575601125024310,
    color 0x568913779866493732045a473087643292a86547a310215425810,
    color 0x80337a990a241978a37285795651947a0184a7595624813013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2816 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 2816] treecertify1096_2816 (by decide +kernel)

private def treecertify1096_3074 (α : Type) (reject color : Nat → α)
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
    color 0x039a708267474151837485621963526a8535693a9a41201536470,
    color 0x725805a9376014538947a986a234986a750672855614631012430,
    color 0x094375889452a0756263742946a786915a057168a112312064530,
    share 0x3459a5776640859482806197a280873596479653b621321041520 (packedPaletteRows 2 0xf4007820),
    color 0x92826837574395693415872a6a94038a57637564a701201418320,
    color 0x5499762123863872647335709874a816492a65948a01215045630,
    color 0x6759048369a846748a931352875078a592656729a921301215430,
    color 0x6a97236275845061a245a83793a3174a896819755604125013420,
    color 0x6487315273a908586904728a86a5a90473637465a912412062310,
    color 0x2986485a743a9859a342a78679213506879369755601614014320,
    color 0x868a0177a378223a5476594854305428963945a14912601361270,
    color 0x52964a2374a587543a867342389148753906589a9701216016520,
    color 0x929638739650a12854a0572678a03a549783a8495641216013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3074 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 3074] treecertify1096_3074 (by decide +kernel)

private def treecertify1096_3076 (α : Type) (reject color : Nat → α)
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
    color 0x84702a32485a3795a794096819698a065769a5426531512012430,
    color 0x2640143497a5096528865739a85968a403769a827a13217023410,
    color 0x279078436a43745a295871469a56a5932314a6598610201521370,
    color 0x17408986329a457a623a9628a2705a647865a3716543851013420,
    color 0x348056223a989a1567a47291686a8a98613563749410207173520,
    color 0x76508a43489576a89521a2635754961a823487919610203123450,
    color 0x925392473486279847953a62a764058671a678455601513013420,
    color 0xa3708797952946165363258482a21687945982715610304142730,
    color 0x6a748352349969a7827296a585a30576819a67545601214014320,
    color 0x42906936458173a854a5283787a97521462a85417410306126930,
    color 0x3782992634765217a41385a68976a7089a5963875604125013420,
    color 0x7473998a289053567a605278a36086a192a985615612135012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3076 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 3076] treecertify1096_3076 (by decide +kernel)

private def treecertify1096_3088 (α : Type) (reject color : Nat → α)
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
    color 0x98337452674508a4a9068341aa850947175692146a12372012530,
    color 0x28751703634877635aa6549a40563492848a39616910521421370,
    color 0x49a23863717a53982625a7589a397465875684396001201514320,
    color 0x98579a627890415624383561a8243601958543675610327147920,
    color 0x47893a627841406627a887a5392653749a5934865601521013420,
    color 0x9270243897a657478a96a8625401a385934689a75613216013420,
    color 0x5984570269364a767332858a6071859467286954a910312412730,
    color 0x415678a2934469a78230768297395a148a4693755601526013420,
    color 0x2a843706465879a476715387a0485392652139483610321521470,
    color 0x864a5279a496891672185aa23385760497a489165603721013420,
    color 0x680367453094815982a92693738759a404789a135621251013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3088 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 3088] treecertify1096_3088 (by decide +kernel)

private def treecertify1096_3104 (α : Type) (reject color : Nat → α)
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
    color 0x07561546a940858a376294a984879563023497588a12312037510,
    color 0x3170a4a63754885969532798754017a68a2786140621302452130,
    color 0x84730122368a8515a695784174a06495273594366912901374280,
    color 0x68772543982450695a239857a8679486a14a93765601213013420,
    color 0x48309a6968a68453472573185a0184956546912a7a12302521430,
    color 0x97a35826234274a167268aa89416079858315a675604513013420,
    color 0x49823a719358a564368572651a7602589847296a7201213063410,
    color 0x6284013799723567069523a497536a0988357a6139128a1081720,
    color 0xa6278543a4708745905a68156086479a28a472632631213013450,
    color 0x5978a34a569074850372961568094657aa8673457621213013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3104 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 3104] treecertify1096_3104 (by decide +kernel)

private def treecertify1096_3200 (α : Type) (reject color : Nat → α)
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
    color 0x628543753868a369a2614794647a359281983a757001201521360,
    color 0x52830867a8753a317295a74664a46095283654a80912901314270,
    color 0x2a94805376a3594a3616794887a376952539217a7501401621340,
    color 0x8a723489309656415730a968558604a974659a827512312012430,
    color 0x46475893718368325a61575a429504a6892a8654a601721024970,
    color 0x4659a033709766a4239857a8557164890867925a7012312812630,
    color 0x95876843657897a3173a46a596a20584924a31654301421021870,
    color 0x52778368a47a693569815494a18034927432195a7501605421360,
    color 0x616753778964a583a9045653a27804a9395a48318401421321760]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3200 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 3200] treecertify1096_3200 (by decide +kernel)

private def treecertify1096_3328 (α : Type) (reject color : Nat → α)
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
    color 0x8375a2956481374392927685a686397a581653740510204146320,
    color 0x18796327945087964363a258a859846572185a795604312012430,
    color 0xa84395a7628146743879263a545678a9192574680610302125430,
    color 0x3722345795983681a98a2794783a46759a7965140610201514320,
    color 0xa3779592443a17646482a39a306387951285a1798510602162740,
    color 0x97253453a783968227186a64a83a97654a8794350610201514320,
    color 0x95a43676275a356937254185a06413879247961a7910302124650,
    color 0x806379a904821a95a31857793653a478018457a95642521013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3328 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 3328] treecertify1096_3328 (by decide +kernel)

private def treecertify1096_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7048562a39a76218a56288397212a99480157656374071403143520 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6146 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 6146] treecertify1096_6146 (by decide +kernel)

private def treecertify1096_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9317247862a945078164aa859373a68346917943586560125013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6148 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 6148] treecertify1096_6148 (by decide +kernel)

private def treecertify1096_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x26a8809474a55961457913752685034a8761628374a9a1302132450 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6152 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 6152] treecertify1096_6152 (by decide +kernel)

private def treecertify1096_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x48753a2969322748a1765a859827145079869318657560613013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6160 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 6160] treecertify1096_6160 (by decide +kernel)

private def treecertify1096_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x76a385042489981a5733249564a7092a7541679824a501306162830 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6176 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 6176] treecertify1096_6176 (by decide +kernel)

private def treecertify1096_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x816a934242987529a583725a678a14506879a539648560613013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6208 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 6208] treecertify1096_6208 (by decide +kernel)

private def treecertify1096_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6272 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 6272] treecertify1096_6272 (by decide +kernel)

private def treecertify1096_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3193472a94a738658a21268595464809653a8976514760201514320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6400 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 6400] treecertify1096_6400 (by decide +kernel)

private def treecertify1096_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4892a7792417058a1540158a6253a0368479647a583563621013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6656 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 6656] treecertify1096_6656 (by decide +kernel)

private def treecertify1096_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1832a973540758892a45680972a690786a51a195763654123013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_7168 : Classical.choose (branch_form_goal 0 3 [524, 592, 1096, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1096, 7168] treecertify1096_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096 : Classical.choose (branch_form_goal 0 4 [524, 592, 1096]) := by
  apply from_cover_form_goal 0 3 [524, 592, 1096] [1156, 1282, 1284, 2066, 2068, 2084, 2096, 2114, 2116, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3074, 3076, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 78, 0, 0, 82, 82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 592, 1096] [1156, 1282, 1284, 2066, 2068, 2084, 2096, 2114, 2116, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3074, 3076, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 1156])).mp certify1096_1156 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 1282])).mp certify1096_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 1284])).mp certify1096_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2066])).mp certify1096_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2068])).mp certify1096_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2084])).mp certify1096_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2096])).mp certify1096_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2114])).mp certify1096_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2116])).mp certify1096_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2180])).mp certify1096_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2192])).mp certify1096_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2240])).mp certify1096_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2306])).mp certify1096_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2308])).mp certify1096_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2312])).mp certify1096_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2320])).mp certify1096_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2336])).mp certify1096_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2368])).mp certify1096_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2562])).mp certify1096_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2592])).mp certify1096_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2688])).mp certify1096_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 2816])).mp certify1096_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 3074])).mp certify1096_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 3076])).mp certify1096_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 3088])).mp certify1096_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 3104])).mp certify1096_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 3200])).mp certify1096_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 3328])).mp certify1096_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 6146])).mp certify1096_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 6148])).mp certify1096_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 6152])).mp certify1096_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 6160])).mp certify1096_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 6176])).mp certify1096_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 6208])).mp certify1096_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 6272])).mp certify1096_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 6400])).mp certify1096_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 6656])).mp certify1096_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1096, 7168])).mp certify1096_7168 ht

private def treecertify1168_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x61a742379a9b9038654a6403389a4065478b86458b17212012630, (packedPaletteRows 16 0x2c802d0806810340279402c880a20550c0a8424c1126084b030a6202b020d600aa80)) [(0x637948903a871526329647b3b3419065478581744012102528630, (packedPaletteRows 20 0x6c405e022e811130099404c80a221150c0a8425c121e0614d00a6203b02296010a80a4a0524215180a848)), (0x3207894b6b6a691a85a371268a935065478a71844b15302512730, (packedPaletteRows 19 0x17001f40078408a041500a6600f28098904c44022093102b8605c211a090d042068022c01121128c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x81334b0262586958357a43b76b91657448b7a97012472012830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4703681985b349b24a579a793b0654789874519212302568430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82519b1034ab76a3937a8564a687b035867396486b42102425310, (packedPaletteRows 21 0x11a00ba8015100a841540819104c482e2217104b8813c301e0853030981203401d840ac0895803aa0052402908)) [(0x1926b095738ab38547a527ab25764a43b858b3195604121041320, (packedPaletteRows 17 0x78809a104d02268091402694024881a405714008885c121e0294c20958042a0252412908)), (0x239855b4946316a971ba80659a81b650827ba635a834124024310, (packedPaletteRows 16 0x2e003e080b0107420791044809e240b10868123b4025840ec0875802aa005440e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24803850746a69569781965369a1243a5a4387a101325124890, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0857b13729a3b3a624a6b607465a749b0353ba675621241041320, (packedPaletteRows 18 0x2380138801a8045102284114088a0245009e50130c0680a2b08216010a808510424821208e884)) [(0x01338b942764680b257688a1465ab568730597319a24251014320, (packedPaletteRows 19 0xf001f1017500aa025cc00e5017120b8885c422e2055084a8223410aa048ec20b6024ac0252412904)), (0xa97190487738623a2536156446b3605498784a95b012102527310, (packedPaletteRows 15 0x57002b2015820ac024d0826810d0c0682143402d8416c0445801aa025440c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9408a326757421834a29575aa57094366954a08163201317420, exclude, exclude, exclude, exclude, exclude, color 0xa2847b41b36673835a87564195135ab776a8580042102521340, exclude, exclude, exclude, color 0x839756141387457239274465a483b56064283ba021561021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01247739a9665407a83b48b2398522a8b90b796a5641531021430, (packedPaletteRows 16 0xac100d401a881740249013c481e220f10878824c301a090d044a8185b0229600ea20)) [(0x965370a4946248157b256b741375980b79559b36a012302123640, (packedPaletteRows 14 0x1b800d40449404441220491014a68043102d8410b0085105250192410908)), (0xa678508494614825791459622653930b76859376b021301213740, (packedPaletteRows 16 0xae0056802b2015840ac10560222500f22089014c052d8816c20b6045a88212406908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b195a32882740a483a97b139a752958b07b456142531012430, exclude, exclude, exclude, color 0x3208579ab77638aa86356319a74148057b56404112402162830, exclude, exclude, exclude, exclude, color 0x02998375466a58a576641a568470a84534a9754112302123760, exclude, exclude, exclude, color 0x306a0a46281957529654aa95b6973a466938b8b112302423150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a52718b94838673942b7a962a759307a68876396421651051320, (packedPaletteRows 13 0x15c001a80550092109703058125c052da00ac2056041a88212410908)) [(0x0762798131484252b86ba749875a53067483a54b6431261051320, (packedPaletteRows 23 0x560126a00b4207a014cc026281312098884c41262055084a8224410960615024b80a5b0819810ac04b58052882d2116904)), (0x298b931a6a40577a23b185567246530789a415968b37621051320, (packedPaletteRows 15 0x4d10268109402a9403c882e404710268122340118410c0846025288112400904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06448b197a52527a13705654357ab0649ba6759132162024310, exclude, exclude, exclude, color 0x90286839b7547258364ab4563074981579b52ab131602129360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x096a24858b1a0a2186795952b8835670357ab56431621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b2781938950756363a42a592567434695b936ba5601721041320, (packedPaletteRows 15 0x5f0006a017440ba105d021e440f202a888443022108d030a80a5308255010a20)) [(0x4089385437a7a13915687564ab425298437b32a86901201712350, (packedPaletteRows 16 0x4c4055022e805330099104c80a22211108b8813c121e0854c406610430219500aa20))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x9035a2787634513878656a33496754678674aa8101202412530, exclude, exclude, color 0xb8729794457a35936182564a268448579a63808601201517320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43157262b4094766b3a5783795765b9395b4365102912032410, color 0x71a3428a2739b487ab0a6256748b6a3794b3756601821041320, exclude, exclude, color 0x718b47aa3968b25983057832959a84b6ab96756601321021430, exclude, exclude, color 0x367b438b491972392137564275968467895ab60051201415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09756708ba3382692457364a46513a9748583a57a912102421360, (packedPaletteRows 16 0x5d005e200300934209a04450096500f110b8605c211a0610c4056105b0119500ca20)) [(0x53487276ab308236938b47b546516508b7a6b587ba12142051340, (packedPaletteRows 14 0x308138209a101d010e8055280991014482a181303098124b1025808ea80)), (0x087ab423369293b573a565746571a05b496b419a94121026a1370, (packedPaletteRows 15 0x470022a0114408a10450222809140249803c880a180708468244b1021500aa20))] [exclude, exclude, exclude, exclude, exclude, color 0x21b3667494a5a40389673a44563a96b573b29a7015212052310, exclude, exclude, color 0x26a5703696382751389a892456a49580677a479315412024310, color 0xa95147038b53b8437825564b2a034ab74ab9708212108721350, exclude, exclude, exclude, exclude, color 0x3208a347631746b69ab8574479b948169b1a3a8012102692370, exclude, exclude, color 0x18364439b797a7a9b8574456276a4b3032a14a8026121061390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0255836a43b67905ba79561438a867ba1907819ba912132028730, (packedPaletteRows 15 0x15100a840928059102c809e20490c0484234121a0857030880a2302158090a80)) [(0x0371872623596507b675a3a48b345b361a86495a8912142042670, (packedPaletteRows 18 0x2b01018049a2055020e805722019014c501e220f10898604c1226088b03048123b022d8086a80)), (0x027983a253a15407794b7aa436886542930465936912161082570, (packedPaletteRows 16 0xac04150222808730099403c880e221504818215c0c220491014b6203b022d8086a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x096a7a863475498b8556414752805b798594a49212106276810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa957886a9350767906528476406598a73869a75121241041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14883329b9a73892a676582576407683a49a9b165604121041320, (packedPaletteRows 13 0x1788089011c480e204f0c0b8423c10820294c2056045b01295006a20)) [(0x8572b1939373a8b43870656a457a680b5974b9867521241041320, (packedPaletteRows 16 0x9c40460206a00d4085a0114882e2415104986054210e0887042b81854092a028cc04)), (0x483b691a1937a8276830655a4b93890a647ab9836521241041320, (packedPaletteRows 14 0x2f400f4405a045ca00a441312098882c421e180b04878213b0819500ea20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0658113639487329574298657403985694387a6421201751320, exclude, color 0xa52737884691316935564496a83954877894560021201417320, exclude, color 0x75438973462479a2a4568359018653799753852106212016740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x096575283471730241ba9783746284a953bb5a396921841018570, (packedPaletteRows 13 0x18049a104d022e8047280b9015c10aa06050146680531029810cc04)) [(0x058475a893a26417b26a04143b5876340ab6b74a3912132028610, (packedPaletteRows 15 0x3d4016840b4045a014ca01a404f12078883c42261811084880a534021810ec04)), (0x08761507b4a462a925ba949368178946ba33ab675912102428710, (packedPaletteRows 10 0x2f10018043a011c808e204f08448241c109e0486c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb23a09437a87a139b76541596b60ab3736b8558812102726310, exclude, exclude, exclude, exclude, color 0x025470834516a38a84763b361787a46b846ab69512102325810, exclude, exclude, exclude, color 0x493a704569518856b8779a36086547396759a30221201819520, exclude, exclude, color 0x643808937b2a62635649a7480189435739a74a0172102521360, exclude, exclude, exclude, exclude, color 0x58390a873471849785314539067453a9a37b4b92121a2025710, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x037515a387682394b86283a324b6890b457b64954921491071620, (packedPaletteRows 14 0x308158081a801d010e8057202b88134211e090f04228182b401d840ec08)) [(0x8b7a130965b427952864577468120871946394a80921303143250, (packedPaletteRows 15 0x5d40168817420ba045d012e805522018902c30160913030a6202b08198114c04)), (0x4a37106ab28759978620956298a39b760a8859b65651231031420, (packedPaletteRows 13 0x9c004c8026101304098041a8055009e40570c038121b080d8116c04))] [exclude, exclude, exclude, exclude, exclude, color 0x123a478bb6075a74a836539b1885974b847ab56052132021430, exclude, exclude, exclude, color 0x356909a88423b28431457ba8690b2956695b8a5121304146230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x367b83954489a624a860757a89519548076a46575612132021430, (packedPaletteRows 14 0xf10078203c0415081a8113280b9105480822211102b6205b082d8116c04)) [(0x27581968a40a2337b560789a685b93076a5a465956312b1041320, (packedPaletteRows 15 0x26100b0405808bc020d401e880f4087a014480ae2095102b8422412120896c20)), (0x8437203a46953b17986574b61840489713697b48a051202612350, (packedPaletteRows 13 0x11880bc045d020e500322099015c420a204d0c068212c0c2d8416c04))] [exclude, exclude, exclude, exclude, color 0x3659478b528b0a742a365a7386a854761479556012132021430, color 0x3a9962ba40514647a37062b397045782465a956171536012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x94372815086a4658a5327183309725485836765142716032410, color 0x5133ab9609a84623065a24584650839768a959a281241041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a971486b8539506437b9876256376b7485794585621321021430, (packedPaletteRows 8 0xbc400d402a8809420aa045500a650170c0)) [(0x923a608978ba3549b74858ba1573607ab95465a75612312012430, (packedPaletteRows 15 0x5e08270105500aa205d081a600f280391024809a240d11068825412020881014)), (0x3b69209a8750854994a7678515637476a80a48565612312012430, (packedPaletteRows 11 0x1e800f08078202a805d102e8417408ba012421260613024))] [exclude, exclude, exclude, color 0x8b730759954648a219a36a45a863a1697565449102302125730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14290497358806a797843b856b2a87694207a6195632131021430, (packedPaletteRows 8 0xac022500aa109104888214c0c2a0495014)) [(0x2a498765357b0148947130a56ba185047a6748265631232012430, (packedPaletteRows 13 0x178408a805d10268415402889044442221170c0b8225c10a60613024)), (0x70342068b59139479a1736a545658372a6987695a621401512340, (packedPaletteRows 12 0xbc404e0802809140229801ca00e404511028815c302e1091042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x072831a19494306874956933b5597820a567256421871021430, exclude, exclude, exclude, color 0x316843ba7598385a49786456206a85399536a56021421021340, exclude, color 0x093483785979a212693155a667804539a78532a116202568710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04b88563741a621b2949ab13b9737906458584b96912302523410, (packedPaletteRows 11 0x5e802b081544079404450222411108a86054122a088b042)) [(0x0ba885929451653834a47b237b46704298a549677912301612830, (packedPaletteRows 15 0x5680032011500ba2015022e8097402a9401c882a405110268420c109a048d014)), (0x3a4824b77961085bb369076578a079a368b86b375621421014320, (packedPaletteRows 7 0x1e1006881540249014c440a2113030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x073860a8461543297845a63ab8785a46a654759212301216730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04850549179383486b593546867925b4a856479212301612830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x069872964933071325bb872574687a56b90ab7395614521014320, (packedPaletteRows 11 0x350822808d40249405480aa204908438225410860611024)) [(0x03a47823b388ba1286560b27b95497a50389ab435615421014320, (packedPaletteRows 15 0x56802f10134027980548826404f140789034441e20570848824441086060d014)), (0x042783b695b1037813264ba4576397548a0b64a75621851014320, (packedPaletteRows 12 0xac0455020e8091300294044422220530c0a8245c109a060d014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa1287359473a8837a25644958259a4177834960061206415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb498294610387135762257a6036758946589756321851014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x267812b5304a86379a59a849762a0597364846795631251041320, (packedPaletteRows 8 0xbc4016082b0091402b94004502e1815084)) [(0x0824351374a90297a36b72a9685753a6840648975621561041320, (packedPaletteRows 10 0x22840f40499101c502e220710248244c0c260497014)), (0xb82a63137a039237b4570245a8b097b65a4965745621561041320, (packedPaletteRows 15 0x5e802f10098088a2045081281114048a014c80aa280d120688454302a0847024))] [exclude, exclude, exclude, exclude, color 0x086217a539a28275b8b9478ba4470ba846a5756331251041320, exclude, exclude, exclude, exclude, color 0x2167a95330926845277564976586743aab49756031281041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01669332684975b25742a8978540793679865a4431201751320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x356a240769751849a84193567a3269a8675297a56501231012430,
    color 0x69441370879a25813327aa6958349065478876940a12102526730,
    color 0x03178264983aa9207793a7428569a584360576316514651014320,
    color 0x543246785a980796386710a59a23576905a285648112131024630,
    color 0x87097346859321a6139a26542a897530867a56780641201415320,
    color 0x235a86947874a706539180a44654013a876786249611252012350,
    color 0x409388362a7274a8753a165452791650387a86759011204146320,
    color 0x072a94a95683101862382a5786435a74890943876421561015320,
    color 0x570a3687895372942a5934a1916586890a1754650412302126730,
    color 0x3187527994a2a953a752356469a48635487463a78001201416320,
    color 0x90a5863aa76452792387568a45671908364371488012102421350,
    color 0x21467372a5330a89982567495a28a356749768955601841041320,
    color 0x2574903596a81a458970823a69774863059a48726513162023410,
    color 0x40576712183297237985649a645a9304857685948031201451320,
    color 0x0a5418353782a496732a4675819654970586a6a75692132021430,
    color 0x206a8539a341942871a5644897a648093579a8457031201516320,
    color 0x456703a2985167183676542a74992084357a85947031201412360,
    color 0x617a304878452672358564294a7058439673947aa091201651320,
    color 0x728930659a418a73531a20a926745a43980676896541521014320,
    color 0x6743204985a149579a153564795a62843673a278a801201612350,
    color 0x067882a96a3315479386746a4565730481927139a915202412360,
    color 0x0752289a95774a583643674a836a9206358658798611401312540,
    color 0x932aa40976586a1578365442a8730829467894730751201612350,
    color 0x23890a3570763898462a574a5727486a5306738a5611241041320,
    color 0x67a23804496951a7163875648a95682a457243987401201512360,
    color 0xa73a0438639562142861975496840578a36985a38512102427310,
    color 0x286405638a950397a577a89371847985a6035746a612412024510,
    color 0x9552167aa47a2879384605274860a839567863974831241051320,
    color 0x947a05786275646924a54143a9136015879a65398012302123740,
    color 0x15a9985737083a843270659a45243608597375a96821241041320,
    color 0x8640a5746a5239285a95646197819083467938160a32102421350,
    color 0x39123865a73a09a85290a62786490657834894765641251041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2066 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2066] treecertify1168_2066 (by decide +kernel)

private def treecertify1168_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x397286935b270486851b4127ab6754ba976724b95610531012430, (packedPaletteRows 21 0x78803c101e022688114209a0434c002280d11068815c3012109504888184409298412b0085405288112412908)) [(0x4872569343890486a3615b291a97592a4787a8b65610536012430, (packedPaletteRows 14 0xb40098201a0414a02a440520208a04c112a060f01276105b022d5016a20)), (0x2a78b4935382048715b67b689362572ab64684b75610531012430, (packedPaletteRows 15 0x57001320154401a104d022a804114098240c0c25a00ec08958052a0294412920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x29a364676190287a9143b92546735a48475a887130512025390, exclude, color 0x0318767449374854a2a0528539925b0758ab765123616023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2985603488ba36a5413b9675a56b1549a1ab92847540212012360, (packedPaletteRows 19 0x4f00268109220590104502e20870c088421c110e084d03076103b008d600ca8065103a80a52406902)) [(0xa465b0134b8315a9329a8675289925a8b85a96347940126026310, (packedPaletteRows 17 0x78204a10250116501120208a05c300e049101236803b081d8042b0035403a881d4042920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x026a3748b9439a84879386a7199807424a26965121376021430, exclude, color 0x2785195aa3b0a3687b369b5936789a6a3982746150182021350, color 0x41269a87384043993a841756839a57a761589562107a2012340, color 0x2348709679a96a45b40566734a7602a82345756113125023410, exclude, exclude, exclude, exclude, color 0x4238a7825056719864927a4971538a65a783156310642012340, color 0x03466a52345793625a1887358994078678459a9121203714620, exclude, exclude, exclude, color 0x499803748a2a9a2615b686521a8569351798a56210353013420, color 0x60a58213947565a48186bb2a980b3624639810b312504142350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56a3b091445b8582b93971762a32986a5145ab98a810321026530, (packedPaletteRows 16 0x3d003e021aa00f4086a01448802280908478245c111d8408c0275103a808d240c908)) [(0x2157409784664b8a9545ab93b58381597b8a1259ab10232032140, (packedPaletteRows 21 0xfa006a200d080e808f280790104501a090d0446821440c0e048cd0066101b02198052b00a510324819210c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0419b384352baa932b6087a5988a5b0482a9b56142931021430, color 0x73084247459a5b5839184a89b456712b79a355a013202132740, color 0x671b573698028289755a6456489673326a45989130412024310, color 0x43a7905824067189a4793715a42983872594a56615836032410, color 0x96526347458908795827215a0896543a28679a4117343023610, exclude, exclude, exclude, exclude, color 0x278b65468043a6599ab65b19138567a398b5159010232132740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21765b488470a93538a49965a357878a94242a675610321021430, (packedPaletteRows 18 0xb0117500b98034a00e4401140b8905c442e211710478223c0926024ec4076105b022d5016a20)) [(0x23967b8498a0526b7a493a76836591796ab4ab755610132021430, (packedPaletteRows 12 0x2c105d401a4041140a8885c42220909042562023082d810ea80))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x34264a3585a0ba94859b81ab6578416a9682556210932021430, exclude, exclude, exclude, color 0x47987a638b02846934252763518b59786b49856110356021430, color 0x015624874876938b46a028925374b60593b4656213751031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4538504a9703986873b6b94964376874525467b210121621530, color 0x2a34a58751034786875486a9723aba5248a6756110326021430, color 0x2469a3493705768375a887285a7891464a82556110632021430, color 0x241869a8350a284945a389567375469a4895256310162021430, color 0x2718057a35a846423a897956377a465848a2556310162021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5183b296a3706ba9897a3675465958b767a35b89b710212052310, (packedPaletteRows 15 0xd0812811122008a01440aa108904888183404918808c20460122a0114408a02)) [(0x2188974aa43032b835b6998a496b369a86ba53925610642021340, (packedPaletteRows 19 0x56200b040f5001a020d009e601120208a03c481e220f10478815c211d880ac2076013aa01d440ea02)), (0x4137a684a83056b932ab5b982b49231a68b91a365610425021340, (packedPaletteRows 14 0x1f400982069803ca01e440f20208a04410a6048ac4076103b00a15012a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x3a54283959b760898235b767899b3a16b8a3264210156021350, exclude, exclude, color 0x3825647887740941b5726a96b69487293465865110532032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27190ab4b3a95a3b768729676487b9749a32b56310162024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0128934ab737496a47290aa53722ab5096a879525613616023410, (packedPaletteRows 15 0x46802f1003408898044a0124407102b8603c11120496c4056044300a55016a02)) [(0x07a8425aa75189b448990ab328734980565327a85612136032410, (packedPaletteRows 16 0xbc043d082e810f4046a013440aa108304868211c091a0252c40a6045b009d5008a02)), (0x0188a2a4b757b3644539baa3b7834085b642b9a75612616032410, (packedPaletteRows 13 0x18407a200d020a6011220890114421e089303096204b0221804aa80))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28417657969074b45362ba5381b4583824b6556013182032410, exclude, color 0x314972ab9280a747358a578948975a289453756012513032410, color 0x43295a469b397847ab6187257694b527b658356010513032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7918b942036986a4823a286123a6483a268b9564101a9032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1785a0583b746a863b967425a679b4852b243185a730121021360, (packedPaletteRows 19 0x3d080a810f4047a012ca016441710248601c21120913044b821440c2e0250c08260122a0194412a02)) [(0x1a65905848b3972374667582b96b2395a95371847b40121021360, (packedPaletteRows 16 0xae0055402a8811408aa012ca02e20870c048425c112e0493012761052a00d440ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x68273963499a2473a25a9546073a58a85147229101642071360, color 0x48193a829b038a7953bb527474b59838b7954561207a1041320, color 0x42359ba97b384a98a83817290a78b478429ab65102173032410, color 0x983474535747628b63a94569810564877629b62101232015730, exclude, exclude, color 0x1737a85606962497495a925795672a289513756340181021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a9b9418759074582a5736b91267382a16b4b6955610325021430, (packedPaletteRows 14 0x2a88154088a025500ae500114098844c411e108d03088123b10218410c08)) [(0x23b8084945bb316894875176697b5753691a62795610242012340, (packedPaletteRows 12 0x3a101d0082281510278425c112a0855012a680531029840ec08)), (0x315848939760987a6a275ab8b2a6327186976a595610325021430, (packedPaletteRows 16 0x4c801e082f01095001a0424c02650011404890244112205704868183c04918808c20))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3469089a46506a2174576698572715487239487110323523160, exclude, exclude, exclude, color 0x92763a73650a841523486781b54b5761a56b884110432027a30, exclude, exclude, color 0x391750a5680876145362747289281946b493889120353b42150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23b40549a6b586a9b16675975841a35b981952347930212012360, (packedPaletteRows 12 0xac40450092501120208a05c482e0611012468043101d8116c02)) [(0x76bab04945323a691530568a72b317608913ba575624215014320, (packedPaletteRows 17 0xf8807c20460227004d4086a0124a02e241711088845c4122091301286804310258110c02)), (0x674a07688a99815b35413742a975927a62b87a65b91024b012640, (packedPaletteRows 11 0x36200e840520208a02c2126084702418091b100d8106c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0xb86a013448745ab1a967559481b598259b6849a330126026310, exclude, exclude, color 0x8457b31a46a60324a57629852765485b847369611032302b410, color 0x031795a4a8278469a3875a32896407a88795a56142931021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa3b1784b9380ab6425747a927986b3192a37656620141021340, exclude, color 0x714a46b9520873689712632589981569485a756230356012430, exclude, exclude, color 0x37a2a358540976580474967a940a53748163556121268014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71b40129ab8a67243579a66398234b658896a5415620831031420, (packedPaletteRows 15 0x3f001f010f802498044808228170c0a8425c122e0845030a6205b08158116c02)) [(0x748a015b9b4a26832942956b98536a59b1a3578b5620131031420, (packedPaletteRows 15 0x3f001f080f8207c045d10128089402891004501a21170c08818440915a012c08)), (0x12540a756b942783694a8297a6573956a34971a65620131031420, (packedPaletteRows 17 0x178408c105d10228405408891004502e1817048b8225c109e0496d0086202b0821810ac02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1376b249b02a85734598622857398564aa5981735640191031420, (packedPaletteRows 18 0x2b00575003a0234881a4041140b8905c442e2117104a8813c0c1e0495012a6205b082d8116c02)) [(0x739a15683037642a4794a6b267a823a9591a6b575640121021340, (packedPaletteRows 17 0xf880bc041d082e81114043a014c8082281110468425c1222089102498095b102d8412c08)), (0x187a02b5649578324956982896b9684ab7ba81655640125031420, (packedPaletteRows 16 0x3c100e020e841528039103c8082281308448211c0c0e048f01236203b080d8106c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x268a05574a747b6a7b53b786946a538a3429656110232032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56ab025943636085b845a97687b4918674327ba47910212312a50, (packedPaletteRows 12 0xad00262017010d408098024a00e280704838214c0c060493012)) [(0x254a9365b4608749a63b86b73547618a354792a48910212012a60, (packedPaletteRows 13 0x178809a802d081e404114098904c44262113104b8605c210e0903024)), (0xa05b28a9436368056947b74585769153748b45739710212312b60, (packedPaletteRows 13 0x15a002c8026202b0815820ac0435081e220510238245c109a0603024))] [reject 0, exclude, exclude, exclude, color 0x254530671a89756a8361649764838a5493248b4013212092560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x675a269437089454b38ba19a72358671b85a497210214016520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x236506a7ba474b96a35b44569851935a88b6a2375910212012340, (packedPaletteRows 14 0x1f08118027a204500a2404114078605c211e090f0448821540c060491012)) [(0x602a73905743846ab56844579a7a728b112378568b10216512340, (packedPaletteRows 12 0x6c4005102e8415404b9105c480e180b08498241c112e0615024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x037ab564716473b8593490ba782486078645756121825021430, color 0xb80430968a3ab64a53844565a9a581126385796210216512340, color 0x8a26749948039874b8767b3561a24939b4268b1120613032470, color 0x827b4baa933087453a469456103897973825b6a015712512340, exclude, exclude, exclude, exclude, color 0x8466304407985725ba5b4b742756183b2a168a5110323823640, color 0x6842717b9306538591457a94538976259738679010212642310, exclude, exclude, exclude, exclude, color 0x27a083894926a97a4309565787a506a49678256131632021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9073572ba491859b36461726934480765b562a748b12301462530, (packedPaletteRows 9 0x158809c015d0096601528018605421060857012)) [(0x3589456768b0479324b7369a482b827531235a6ba610216018540, (packedPaletteRows 11 0x1e800f0113408ba02148822404114048885c111e060f012)), (0x2536046943aba73897a8531748578b564683524aa510212072610, (packedPaletteRows 10 0x2f0817440494004500621170c0b8245c10a20613024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x649a310b243086a2b79b5675a24596b731b76a598930121571320, (packedPaletteRows 10 0x1b01095004a10250112805328038812c212a060b024)) [(0x2474310aab9086592b665797b24b59374167345b8530121671320, (packedPaletteRows 9 0x58809a042c880e2417104a8605421260917044)), (0x2947056334862718729ba5794b8814693a1b98545630215014320, (packedPaletteRows 10 0xb01158028a025500aa4041140788434121a0857030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x183725a748089a61278287655a96739a4531765430261014320, exclude, exclude, exclude, exclude, exclude, color 0x38b47a7608b42386257984b662983b71b532656190147021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb4932717a0653989b5aa87527647a95863a9b5716510621041320, (packedPaletteRows 10 0x2f10178408c105e021284094043a014488022805120)) [(0x386409491b573897b84763123b6a4879228675415610525021430, (packedPaletteRows 18 0xf4007880bc204d082281154042a0134a01a4401140788854412e1815084a8225c10a60615024)), (0x2478b28560a689a4b57156978a2694a78395a6475610231031420, (packedPaletteRows 13 0x58203c0155080e8057300794004502e2213108b8825c40aa0603012))] [reject 0, exclude, exclude, exclude, exclude, color 0x946823739579a328518a7465037486a72b439ba101502184350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x264b5367084955a164a094986195a468592a48b131232012530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x748390426925a3576a9482a656a3975a8816a9456510312012430,
    color 0x8237447096929513a693855a76405a3673185276a012401612340,
    color 0x02387584a9244a9746713a683a175790a85985276511532012430,
    color 0x95648023573a54a8219386748719274951a87695a430216016320,
    color 0x293574a83a690a783418506786975039689712656511242012340,
    color 0x3674106a74682495785a2a465a81698a429385719510232031760,
    color 0x3879201984564a281656747a625a5469359376814510231037820,
    color 0x07637a9443182a3654286903a9157248507859466511856021430,
    color 0x36217814758a073449a358929a5684968248a7965601352021430,
    color 0x271373a89560649868357a5446548637a8a542375910212042310,
    color 0x89374289175205483a4875a615956a47949a163865012a3031420,
    color 0x03174a7648929847265807a693554960a97a85626513512023410,
    color 0x7a638135854a47532186741289525439a947a6854900126026310,
    color 0x69852734437805965276aa093418a046578a65277911232014630,
    color 0x5026874949891806a532a6346577a61396893127a310352724150,
    color 0x24390416aa783985749153689759587627125a495630621021430,
    color 0x17527a49a08943a43592876a4579867a2836912a5630161021340,
    color 0x59632065347a68754751a7388a7410a8643289349811202412650,
    color 0x4779014a963a2837839453625839684962a567496510a52021430,
    color 0x268301573847438a694a3a9754647a95857a62949a10212062310,
    color 0x2504819a7839640a354a375976848793667382593a10212652410,
    color 0x2a89086a5761981325775a94826493a78a6174586530421014320,
    color 0x93a81317506598348674a55276484537a7a148396520621041320,
    share 0x70480ab53726528a24a7682bb26935976b856347ab13101341520 (packedPaletteRows 0 0x0),
    color 0x985603686a3427592739a876546a09835392a1857514102421360,
    color 0x95680682479896a345334723a57739a565213749a410214012680,
    color 0x0a751953249805467a2a68682748643755138a679730121481320,
    color 0x04273054685a744a958961782a1a81597537892a6912303123540,
    color 0x137a2924137a466598a97382765465807a8451965601523031420,
    color 0x320758456a4698784532a969745891a36938a6255610172021340,
    color 0x72038439a1a5769735a861a569867259421985475640231012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2068 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2068] treecertify1168_2068 (by decide +kernel)

private def treecertify1168_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xb07793842654165753ba9a06239b8857b044159ba02123a814530, (packedPaletteRows 15 0x5f001b100d28079103c809a10830489818440511a00ec08658022a021220c908)) [(0x32794850b5a34568b67106a918947a8370b73a986012426123540, (packedPaletteRows 17 0x13a003c081e022e8405408aa021500a2600b28088903c4096109504478093b4025810ab00))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4970913a6511bb6a926037a3596528075b749a0321454274130, exclude, color 0x3950670a649285a4a89a8417a28967058756250112373123640, color 0xa43718699768753398205a74565108a96853129126242041370, color 0x7086943046325689415571329756170339572a0812148723640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47a33a51789738a49b9639638a560487697ba10251102826530, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72b845a4198b4837173b0675ba636045863598b4a512127026310, (packedPaletteRows 18 0x2710018107c0115020e8085402598044881a404b10898601c2125a006c02a5804a80a52214902)) [(0x6b88a2704a593516542a149349606548793a58767021203139820, (packedPaletteRows 22 0x2f800da009c015d400e8817420ba045d012e8051280891054302a108b03018093b400d804eb0095405a80a52216902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0xa95177802865a692b633ba9619065487379b8b9521203817520, color 0x19ab9a5378b68ba7ba907652786098632519458362121021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85216a70b98241395849376b3980654787a89652b031102726530, (packedPaletteRows 20 0x5e0026042aa01530039100c80aa2815120488854422a209308448182404ad8114c0245802280912108902)) [(0x6b09713a5a189b52a875292476505967839184a64821303673120, (packedPaletteRows 16 0xbe0045102e8417408ba025d00a650031400882542122090f0307809034011810ea02))] [exclude, exclude, color 0x3895727a76403b2386a14a69065478a61b4529a021312416730, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0xa47543907ba657294652a265140a8579396a490121303163720, color 0x849a77562b55457ba26081328783a73b1896464021314013520, exclude, exclude, color 0x02187379a545a59a878063965898670a4a69565162321021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x419a64b530857b657830a7b2390584672764596812b21021430,
    color 0x0427b5a548758298ab71605984394708a79b468312231031750,
    color 0x824aa9353635a9a84160375369058467b698569412821021430,
    reject 0,
    reject 0,
    color 0x824534989567035874690a6839057468b69456a312121021430,
    color 0x5738765994506481963068428475480397245a9312121027360,
    color 0x0247338697897a689541857a659367505a48965412321021430,
    color 0x02483a9647a96787ab318b66b89706bab89a765312321021430,
    color 0x574ab483953029ab1970ab52365750b98925496112384024130,
    color 0x628845639b0744a9b7306a7b85057468b47859b312121021430,
    color 0x5893a76982732a6b6834089a649857462ab9767012151051230,
    color 0xa4235b45462b5037385609297a06a79bb916497131172024350,
    color 0x82679a39353a40847a908a7965058467b847665512121021430,
    color 0x5144907b26783496ba095372569a640b69a530a213721531420,
    color 0x235986449504b1b6506848479559b86768795a7713131038240,
    color 0x0284698b5737158579aa37b86ab9704a685464a121402612530,
    color 0xa19794b5693085767830975239058467276456b412b21021430,
    color 0x0479938513546867576042486759740862489a8312121029530,
    color 0x71433a6b30759587998036b97805846786945b9421212012430,
    color 0x98a5064547307b6b435763863b9545789064587212121021430,
    color 0x354a5b87632b3a88a569437a72467456b967260012101721530,
    color 0x47380a919793648a947708663a5864098467a65212321021430,
    color 0x5a746858b6103478b360728b3a057468a2b8597412121025430,
    color 0x497a5a367504a1497830625798058467a247598312121025430,
    color 0x597456798039a26a3360813a75058467a164598421212017430,
    color 0x744539789a50643689508645a81205979a875a7213126021340,
    color 0x266a594b854073a93ba057ba65057468a48b685312121021430,
    color 0x283a69489535ab49a73065ba39057468ab87595412121021430,
    color 0xa0763629654a74758b79a945735206948942508213101351270,
    color 0x1a3b8ab720548743a98058327b08547b57b92654123a1021430,
    color 0xab8a4693307585369930ab5239057468289457a412121021430],
    shareMany (0x74813837594906ba37860654b27a5038725ba4386412126025310, (packedPaletteRows 16 0x7c403e009288094084a022ca0064413140a8824c12260893042a80a5b00a5500aa02)) [(0x4736b104a9527a5bb6a836948410574685ab83419021203163720, (packedPaletteRows 13 0xb8027a1045021e804d202b890542122091703058094310155010a02)), (0x0579636a7938530a2a87a8b9496128690b2819766413127021350, (packedPaletteRows 15 0x56042f004b5005a1025022e805720238814430120917042a80a5404ad8816a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x749ba068672385136244ba74058467653479a50121203137620, exclude, exclude, exclude, exclude, exclude, color 0x823755a87480649a6304564a068457b574316ab121123073820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x413baa659577983a679b5337a9b05746826948578b01212012630, (packedPaletteRows 18 0x1380098404c041600868103402b94034882e4055120a8821440a610810445818431021500ca02)) [(0x71385254ba696487389aa76493107645852619a44801232012530, (packedPaletteRows 16 0x7d005e2027080f8087c0144a02240530c0b84204112a0296c4096045b00955016a02)), (0x21374a768535843a9584366b981065478b7812644901292012730, (packedPaletteRows 20 0x6c0455402e805530079403c882e4053120a88454412a204b04808222c108e061701236045300955014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x68279a495647226385a431590574681a45287a7301312015630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb5068471a6712579b83794943a8065478258964b8931102426530, (packedPaletteRows 16 0xbe0056202f01058025a1054a00220950c0a8420c1206084703028095300a1500aa02)) [(0x42b65763a94356138a0685b8a47845307538a9b49712121024360, (packedPaletteRows 17 0x158800c083d400a8105402798034881e2401110b8843c40aa181108488225302155014a02)), (0x469b81078792a1ab3552a93579605648776248919031302127830, (packedPaletteRows 13 0x9c00bd00260413010d420b9805ca02a441720218842c04a9500ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0579753bb3a462898974380ba46152ba709689751921413023740, (packedPaletteRows 12 0xbc4056021684154085a0244881a20570c0a82414050e0254c40)) [(0x037b154953446a819287a83424b657509b268a758921603123740, (packedPaletteRows 16 0xe005604268407402b9802ca02e440311018840c409e108504898185405298816c08)), (0x0167457a835a756b6389283a54829b207859a8363921413012740, (packedPaletteRows 17 0x18400c080d022e808340249803488122809120b88254302a0915044b80a4c04ada00cc08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x536670b412b751a427ab823a476b805736a8709231402136540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x589309863a62b8b650749b41a826b90815693a9421213013540, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0136275879864b34baa908b573148950b829a6515641232012430, (packedPaletteRows 13 0x15810bc045d021a441710878603c21260915014b6805310298116c02)) [(0x8794940662341538b7b524a62890654785731b8a1b21103536720, (packedPaletteRows 15 0x56022a811330049014c4826221510898824c40aa0907030b80a0340298812c02)), (0x08652594b370a89b86180764175438a9ba27b3197931262a12360, (packedPaletteRows 13 0x158028a04250122804b22059015c30121089044480a540495a008c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x93442065aab847ab487356817308b67a278ab56131262012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35044988945b85a17629a27b065478751b3a4ab221303713520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a48657759b2a642b35653a7a70b49314598ab7132601213460, color 0x0796594a60824684873748b585279053b812919321613037260, color 0x08b6724510a8459972a14a8957a930a29457b79331582012380, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x035867b43a2b972a784809794b619a807976b5325613152021340, (packedPaletteRows 15 0x5e202b08075002a1044809a2409110688254302e1095048a821240c09880ac08)) [(0x7658389b71a706a2970456b2a494395b7239b6585618126024310, (packedPaletteRows 17 0x138800c083e021f00574084a0244a02a440714038905c42121083048a8180405158112c02))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x12484665a09a8ba9106759a7565098a8359b459332121024360, exclude, exclude, exclude, color 0x0819a78152984a6723709295734759016437565143268031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97684b63259349088a471029a348708546757918b721352012630, (packedPaletteRows 9 0xda009c0434a01a440d20248885442122055048)) [(0x45b57803ab71392537ab86919736a08546762a7b2012201618530, (packedPaletteRows 10 0x134009900ac4026101302098085a1054210e0611012)), (0x678ba9631569ab0835972018539b7085467ba8294812351021630, (packedPaletteRows 8 0xaa8054482a2215108a8824c30260897012))] [reject 0, reject 0, exclude, color 0x91a63274b734305785a80934398706548776468251212019530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75b9301ab35372a57389b9478108546787b941a421102428530, exclude, exclude, exclude, color 0x5963687914023453938012974808546762894a0712251417630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81a69a6259b30b42b543250948908546763a9b587b21313018620, (packedPaletteRows 8 0x8d00462026a00340259405488262085030)) [(0x562680a4a7893712b476342579a085467483975a1a21103538620, (packedPaletteRows 16 0x5c404e102688174200a023500aa5005220b89044442221130c0a8424c11120847030)), (0x3a56680a2791493576244925b7a085467854197a9021303718620, (packedPaletteRows 10 0xf0043440aa10550122405710868811430060911012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x361460875aa1884595842a75085467975634140221303713620, exclude, exclude, exclude, color 0x577409a546382a5b2b396659086457384a7158b121103637420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b48628a879295973b340679a360654871a96475a631212014830, (packedPaletteRows 9 0xba005c045d022e8083402788404110a0853030)) [(0x38b790b1ab85a34398253a64a7b065487789a61b1a21102527830, (packedPaletteRows 18 0xf40139003c04250802808f40249104c5012241311098844c4116181508458242c108a0605012)), (0x854b2673678a0578543096154a8065478b2178459431212012730, (packedPaletteRows 8 0xba0134a02e204d0c0a82254108e0617012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb79649a2563299a7358024318a085467a2754a7801312518630, exclude, exclude, color 0x7a4266879055764309819537085467269a78545831212012630, exclude, exclude, exclude, exclude, color 0x2a47176884a42b6b80a637910854671ba78269a301132627430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x246a849b859a07a8577034381940754681457289b761212012630, (packedPaletteRows 11 0x2e100f0107408694034881a405512058604c210e0915030)) [(0x9573268251843746b9b647341b90754686b24851a701302812530, (packedPaletteRows 9 0x13a009c404e0427004b42079803c808a2217014)), (0x52a79339642315b8547a69836a9075468645178b1601102427530, (packedPaletteRows 12 0x8c0415080a8053300a94054882a405712088844c41262049048))] [reject 0, reject 0, exclude, color 0x764539a92470554872089861520564873974598121363013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2143587906559679403765940764856548297a9381212012830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x74015a81396732951a64a68359a570468692a7850421302827130,
    color 0x3a052054a6487295987628144972a768a45654378a11303173620,
    color 0x52387a16964309489768067578a56409819853744a32121021360,
    color 0x5238a980767249653a62a24994a06547876891a34011103538620,
    color 0x390a6823559142674789681a7a548605759827a307214031a3240,
    color 0x7a28360148695349a724a53689706548795418265a11302726130,
    color 0x081486a3a915364875a997063a289297501249a86514326021430,
    color 0x953645973a81284747532068874a9645776291a4a801132026530,
    color 0x6309846a756172535a43a2963490574682a851474981102728530,
    color 0x2531470898a89243793aa2654910754684689175a031102625730,
    color 0x8053608454a91a2845237667934a793544a395687912108263510,
    color 0x28337904a5842394a776a3689350564784a718625011102628430,
    color 0x89342085a794916535a40a9765a3776a405247a65611232012430,
    shareMany (0x04543297a3517859b8b647896b257046878361499a21203163520, (packedPaletteRows 3 0x7001b0209408)) [(0x8241308a95619378960a4567a15a6570842589a75673124024310, (packedPaletteRows 12 0xbe005e402f1017840bc0846022f0057500ba2015020a8097402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x7029a65888341529a494376a379560478158492a4031102726530,
    color 0x79a5255968034a48a9a4031347907645826148796831212012530,
    color 0x7946823a35920a51a754089663519580467a86749411232078a30,
    color 0x2638948aa76759384a5613088937a54676a492155001242712630,
    color 0x483963242a507396867aa08357a94085672a85495611712012430,
    color 0x65a908934a5846526421755786a30a89693a42187012301213450,
    color 0x24733806591a26628a974545893065478867415aa011302574130,
    color 0x24978183570a49a9454507568910764581a587296931132028a30,
    color 0x4827657979303218358aa03696345560478a58628412141029730,
    color 0x0845869767a243193a14a3567a87604589a582675012103237910,
    color 0x944726387a55084365390718a790754688216a75a531212012630,
    color 0x20a586431265194a9597a66479856047878942610931302172530,
    color 0x072953875a639835649417856a2490a78681324a7012201461350,
    color 0x6036959787421328a4a239453a905746859416871a81102725630,
    color 0x34a9046a9152632a3752397398a065478468a1979081102528630,
    color 0x3880966974731576a4a5325a4790754681684a279421102528630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2084 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2084] treecertify1168_2084 (by decide +kernel)

private def treecertify1168_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x13846972369a0a87297580a25b4704ab9655781ab534121041320, (packedPaletteRows 17 0x158083a101d0126600920298884c4226204d0c0780a430221808cb0095403a42292096884)) [(0x039847b86972b62861731028597a37450864b3575612451014320, (packedPaletteRows 21 0x158043a2015022a809328089015441261813084b82454112a0495014a6802b02258094b00a54052422d2086884)), (0xa378473a2957b29a619b1029b570b5483a649a875612451014320, (packedPaletteRows 15 0x46802b01018043a101d009a440d12078825c3026108104486043b010d6010884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1b78382629aa8967b7aa2974408379a634b1865064121041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1896285970796823670276544057389669418a5334121041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x014a627343587a89682956425a6860a47b8935149a31201715320, (packedPaletteRows 20 0xe005e00ae8055220a90114502e204f0c048243c10960297012b6805b02258056b00554032809d210e902)) [(0x79a43026ba4717362b8a68b8275845b7a35164875601521014320, (packedPaletteRows 21 0x13c00bc044d402688134209a0445010e805528008885430221097048680a4302298052b0035402a80a52112902)), (0x64238918b754564ab3a5068b9a72506871ab6395a934121021340, (packedPaletteRows 17 0xf8806c04250226600728098904c4426208b04828123b40098104c0275802aa01d404e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2714365938698755978a05468637a56738249b9104212042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3054a2738ab9814364295679a94805a3718a3574b921201715320, (packedPaletteRows 14 0x3800d4204940348822181304468124c0519808cc0265403280812088884)) [(0x385b70841149719b9b4a27a6b6095748a49763ab5621353023410, (packedPaletteRows 16 0xbd00451022811140208a004441a208d084682234090a0285012560142c0295010902)), (0x120837489a8b3a1994135667a493058b7b79a5240b52102527310, (packedPaletteRows 18 0x2b100d408ba013cc0224411202b8811c3012108904438215c0499808cc0245801aa00d404c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57948ba8231a5287662ba9439578ab173849506021401514320, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x746a10793b42836b37695a630ba7545423a960a152102524310, exclude, color 0x52347863798890256096a5907236483682714a1142151043750, exclude, exclude, exclude, exclude, exclude, exclude, color 0x942a3584467792a8b191a57b768459a31976560012303513420, exclude, exclude, exclude, color 0x2578b6b79ab766a19084653690a4b78a7429659114252042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a9ba086746147259b4a846b4393098762319b6a5621301213740, (packedPaletteRows 14 0x3200f802aa2055022a809728028092b4015810ac0255801a8095210a902)) [(0x71034934ab55628aa56b478a963065748258b1466912302721530, (packedPaletteRows 19 0x3e021f00554201a044cc00e441314098904c44022093102b860540901a016c40a6044300ad4050940)), (0x720351a896a5b13985769446ab7075648b4982a6a921301672530, (packedPaletteRows 18 0xf400f8022a045d008e441720208820c4096180904858214c052e0240d00b6202300914046940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x086376854454976578b2a7319a0348a5412899a121306213470, exclude, exclude, exclude, exclude, color 0x658b9a062541359968b825460987163b24981a0134702142350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2986047595a7365784114698075648578921aa8313202162530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x248b607135a85a3b92166925470a8b965a13496b9534921041320, (packedPaletteRows 22 0x2f40158026a0425012e600b28008a004441e1091048782244108e048f014a8093b40218114c0486013ac01d210e902)) [(0x82ba5103657057b68a4576824394b685091734686437121081320, (packedPaletteRows 17 0x5c00ad001508268055280b9104c80a6205304238124c04a98112c04a6012a80892112904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8903956746153574974634287854262615879a4021301216530, color 0x76b34806ab2738a57545460a8b45314358297b0116202154360, exclude, color 0x02743b4587586567aa698735106b48916832568142312023470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0179432a84029681ba2864684937a0947816ab6357621071320, color 0x28967ba7570728a098962440b69a38b19a86765334121041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a758937649254611ba470b3987461a5039824963912832028170, (packedPaletteRows 16 0xae005e022a8815408aa012cc01a500322059014c482e2117048480a2b10198096a80)) [(0x026a8937b34478a154181074ab93514809a8b32469127b2023870, (packedPaletteRows 15 0x56802f10135005a104cc02a500b220a9012c48262217084380a331019810ac04)), (0x02658753649b5a93a9764093847173a504987a233912162021560, (packedPaletteRows 15 0x5e102e880b22059015c501e22170c0b8245c11220849012a62033022d8088a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x986b3017a41185934763562794630648765328747021205452310, (packedPaletteRows 15 0x4e802710138028a045cc02a5017220b90154302a1083048a6205302298054a02)) [(0x1a28776339b08357b96259265a44b59a6934516b6504121041320, (packedPaletteRows 16 0xae003d402a8815402898044a022441120278903c441e210f1023842431025500ea02)), (0x17297a8539603a7853a28626594b4a697486319a6504121041320, (packedPaletteRows 15 0x3d081e81174047a012480aa2107084b8222c09220294c40b6045b009d500ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x05a4678aa287406927586236b53758608b53a65141321013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a876252a373585a99652674497a65397416a65034121041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0297b5bab24163499a63a74656309a7513a7928b8714802162340, (packedPaletteRows 15 0x2d4012810b30079403c880e404b11058810c302e1083042680a2b0095500aa02)) [(0x76983a099561624838b6574b9087543962b35874b012102425310, (packedPaletteRows 16 0x7d003e202aa00d4086a0154c02a2807120a88854412a2054c40a6024b008d5014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x8031975337bb78aab74564a9a40897652a93490212105825310, color 0x06834249872528695135694930b18716b8794ab712105754320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x438a3a7a736970816580698a0563a7785642a56212414024310, exclude, color 0x079358786472349ab164653a0918576b95a12a5214502126340, color 0x3570236698687a857894655a103497127349597014212452380, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1924783939858bab32b52657403ab5798784b1396504121041320, (packedPaletteRows 13 0x134409a043d00aa441112088842c1082028f012660453011d5014a02)) [(0x142b37b539886753629626a8407836ab5a8541b76504121041320, (packedPaletteRows 18 0x2f40158027a8025011e6017280a9013c4826220f108a8811c30020293012a6043b01255006a02)), (0x18247539398a579652b726784034b587978961356504121041320, (packedPaletteRows 16 0xaa2045080e5009202588454302a0915044a82104052e0254c08a6025300a95014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x08179248546a237654aa461865074858217469a132352061730, exclude, exclude, color 0x713a64289729b37ba56926bab8539768a391440051201516320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a7406b53471867b2563988a3427082a546b1a47692123101a530, (packedPaletteRows 8 0x3c40045002220f024980a4c04ada006c08)) [(0x07a82739645b2143962856458a7365098471b564a931201415320, (packedPaletteRows 14 0x380178407a103d009a501714028845c302e091704438125310218114c04)), (0x0869b5a853667108a5343774b252846a3b0173a84921241012650, (packedPaletteRows 12 0xbc80450822811330059404c882e2817110b8813410a9a016c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa094371549832a5753b9458a9456074827895b0112302821730, exclude, exclude, color 0xa268391974714a8b8945619a5b45b9a76372440052102725310, exclude, exclude, color 0x748a4686ab29a08560b8193630b9548a92ab856132312023410, exclude, exclude, exclude, exclude, exclude, color 0x576405734b16495864a7623b8782635991384b9021201312570, exclude, exclude, color 0x82a709bb469474672082573637b6809a64a8b56131321013420, color 0x0855a63426748a487b07436587a31064328a749112532021850, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b3808736a069b187a7b95a643745a860495a2385614252042310, (packedPaletteRows 13 0x17c00ac200d08268117404ba01248086240708438123c04a98112c02)) [(0x163808b37a78692769b29547b3095648749571385624151041320, (packedPaletteRows 20 0xac2055100a840d4086a012480822801110a8601c212a0915044a8211c092e0297012a6805302298094c02)), (0x3179428a8ab30762750b259767053a894ba456175641621014320, (packedPaletteRows 13 0x7802aa205d00a6600d220990124422a090d02486805b10258114c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3218742a6a8097ba9089ba62407a8b698394a56142631031420, color 0x956ba96728419a82b4584a2b0b1a9615348670b331205145320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13386670893ab9307947524790b658894715b56252141041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x813b08796465316934579a617340982762578694a721205458310, (packedPaletteRows 11 0x46021e5017220b90124300e1089048b6205302018086c02)) [(0x1974213850638aa865b0795b48046b537526a7b86534212042310, (packedPaletteRows 15 0xe200701135009a204d08268093402490154481e091502458093b10298114c04)), (0x241587398a7906b8610616b94903ba857786423b6534212042310, (packedPaletteRows 15 0x56102a880940459405c88164055140888844422a091504298124c05298114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x725a083489a3289345698721309a171a3978460412105457320, exclude, exclude, exclude, color 0x94372812309a6a859602718508a5473157a4356142589031420, color 0x034b11798954bab4957928b180473675928344a231205752310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x478609613581aa972758940954873652368942a131202476310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71380234439ab98762b79a2a8b68076a394b79185641621014320, (packedPaletteRows 10 0x1f011544039101c8082280111088425410a20497012)) [(0x29b549688a910837326a70a8725074536896a7985631521014320, (packedPaletteRows 16 0xbd0026400b10034409a104d0212601728039105c809222091084881541206084d012)), (0x0b2875239471748248a6a9639ab36a089b489ba75912361013820, (packedPaletteRows 7 0x6101ea00d408491024481e210f104))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x485860735b76114950b93b28365970b876895a9212341043620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0687283973a12a48392756468a99043a7a913564ba51201415320, (packedPaletteRows 9 0x98086a10448822404510878604c21260295012)) [(0x0b6238948792910397b67b45826a7583613685745641251014320, (packedPaletteRows 11 0x1d402e8817408ba011cc01a5015104a8425411260495014)), (0x30842837a757b149642956427a8906ab71a8b564b651201915320, (packedPaletteRows 10 0xf40078803c201e009a8411280691014501e0853014))] [reject 0, reject 0, reject 0, exclude, exclude, color 0xb9780139836628437b66a56457b38129b357847102502125360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0478351ba411674bba67928a557602a8b63ba8252921303563410, (packedPaletteRows 12 0xac40250812808940279403c80a6220b08418242c0926028d012)) [(0x0b43826b7a8197036a5794256a78345b0351698a5641521014320, (packedPaletteRows 12 0x8c805d100e804f28049014448222211108a88254111a0493014))] [reject 0, reject 0, reject 0, color 0x4763b56727984059582a98a609386745a954756121821013420, exclude, exclude, exclude, color 0x034793414989ba2b65a2857250a649b9a654365161723023410, color 0x02587948919350437a678a3746a578904672965112362021430, exclude, exclude, exclude, exclude, color 0x735b498a178ab98ab17456267a89408a1967469025621021350, exclude, color 0x0251397a939478b8b7ab5a87a0425338b245956412519023410, exclude, color 0x08b8515829b03a9517946594a7b8355329478ba312412024310, exclude, exclude, exclude, exclude, color 0x1b576398205366b750882a43705896a86319b56942141041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a7283b7a2103ba87948475663ba875035146875621651014320, (packedPaletteRows 9 0x114084a021c808a240511028843409260293012)) [(0x2184078b386b9765729a497567094b836a5693175631421014320, (packedPaletteRows 12 0x2c4016022b005540239404488224041140689004442e0915042)), (0xa76b23584971039b37b487a96043b578935146875621651014320, (packedPaletteRows 15 0x56802b20158808c0406012b00534208a0414c01a440512028881442020297012))] [reject 0, reject 0, reject 0, exclude, color 0x90132437b7483a4296572ba1b109373a786b450461206a17320, exclude, color 0x86b72395497159b8a0636849570648524678949101232182730, color 0x9a7a12b3860b25a85275640568a739317896a6b536121071320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74832a197a2b0365b306957b4b037568a38a45715614251041320, (packedPaletteRows 14 0x2b08178046a104d02128085300894034880a2405108a8605c21260917014)) [(0x749302197628a32583b9a57898037549a38945715614251041320, (packedPaletteRows 12 0xac0435101281011400888343022108d04868223410a20297012)), (0x73498a2a81083769529bb8245034956a8a41b6955651621014320, (packedPaletteRows 17 0xfa002c403e021f008f8023a105d020e804928069104448022091102b8245410820295012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x85279267334a7406468a0993a85a0359876a96476511821013420,
    color 0x015a227387899645893a654679a480a5753a76149a31201417320,
    color 0x025977a46438893787a950465a1385046368512a6912142025370,
    color 0x3692790258a543174a968aa5876a0893672483a90611504142350,
    color 0x248a319a4490575283806a9240536784991758647637121051320,
    color 0x026a87348a593504549a793986741756a80497256512162021430,
    color 0x71328285a97854363a94566a792498a67965a7144001201617320,
    color 0xa27450836297934a95878a465360981a5539a2870811402152340,
    color 0x091a69272857a503389a527648345a67047a83956514621041320,
    color 0x308259644a8714295687672a5907816455497386a612303153420,
    color 0x0351861aa473687963579278127093a8669832548a41205452310,
    color 0x24a5738438660754a9769086391071a5946962845411232012730,
    color 0x21a340977418531a5356a9684980236473782a940661205452310,
    color 0x81023497395381765a654781a2950843756a32740aa1206462310,
    color 0xa43909184368176573579714a0278349675a36948421205652310,
    color 0x28578062a14394a64a89916a5720394786a463577615201351420,
    color 0x60273298893a5746435a569a57280536773895140411204a18320,
    color 0x706a29879613451a5983a654683a049654263a890811202452310,
    color 0x964830a97412587664586a7140796215aa3572968112303253940,
    color 0x341908a257a619795365a2147203984a79a687544581206762310,
    color 0x1876733a990a82a3565084795039a7648496a1376522141041320,
    color 0x982667138a40948735747a5479645203a69a8524a312651021870,
    color 0x0524987a8976213aa894567a928a0596716385744031201615320,
    color 0x3079078a865239544a635654694613a786a23974a812102421350,
    color 0x278612933893865a7695a9574438075967164a986504121041320,
    color 0x543a07986237159653a568a49790648a14527a698012302124730,
    color 0x42a78339653708968207269a48059763a78345966514121041320,
    color 0x08823975a17643945765269a83a504967a913654504120171a320,
    color 0x43059884a10837679a977a425a734968038176955621621014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2096 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2096] treecertify1168_2096 (by decide +kernel)

private def treecertify1168_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x86a2714299434077693ab035a387505684747a595921161082430, (packedPaletteRows 21 0x11a008c1046040e880d4086a011480862417110386054122e0617014b8095b402d8406c08b5805a882d2416908)) [(0x6b35a14299434078793a2035a96750568474a7597521161082430, (packedPaletteRows 22 0x2f800d820ba805d10228417408ba025d0096501122018901c300e091103028093b080d8116b00b5105a482d2216908)), (0x8b7591427a434099b83a20356a395056847462597521161082430, (packedPaletteRows 18 0x2340118106c045d402e8813420ba045d012e804b28018901c3026048ec2036041a882d2406910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x728a05376954a739142150864a835476867944a021321915730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a26183997b16547b9560674587193b672828745b503124028310, (packedPaletteRows 16 0x4e004e202aa015440aa102d022a8095402898034808e108702496101302295002a20)) [(0xa7389465b82047634179128627935624859984275601531012430, (packedPaletteRows 15 0x57002b4015880ac1056042b010f404b94044882e1817084b6105b02255016a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x8659139a496418172380674a27693a982874554703124026310, color 0x84931937a467586785106842565296372684575103124029310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b527495a43368b1386a783b63a56a08471978ba8921209162530, (packedPaletteRows 18 0x380158804a805d022e8089300a940148086240911048812c2116088b02498092b08298088a80)) [(0x056483baa4bb469637291708937258710a98a7467912236081530, (packedPaletteRows 13 0x158805a802d101684134085a0124880a20950c0b8245c11060256a80))] [color 0x623a05b8a739a478957464651b0736a89716ab0512102421350, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x274373569a85185b6068456a95a03627a26758a413124027310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x217936973480486a5842b1792354865a793835465601521013420, (packedPaletteRows 18 0xb1015820aa1034c0265015220990134481a2101044a8185c0522024ec20a6045b012d5016a20)) [(0xa3286163289057667a4248b59a4507438969458a7493121051320, (packedPaletteRows 17 0x15a00ac405e022b0087420ba0404502e2103102b8242c09160296c2026045b012d500ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x013653a77a74098a94597a8596968a102794a56421832012430, color 0x6a87b2432660432570687b545036a78917ab8b4315521081320, exclude, color 0x8b317293a40486945a3a7291b50a5719795ab56451838012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x074a545387b1b099272978b3895389a1750619855612342023140, (packedPaletteRows 13 0x15a00bc043d021a8051280a910348092210d1028860340491810aa80)) [(0x4377594619a01a8268b38a68935a08539768a3795612542023140, (packedPaletteRows 17 0x9880bc0826022b008542099800ca0022817110184234120a0617014b8093b022d8092a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x41a833599868457252076654a99681a5a7168560123a2023140, exclude, exclude, exclude, exclude, color 0x41395482968267a57703638a75763a856725a56021841013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x284b403695312766b807ba79518386a7054a74585613152024310, (packedPaletteRows 10 0xb0215402994054809221130c09842340c0e0488c08)) [(0x3566970bb94ab4714524677b9a2402159688a5390a21303123570, (packedPaletteRows 16 0x5e002d101e8111402998034a01a4053120888154302e1095044181814049da00cc08)), (0xa978032768946b2145561779568240917683b684b021303143250, (packedPaletteRows 11 0x57002b20158805c0856022b00934409a104d0092090ac08))] [color 0x298674a349089ab1310574862b708596a538956351241012340, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x87a5408937457814657a7892209146586342909321203153470, exclude, color 0xa6b305976a85b370785852ab52a3b0862786498113127026310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a7352b80476671a410a9a976543609857b35965641521013420, (packedPaletteRows 15 0x16080b0113440ba011cc01a440f20238881c422a091701286804308218114c04)) [(0x0b7925a83836a135b4487a5463b76809423a479b69211510b7250, (packedPaletteRows 14 0x2f80018102a805d0126441520228a00c480a20510c07842441229a00ec08)), (0x4a27803b204761594269a7b7895937548a03b5485681521013420, (packedPaletteRows 16 0xae005e022a8803420aa0455008e405112068884c212e0913044181834050e0244c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a2b38238047645192190b973a5709548a367a985641521013420, (packedPaletteRows 15 0x5700230411808aa203500ae500d20238813c2126090f024780a3404898116c04)) [(0x085ba46479b78183a94702792813295a078278b95613154024310, (packedPaletteRows 14 0x2aa00d280b9101480aa2815110a8841c412a204d0c03842240495840ac08)), (0x872a362380476451b21908679b5903548abba5965641521013420, (packedPaletteRows 13 0x11c008c043d081e808f402a9401c440e210710298424c11260484c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x041aa5297958638390787596287640959867265143613032410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2698457b09a348379790145b30a695b8ab52665131242012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b268798344659a5964290197138126078728a65641535012430, (packedPaletteRows 11 0x5e802b0407420b9805ca02a440f2026884540c2a048f012)) [(0x0a4328ba9723864b598489061263a65801b7569a5641359012430, (packedPaletteRows 13 0x178202a80550806810f402b91024808a220510428814c301a108f012)), (0x0382487ab36ab579567b29016723912a087794685641535012430, (packedPaletteRows 11 0x5e202a880742089404c88122809120b8423412260485012))] [reject 0, reject 0, reject 0, reject 0, color 0x4695823a37454858b290674b9752053814765ab713216016320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0567158aa487b0683a5b2837368b6725a409624a4921141072580, (packedPaletteRows 12 0xac405e0116880b40269104c80862413102b8421c122e0293012)) [(0x07b8156a9475b76a354b47316438630542a2458b3921821028570, (packedPaletteRows 8 0xbd0056080302035007a104ca0261813084)), (0x05a795363454782b319a180284a269ba0757ab296921631015730, (packedPaletteRows 10 0x2b40178204a205d0816805314098843c40920897030))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a5765474ab70843b81879ba6537b4a038ba519221131035620, exclude, exclude, exclude, exclude, exclude, color 0x058643454a361374987059a56538a02428653a9721121028670, exclude, color 0x0a89584392b90484153172a6a526b8902a9b856431531012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b79145897a0a984272068582a78690b4a7a8b356b12313023410, (packedPaletteRows 10 0x170117500ba205d0212440f20218842c120a0295012)) [(0x92350b98824a8731626047487a9b463a05874b595631521014320, (packedPaletteRows 14 0x2740138809c0255100a8117404390134442e109704418185c092e028d012)), (0xa9341905b5a56844972068635a908439ab78ab457b12312823410, (packedPaletteRows 8 0xac08360226804720218845c30020885030))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xa289072367568995607a8b85377589b0264656b132131051230, color 0xa8359542477b894971068b37258954b79483557021321013420, exclude, exclude, color 0xa54640b69ab794521569ba36039a51473497870125302123460, color 0x08a75639343a38258b4b458916b0547a47ba329712212015780, exclude, exclude, color 0xa031458b7b984a72068379a5b580a49764b3596512312723410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b64a3157247637892890a42ab87895304b95a845613251041320, (packedPaletteRows 11 0x5d100e840f404ba0134c01a440d202a8a0544126204f014)) [(0x0743362756408841721986928b5a8674b50ba8455651321013420, (packedPaletteRows 15 0x56011e880f4087a015c808e2107104388134302a108d048a82254092a0297012)), (0x547816243057689643b097a78543670a8546ab489b23121081320, (packedPaletteRows 14 0x17400b8805c0856020e808f28079015c442a2103102a8245c0c2e028d012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    shareMany (0xa1029753646b54763958b40137426289576564a79b01231712530, (packedPaletteRows 10 0x2b8011a008c40560823021180889401480a22417110)) [(0xa103b5729258547b9678960172836376958895a76801321a13520, (packedPaletteRows 13 0x9c004d0026201304098104c042508128109402494024880e4057120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0xa72683014157654874a6469198a0358972a9a3785421301923760,
    color 0x0329845a2a48906741631978a3695786a9064a825621531012430,
    color 0x61aa3840997754256a5731389740532867a785629021401213640,
    color 0x705a838794363413a6428957517a94690571a4562012202165430,
    color 0x034a2876975890a451931a57738a59587a06a7485621231012430,
    color 0x9288a30576953784793aa58245601a93487371496012102421350,
    color 0x482987537a504862971405a31251530478a364985661926013420,
    color 0x041567839a7a9464292807896a773a6405937a956512312023410,
    color 0x732981a3a4556258498a5756724609837a416a494903121071320,
    color 0x7830397846a0a57951761408a8629520a98475466a21231912530,
    color 0x018a24969588607925a78162735735a4980349755641321013420,
    color 0x0892347977406983a66a21a3185152a9840268595641536012430,
    color 0x9a2536273048674182180a6a39530854796897a35641521013420,
    color 0x6a380975754483914678921a835a650461798645a721302125430,
    color 0x84a2308497649a8753960a2163275952047275985611538012430,
    color 0x97a4236575204764819a1206a856024985a856975631831012430,
    color 0x80436582347974676a5639a967572905384238970a11201512860,
    color 0x077923468a496a812514a79258756807a39463786531251014320,
    color 0x0719254a77489841a9280663875a5648071924a75631532012430,
    color 0x8441305a965674a1a23707645961839406879685a823127025310,
    color 0x7624a7185a90356638a9480592890467a23357468512215034710,
    color 0x156a2479893380aa267381972a54395678a735695601421014320,
    color 0x74a5301847608a92942958836759856a4706a3975612312023410,
    color 0x65a72039887195341a08673498a7615a089986454912232076130,
    color 0x37745aa9304869518410676327548a057638653a5621821013420,
    color 0x132049876756a92a58a931657a20865394739a755641281013420,
    color 0x937025658a9641284a098527a353854a0968769a5641321013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2114 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2114] treecertify1168_2114 (by decide +kernel)

private def treecertify1168_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x01b7a3a4b39295a6548b8209a839b9281ab48b6a5614636021430, (packedPaletteRows 13 0xfa001a043cc01e500f22079011c480a090504256103b0225500aa20)) [(0x3128a034a5128a96859b7092b9a569b68a1496585614632021430, (packedPaletteRows 19 0x1e200f040f8103c040d0212805130008a03c4402209704828213c0c1e028f01276103b0215500ea20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x35268ba764a74587b35750a2943b982446a8b94110325021630, color 0x34885024a76927165b98392a6b697b8aab93456110523034120, exclude, color 0x765ba079b6ab543675453814a70367944986780121202132650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x385a90b847b7a399a2752b7859b139ab4b2714896410152021350, (packedPaletteRows 18 0x238007a003c401e080f00514088a0254c0125015202088824301e090cc20660132a019440ca02)) [(0x3257a083ab98b47124879856b7949b837576b9346410125025310, (packedPaletteRows 17 0x7c003c404e040a81054042a010c880222150c048424412220853030660132a0294414a02)), (0x78a1505443734b592763269b5b6b3a647ab2367464101a2021350, (packedPaletteRows 18 0x2380138208a8045102284114088a024500a6440320208885c21260494c20960142a0154410a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x697a4385b5685ba28ab4465a6740268751238a677b03121021340, (packedPaletteRows 16 0x9e000e00a6a0134409a104d0226809340239801c48062057084882422a0254412a02)) [(0x84a64127918083632659b725764a35b48731b8545607521041320, (packedPaletteRows 16 0x9c40460823011328039103480aa20930c098425c0c2a0495014a6104b02258046a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x45378698652973a72630854637894591b3587b9120142041360, exclude, color 0x8a67183375945439a469257a0768252a46957b5103124027310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a9b368b948b0a47a72b5a827528a7b063425785614313023410, (packedPaletteRows 12 0x7c080d02266013220690144301a084502468095300955016a02)) [(0x2396b0a4a311459475758bba1768264a09457ba35617623023410, (packedPaletteRows 18 0xb01058023a805d022280952806910348082281310288425c1222049301286044300a15010a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x31467b54819587728806529846756ba56231756012343023140, color 0x7923407ba8a86484906538ab4389b763754181b210121637420, color 0x42a794a97b138a3748ba28696b74a28352b4a56010163032410, exclude, exclude, exclude, exclude, exclude, color 0x0748503346289769189659348576458a57a34a6121202514790, exclude, exclude, color 0x5a6b369a6378454048543b5a8579631238ab7b8210121023640, color 0x283904a6a187427907aa76957a396583946a256114362023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x243b1958a5369348176a0674942685a473838b157870121025360, (packedPaletteRows 10 0x2b10058206a202500aa5017220088834302d8416c08)) [(0x15a6783a8b5b41332719076494b5aa204b8284754935127028310, (packedPaletteRows 14 0x302038085a104d021a500d220b8a054212609170423812540519840cc08)), (0x1433856b5896897b9713067472b14954b2829ab5a470126025310, (packedPaletteRows 14 0x2f040540289801ca0222401110888444409a180d042b8184c05298404c08))] [exclude, exclude, color 0x7ab37438829b9582b025a18ba6251a3b638a956410149021340, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x294b57a43783b539a280795782498672a532856110145021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a7860528669754753a0291a573147659b2a859110342812630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x264730845b31954a31067581a9b45a9b89ab5684b983126026310, (packedPaletteRows 13 0x5c005c4016020b004f28079011c40aa0609024080a4c0491810ec02)) [(0x12a4587b948739ab610765a59466435283286a148930121024370, (packedPaletteRows 15 0x2d402e840540859804ca016280111058813c301a108f048b8185c09158116c02)), (0x1a84895b638346a9b40675b56a7273ba872351845470121021360, (packedPaletteRows 15 0x57002f01134202a025500925011120088844422e091303028124b40218104c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x279604948556879a30675b4861592837285948b113127024360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35728ab47a7b9630148ab7526b081584316575612a264014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50b9613a4897539258b7047845625467812849b5a430121721930, (packedPaletteRows 13 0xd9006a8034c01a240d110688124300e0617014b680330829810cc02)) [(0x6a99810b4b59638256053452ba42645781b465897430121821630, (packedPaletteRows 12 0xae0055100e8415404aa014c882221170c076804b081d810ec02)), (0x579a91604b2752839404b583b243456781b548976720131831920, (packedPaletteRows 13 0xb8087a0454c02a441520298825c3022090503066805308298114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x58ba12797985b9a533702942b345764157a286a230141041530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79ab95a4265371b80422831530758914b987aa5021134834720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82b3064379356695247598b748218b532a2953b65610146021340, (packedPaletteRows 14 0x131011802aa01548082221510298604c122a084f030780a3c04a98408c08)) [(0x8b4a0839b163a7398640759ba582398b66a534985615124024310, (packedPaletteRows 15 0x3e082ea0174407a1015012e804f2206901045002208304828121308098104c02)), (0x9684833ab1a952b5310674519abb209a872ba685a453126026310, (packedPaletteRows 13 0x138200c083e009e80492804901444822211710478215c051d840ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x63975146087585729a7439a5640a46486923521102213436870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9734079843664275237ab85686a3916459a256a4a510212018730, (packedPaletteRows 11 0x4e802710138105a1045021e8081110b8180c092e0297012)) [(0x28b4076943793865876475a316b5764351838256a910212012470, (packedPaletteRows 12 0xbd004d10168411408b9805ca016440720208882430260913042)), (0x2534056a4357b96a87649735b69751487966924a8910212012450, (packedPaletteRows 9 0x15820bc0455080e440720208885c421e0843024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7565086a633725943218ab72b45a83a5a8463421102170786b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa378204667905b41984384974599b7850b2958765613212012340, (packedPaletteRows 12 0xad0056402b1015820ac0856008e805720268603421060497012)) [(0x4b398237a7b79a318729054626598b6a7634a5b95610214014320, (packedPaletteRows 14 0x1310174206a0144c00e440d20288a00444222111102984214121a0843024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x16a9a43387298574369806a45a8627957816256023141021340, exclude, exclude, color 0x067934b4b6296a87237aba7b82576092b487656114813023410, exclude, exclude, exclude, color 0x079a2b75b596583166a5998a160478269b37187313202a12350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa568026994a38b7b5a794313485875b9a263b7954b10212032610, (packedPaletteRows 11 0x3e042b01158026940348802220310888423c0c220491014)) [(0x2574367043694b585a0794a5b4769573a18692a5b910212a12640, (packedPaletteRows 14 0x2b010750039803c881e404714088901c440e210710298604c1222060d024)), (0x75980263467374984aa9b713476685a93243a9b6ba10212012570, (packedPaletteRows 8 0x5a202d00a224011103860242122060d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x59867544351a86a2304a63869237597289653692102710145a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x952803476329a4362076514a965918a1597846a483217017320, color 0x43b0859624a749b6216a8978863a4993486175a210321013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13b7a8659091778a1940752985a850a2b927a3585643124024310, (packedPaletteRows 13 0x17a001c041d080a811730069405c882e4055110686034211e0489012)) [(0x0728976b3b32aa54938906426573589ba138ba945614251041320, (packedPaletteRows 14 0x2b04174407a103d011e804d28029105c5026210d0c068425c12220603012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2a47379b8b94b35a801a9389b7985a47579ab56140351021430, color 0x68487346a7457953105942796867281a2589791530121026340, exclude, exclude, color 0x29716a934278658073938796835476536489265140152023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2843a1935786a04a194660756580649285729a644593127027310,
    color 0x39671025645a74658a9147866a8954a39293a7158510232032160,
    color 0x307429158466a1985785026a4287a65395837416a620131934720,
    color 0x2413737a591769aa624508679a5838a47914895a6510326021430,
    color 0x1638704549a5a972573106749258125987a94635a834126026310,
    color 0x2578a387346a3959865409575a77469a86193a824610142021350,
    color 0x149a72385a67a93982364a2657436a74583741696500121041320,
    color 0x0375a349418280a9a47682a81799257808297a536514513023410,
    color 0x169a8045734764789606858527925983792371845a34121021360,
    color 0x276440a5537a89635467678189135056489a92459811232012a30,
    color 0x047a289379595085a686793465758a64062391a5a311242042170,
    color 0x3867025449a86687a141a55a197a9753829386577510232032610,
    color 0x0596484378a0537695786a2a49693a680a1783956512145021340,
    color 0xa64329053467965875145839953a80487a62874a6011202712430,
    color 0x098a164947657a323a577208a4689596a91873656538141021340,
    color 0x96710283534479687495a84146839a8672a587166510252012340,
    color 0xa9532807346834578a659346a39056794728156a9011202412730,
    color 0x38950274798362a37647a164a85849356a1635785610521014320,
    color 0x14869143779566a2570549926812865375873a46a730124028310,
    color 0x586506783944327246a987a39215879451647365a310213015420,
    color 0x64a3081795823575784279a65468934a532769484a10212069310,
    color 0x4385082a927397a271635aa95467a64896a739185610621014320,
    color 0x75842a1036a6948463078593a65a6947342895365910212372410,
    color 0x588402196a6452635747a97a48237648563975819510231031620,
    color 0x58a7497a36934327150684946a12365a789247a54510128028310,
    color 0x6509a5437384692736a4752a4877235a987391a65610126021340,
    color 0x6305489a71736793a24891a467589635a3719a865620521014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2116 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2116] treecertify1168_2116 (by decide +kernel)

private def treecertify1168_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x05478a289451746369476b158659065832936b87b713202132940, (packedPaletteRows 19 0x2f000320155005a0154c01e5007220a8a054482a2215108a8825440a60883042a6105300a94414a02)) [(0x63a59270486149b739b645b1b5a0658479478163a012203135620, (packedPaletteRows 16 0x3a205d020a600b28079102c808a24130128680430829804eb00b5104280a12410910))] [color 0x04596b7587728b348b917066a456307829865a81233410612b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7592643084419837215a6ba6065847a4b59636a312203175420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5978a023366347478a5b281876b83723a17b406141502412350, exclude, color 0x468320599657387260a8574a3840a668371a4a5112215074320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x046287948476a8b5326bb72a9b315803476a3b74391213a061820, (packedPaletteRows 13 0x18107a80250812810528059102c481e210d04258185c05158090a20)) [(0x09678ba2349830723ba8a79457415478960684b34912163061820, (packedPaletteRows 17 0x158102a102d0226805730079103c80ae220b108b882140c2a0295012b6102b012d5014a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0b5385a24a438723847a70696b67405b647a379812151061820, color 0x07558b24478a83a25279b4b71630857a39a75a9912139031820, exclude, exclude, exclude, exclude, color 0x748915735a3982a56068426950246a37a74856a134128027310, exclude, exclude, exclude, exclude, exclude, color 0x0837932a4886592379415066586a50837953859412241061720, exclude, exclude, color 0x048a482a54977839a17026573975804a9a74356213951031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86349153a453869529680674ba49b34a82148a757a05121021360, (packedPaletteRows 14 0x23100d4082a0154a02e21150c038212c09260284c2036013aa01d4412a02)) [(0x128543b69a86a95497a80675b65a9742872591848507121021360, (packedPaletteRows 15 0x1d4012840540839803c808e2807120388134302a0286c2036011aa00d4406a02)), (0x1788345b57a6439a2b760684ba729483739241759a05121021360, (packedPaletteRows 15 0x35100e804b28089104480aa240910868602c212a0615024861043008d5008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x473288b127ba48895475aab239a712572a16b06901405152340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa49835189676854387a05621a4a397613279856202145021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x182967a83975736483a2b726b03968ab5a7b31866504121041320, (packedPaletteRows 19 0x56009688094208a044cc012441320258a03c421e208b0c008222c10920609024a8095b00ad500ca20)) [(0x59aa982123b063714b57b64563674a8957246b596b01142052310, (packedPaletteRows 21 0xf8028a804d10268107404898054881e405112088844440820887024b80a3c04a1840ec0486011aa0214410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa276940ab434b9918b37ab9505674854679a105126302172430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x98365195a236284377145607643895327589664101942025310, exclude, color 0x46782a6b52097867295985b8817965ab35467a9102414014620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9257b43a648078a894309a165a840597b5389742b712153023410, (packedPaletteRows 11 0x36202b00854202a0234a01a180d08488185300ad500ca02)) [(0xb257693b34904a8894a0871654870b9a253824796912153023410, (packedPaletteRows 14 0x2f800fa00ac085e008a840f300794044882621150125602530099500ca02)), (0x375280b417989549476095a17b46a5027492537b5612313023410, (packedPaletteRows 15 0x5e0122881540888a03444221817084882244109a061302468095300a15010a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x01427a8b549508729a968689879a60839674256412313023410, exclude, exclude, exclude, color 0xb259637a4604a979b37061655074b6293897296412153023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0739374b458820bb2a3829a468118593a70a953b5614152021340, (packedPaletteRows 13 0x178207a205d081a810f40249404c881a2111042b8121404a98416c04)) [(0x493a71b68a7ba03395242057649072395a616a985652141021340, (packedPaletteRows 15 0x26201ea01128039103c501e210f102886044212e08970422809434021840ec04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x742a8abb54093a83b7490522879382a7379ba56114185021340, exclude, color 0x263a54987337a61a5788698740a358277965a56041126024310, color 0x78330a74ba548782b0a65963267430abab56365141125023410, exclude, exclude, exclude, color 0x732869530a582398a80946711980635aa539256414162021340, exclude, color 0x4932387a79750698654056184aa958376753856121246012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327a18697ab9875b9a04568a442509b8769b43a85651126024310, (packedPaletteRows 15 0x1f000f10018103c0215080a81094042a010cc01e500312048423410ae060ec02)) [(0x468910b7794879ba230756b942a385074324b6585651126024310, (packedPaletteRows 11 0x1e009a881542019801c808624110c03821540c2da006c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29160847b879a47691a05818a34a69057793a2565653212032410, (packedPaletteRows 14 0x2b0213408491044302e10910448821540c0e0487014b6805b08298096c02)) [(0x1807a83543976695245463ba926705489976a1820a32101421830, (packedPaletteRows 15 0x2e042e810540469104c80aa2815120a8885c422a208b012b6802b082d8096c02)), (0x50891a2643756a6389837475b2098547a69a7485b721103432910, (packedPaletteRows 12 0x5c1005401a8043300a9100c480e0845014680933082d8096c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0b587849a95448a32290562a3146ab984698356123165031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xab829373071659b4803985704853abb394a8757114252042a10, color 0xab3104a68ab3579067246598365ba4529436a75291152024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x032714a48b809659b849728ab98b57a302754a385631152024310, (packedPaletteRows 13 0x158806a1054a01a440312098825c300a084d030681224052d808ec02)) [(0xb29913758067a378696082a4548a06359825a6945641152024310, (packedPaletteRows 15 0x5f002f1007820bc085e012f004544079401c88062415108484244109d8414c04)), (0x025a144979a053271b78a56988437ab90b7895345631125024310, (packedPaletteRows 13 0x178022a0415010a8049280a9105480a6280d10888424411220497012))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0627357974aa58b9384218ab4ab56908473b84398912201316520, (packedPaletteRows 10 0x1aa009408b9011c421e180b084a822541086060b024)) [(0x0549ba6795b185474328870a6432374a05635274ab12231016590, (packedPaletteRows 11 0x46042ea017140b8905c442e2117104b8814c30220291012)), (0x95a70a647b318392439740ba645b37940563627985122510163a0, (packedPaletteRows 6 0x2e809528029105c110a0489012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0586a6471749436953791a478590367b9b83479212201318520, exclude, exclude, color 0xa9b3654b4657189370894642856024a745b96211233210a6530, color 0x1a709426897523b8a8a51b687ba348604361756352265014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6979043a836258a3ab515897465b713961b8369aa501402126340, (packedPaletteRows 11 0x3e800a881340879403c80ae2091084b8221410960283012)) [(0x2868a0694a53a46931780675b951370a851732847957212012360, (packedPaletteRows 14 0x1310074408a0454c012500d220a88854422a20470c048422c10a60613024)), (0x2a63806b39893a648b730675b851970a851792847457212012360, (packedPaletteRows 10 0x268809420aa04550092440b20248901c21160843024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x391407b47335a85710b56268746038854639756621125024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x46281b983876157395a64895702569976b34206231104542310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x963740a9b4154162478569a780693278a13562877a12305253140, (packedPaletteRows 11 0x4e202302138026a0405012e500911048845c302e1085030)) [(0x09a58403437187662958ab365273654a97956231b612201415780, (packedPaletteRows 11 0x56800300934409a043d00a26015280a901444822210d030)), (0x759520644381879b2a0b856433875b0948437951a912231016720, (packedPaletteRows 6 0x1f100b408b9105c48121807024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83652774351989a783ab46465034896271784632b902501214350, (packedPaletteRows 11 0x36802302038029a1034a026441511078604c0c2a0283012)) [(0x7385a618452379b7386942465034769182489167b601502124350, (packedPaletteRows 12 0x7d001600a68407402a9805450262415110a88454412a204d030)), (0x78a961b460b9a12734208946536409785952b7365b31142026310, (packedPaletteRows 10 0x1f400f8807c084510228111402a98054882a4047084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a42869b83b545736b2919647536a8582139a06101402512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0423a89058679342384a941656463789aa5796286711502125340,
    color 0x721530876979a16a85a2948514063a8979a342766534812042310,
    color 0x0328a493a8776049684a596327841a76820746a86513129021430,
    color 0x2103983a6a779648356956714655738a994a1258a701202812360,
    color 0x964260897184769839a23a56505a7614858374a9a712203135420,
    color 0x28514a93a375a797935471465301684a9967a8346801262012350,
    color 0x7395808a439869a2a706759532a758093a4236586511126023410,
    color 0x2741983696583a35714a785693094752687245696501128024310,
    color 0x75243045267698593862897147a0816475aa6934a511323014620,
    color 0x81392a4794a0563693708a46535706a19a2839756751242012340,
    color 0x09a8260337395a917885a65641475a83932847a14761202512360,
    color 0x4a9a06735875612587089694a5628a03427864356531127024310,
    color 0x29639035347a5764561856a38a408765491782947a11202412930,
    color 0x3765103a9a82487a8275769456447639842836918901502126350,
    color 0x4651a04979637182a8478361565082497973826a0812503235410,
    color 0x7620638534650a758208464a98140597aa9547639a12213713520,
    color 0x25688730a696353871149a465304a19679a732487901252142350,
    color 0x255436a689243873a918a24653a98561769831a57001402125340,
    color 0x56672034945879a43126085938a7541608a98743a912219085720,
    color 0x47a813a93a4638584916067558450643879235a49521127027310,
    color 0x253468398a7497596715a8564178093457315289a901462012360,
    color 0x09762a3837a451862985475a79480165a6819573a012203463120,
    color 0x35a820a5309756472387197499684735043198655912241068320,
    color 0x847a31653359812687a7659a82874a63043265785601125024310,
    color 0x34198a9a38706a351640726250863527a75a64385621154024310,
    color 0x2903a4357a17667932916a178803549177a619345642256014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2120 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2120] treecertify1168_2120 (by decide +kernel)

private def treecertify1168_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x38415239560a6874b97596a2a8b62ba056875a946012134241530, (packedPaletteRows 14 0xf04138103c04051022840f402b8825c1126028f01246204b081d810ea20)) [(0x706b42b915493a63b9a6835195a4b65018ba26595012403132640, (packedPaletteRows 15 0x3f001f400f8407c103e041f0105300b9405c808a220510888094310218108a20)), (0x70b384271aba168a43b82651638945a07688723a9012401632740, (packedPaletteRows 14 0x1f040b40449805c502a24170c0b8242c112e084b02456202b08158108a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7043854b74a9766b99b24a9362370586269ba60512101231540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb3a542098b154796891543ab7b8058647a9724389012103832510, (packedPaletteRows 17 0x178406c105e008aa0074205940348816404d120288854109a0614c40a61033009d440ca02)) [(0x395b85a2a6764081789680926b20685472a7439b4912313073a10, (packedPaletteRows 19 0x5e800684134089a021500966015280b9102c4816220b102a8603c12220248c4056102b009d4408a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x170376546634a5b5a4228b3ab75b76593812a86042101231540, exclude, exclude, color 0x49a8730ab907158a73062b2a058647537298a78212153453910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4789562b48071586720939b405864763274987a312153032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x619573014ab25788a236279368a075648758ba41a041302421530, (packedPaletteRows 19 0x36802f08118206c015d1006810b28059101c502621170c098245c110a0252c4096105b02218056a02)) [(0x49a36524a98940b6538129b8193057648128b6a47b31612082530, (packedPaletteRows 16 0x4c045d0226809340259801ca0162817108588104051d880ec2076043b0095440ea02)), (0x2786b4019889253563a91234976056748ba15849a031602421530, (packedPaletteRows 16 0x7e002e080b004f4207a014ca01a405710288245c10ae0250c20860453009d440aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5869a2054667345ab7b968342a90ab8577b5891a1012101432560, (packedPaletteRows 14 0x2380078088a8045021e804530099404c880a220510268241b10198106a02)) [(0x09715a524668345587239ab4a8180674536287a47912103432610, (packedPaletteRows 15 0x5e021a88134209a044d01268055300b88454412e0911014b6203b0219804aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x78a2440659379683b8ab82a40798b163b72a9a0112403132740, exclude, exclude, exclude, exclude, color 0x56aa38445b469278076185237358a934b86a526012126035410, color 0x89056784617345367a3b5748290ba6496a987ba212103432610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81935704964752758661b9a48960658475647128b032301281530, (packedPaletteRows 14 0x2b011540899401c880a240f108486054120a0614c20b6044b00a94414a02)) [(0x795a81864554684297035a69723b348673164a782602121031450, (packedPaletteRows 17 0xfa009a804d10268093402a9401c80ae208b048b8225c0902028ac2056045b00ad4416a02)), (0x5631b829453b6a784576a991a780917b32973648b8021260315a0, (packedPaletteRows 14 0x1780158205c013508226015220190144410e090101436101b02114416a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x90774864bb46263a535976b175590746a693ba0121203531420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7865a904462346535a72ba54147b9051768637829012103231640, (packedPaletteRows 17 0x11c007c084540228411408a98054502a2115104a88114120e0617014b8094b402d8816c20)) [(0x35969807a87a249476ab261915468075628b83158021303123740, (packedPaletteRows 16 0x4c102d10168417402998034a012441310898824c409e180f04248185c04a98808c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x78569489a4237638a72362a619176058a958756014153031420, color 0x0258ab54b37409387682a9168b7a48b0a376b56142713032410, exclude, exclude, exclude, exclude, exclude, color 0x088650aa5b63484357b37122468a75865792879112403231540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b7a3512788649159b480a6487b16a08b93248a62912373063170, (packedPaletteRows 12 0xbe002d082e80552809901244412060b024480a4c0495a014c08)) [(0x53717a0546b462529496ba8159a081763ab476326932104231750, (packedPaletteRows 15 0x2e042301174403a04550086404f12088845c30220917044980a4c0481a016c02)), (0x6349a20746137455a68a97258190986357962583b08120a132640, (packedPaletteRows 11 0x3e00968407408494054502a2043042b6803b10118116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x025b702855613b3a998a5a4658498663b98a279112303862150, exclude, exclude, exclude, exclude, exclude, exclude, color 0x65829467a0653718346a9683937480241758910051212432560, exclude, color 0x5783069749641828408266497280544352a79a9112353053160, exclude, exclude, exclude, color 0x0876b5a85296b7827a46452a9074ab4391578a9121303643120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x195b524668045a9b8674858b793367940268917b0702121431650, (packedPaletteRows 14 0x2b04154203a025ca02a441512058843c0c0e0487014a6201b08158106c02)) [(0x53416b4607a8578549294ba3824871930ba975289b02135231740, (packedPaletteRows 17 0xb8106a8005100e804320268a034481a220d10868823440ae08450306620330819810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a35249690498b782b537165968730782654965114732032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa8524b67538a46b830167456657018326b91589103242712340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7525092746307b51368586a9b8a64a48670643a29412313012750, (packedPaletteRows 4 0xbc042d02060491012)) [(0xa98430724629b85674b90b42562b4156087b95687512313013940, (packedPaletteRows 13 0x11a003c8056102b0415810ac043508268091280388114109a0603024)), (0xa858304a46672b52ba75049675b2a156087b27859612313013840, (packedPaletteRows 14 0xf20158108a8035101e8109280b9011c4092180d0486821140c060497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x26374384618a955b74a8a69958b49615a923470013202512380, color 0x0245896a79273b76b346751465340a5989b6459131802128370, color 0x52789034b368478359276a46890765489672560112301451230, exclude, color 0x352676445a8614275782aa578294a5608a34969012313013470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7054935a688096a25491168aa2b4805673826b49b912323743510, (packedPaletteRows 10 0x1f200f8407c103e0096500b20298844c41220909014)) [(0x0783381715ab84697a466a0bb532ba087456ab785624321021430, (packedPaletteRows 11 0x4e0826840940289404c880e24150c0a8244c0c0a048d014)), (0x0184a7614638509934a579b6b87294a7065a79415621825021430, (packedPaletteRows 11 0x56400e881122089011c502a221510838601c121a0845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0847652699270b3a46858972767648904b856ab131235031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x395684610a45875415a76a5660a724246738179021323123850, exclude, color 0x38710546508b69a48b375b698775202b6194856421326021430, exclude, exclude, color 0x0948bba27509427858976768384690a56794156131235031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67253057468a24558609ba1782bb6a078a3b48729812313013650, (packedPaletteRows 8 0x6c203600aa8045220a9014430160617024)) [(0x30855470466b92574990a2a64b715608727b9386b912313213540, (packedPaletteRows 12 0x8d0056021a8815408898044a01e440b120588124302a0913014)), (0x6257ba544630495983057674826190748a9726b48b12313012950, (packedPaletteRows 12 0x3c205d402a805730059105480ae2417110b8845c410e0855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3620785468258b25a69a57b690a76816b83977b012313a13250, exclude, exclude, exclude, exclude, exclude, color 0x85b15a7a8b649546339257a58361789281ba460013604342150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92b837098a48b7a13b14296b7a306574851824a7a052301412530, (packedPaletteRows 9 0x79006c044e008a810f22059013442121809048)) [(0x82a6b709784319a136142839687075846518246760523014a2530, (packedPaletteRows 18 0x2f2007808ba804d080a811730079402c80ae281712018885c422e209710248602412260613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26a759835036538b1b064487a5930768b328a86141212042350, color 0x354708346895a578297b128943a7941947528ba012301214530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x964336b97a8048b9a12046a8193075648164879a5421312082730, (packedPaletteRows 8 0x7c204e041a8117280389054421e1805012)) [(0x79a534478b4055a8b2106768b970756482468795b912321081430, (packedPaletteRows 11 0x36021684134042a011cc02a501520238a01c480e2103012)), (0x1464a37b3b20986592506393ab5085647286a149b592181081230, (packedPaletteRows 10 0xe880940869401480aa2815120a88854410e180b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a82a7b48709b3245297a978b23b8a70537b856141535031420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5b29669a135b4634827792182a7956369ba4507103104542310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x36041085755a224189961aa786979a6545a463788912303243510,
    color 0x83a2906a470492872465937a5719aa74690654386511253031420,
    color 0x250345684678a95839a7a716967a1435819852636a01202132570,
    color 0x23796058a57986358943457146580947663472180a11202142350,
    color 0x9103a876576352aa725326749180657482581a478641302491530,
    color 0x0925687a2941a07354879a3a169735690a9874526514632032410,
    color 0x984a627445a56671383054789a453679823681971501212032640,
    color 0x290a4329a78516937851547a786a3650748675a20911302482130,
    color 0x23a801855773694453a627659a1407a65972a4588019102462310,
    color 0x8537209109436427a51a76962a8768a30a4196756531824041320,
    color 0x2865794663045581369a8739718735940a4582731001212432560,
    color 0x854703616a207439238aa47676458389a40a32685911292081370,
    color 0x37462493957530a68591a0835a16956471267a498901212a72430,
    color 0x352a08144694a257298610757a8a89036893156a5661235031420,
    color 0x58810a59957936a374341667a212084574296758a016203432510,
    color 0xa875396148287873621045635a457064824197569601232451730,
    color 0x498521a69870413678604a7649a08564727a46185a31232072130,
    share 0x364b679aa6b023725b380347795b4570648472a69412151051230 (packedPaletteRows 0 0x0),
    color 0x09475369752431895812a67348a670548385647280121032a6510,
    color 0x1874954a286732a3a9271882a69450867a9718435601653031420,
    color 0x0628602946351a97a49736a457689573a53a78247912801318260,
    color 0x04a5871479928685731a92298a556074841786a59032301251730,
    color 0x967445a620a19613924507587a6056748172a9468932131075230,
    color 0x5a14854627405a69728965657a9937a40316498a7802131231450,
    color 0x892534a313a87689573691976a458064742571987401202162530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2180 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2180] treecertify1168_2180 (by decide +kernel)

private def treecertify1168_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x69b240574674813a5250688a296a83450693685ab712131039420, (packedPaletteRows 14 0x27800b8107a204502268055104a8423c121e088f042b6105b02218088a20)) [(0xa592402546174b3a788ba2963b8308756497b8956812131035420, (packedPaletteRows 14 0x178015a00ac04560116811722008a0044426211702478094b0819810ea20)), (0x0632592446150a4b768672389b7794856305789bb712131038420, (packedPaletteRows 16 0xac1055081a810d402998054882624131107842540c2a048b012b610430229808aa20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x890406746a4526a5475235379b673859ba569b9312101231640, exclude, color 0x395a24973082a460853a9682401a6957675a956114263031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82ab59387a057a297669b5568243698ba1b73a684703121051320, (packedPaletteRows 14 0x23040380299805ca026281310818813c210e0488c20a6042300914408a02)) [(0x7691324645a81b67a53a98513a985672b94a87620502104234610, (packedPaletteRows 20 0x7d005e081f020f808ba100c882640571202884442116091504438181c050e0252c20b6045b008d4406a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x205747a459458ba14933a187536874a8932b7b7101202832510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa679b524461b039817b09283703a659b774538a62512152036410, (packedPaletteRows 16 0x6e0056802b04158106a044ca01e404b120b8882421220907030b8094308118056a02)) [(0x08415b2446697235785ba976a3970586497a8652a612132034810, (packedPaletteRows 16 0x8e0006042ea007404b9800c88264057140b8902c442e209310236102300a94410a02)), (0x9ba1404546368563878b29a956089572428576937512103234610, (packedPaletteRows 14 0x274001500ba205d082e8117404ba010c882a090b03036100301298048a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1249b416a40573297b65756245639784a8975361b703821051320, (packedPaletteRows 12 0x8c014ca00e4411202488104111a0614c20a6042300a14414a02)) [(0x29439486ba057ab27375567246530789a17b4a698a13621051320, (packedPaletteRows 15 0x4d402688154209a040d00ae5007202489024412e108d02446102301214410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x538762a93073491868a4566a497835a39584227102612045310, exclude, color 0x17297a3ba52ab47855b824403597863845167a9043121081320, exclude, exclude, exclude, color 0xa5076462876931b178471936985ba093b526472051232435610, exclude, color 0x25674288904a948161b73915b94678a96458256301732032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x70a3848a1b5b0b959376a41b32b3568a085746ab6012417234510, (packedPaletteRows 12 0x9c082d100e4407202988814410a048501488093302158052a02)) [(0x47a09627a11505969748b31983805967a8635a722012632834510, (packedPaletteRows 16 0x4e0026801301098044c013d022a500d10888815c120e0493012a6045b012d804aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x61489832a5b965a14952a44036875931a4568a8023621041320, exclude, exclude, exclude, color 0x4065289610276b798a94871397b8407851a9250312342843160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x357270b4468651987a9613ab98702a95b68b329a6a51203132570, (packedPaletteRows 12 0x5a1005011e2209084a824441086049701206802308118108c04)) [(0x7b95980a466511a3873625a1658207459688a6b90542103234710, (packedPaletteRows 17 0x17c003c085d402e8417408ba024500a6600322098904c422a0905024380943400d8412c08)), (0x769ba809465811a387362591a5620745968856390542103234710, (packedPaletteRows 13 0x7810a9805ca0064415140a88854412a2045024b6801b082d8116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a40467762b9235963a6b3a520b8a9655196ba8823401514230, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0569257a756318b638921384ba7406895b4963574912142087610, (packedPaletteRows 18 0x30215804bc01154016840b408aa023ca02e4045102a84254110e0615024380a5c04a98114c02)) [(0x032695ba84271b87790a18546a498703b47ab3825613152024310, (packedPaletteRows 15 0x560112804d30069403480a6281312098844c40aa109504448095b40118094c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x38058744613ba92259bb7519b4578a94b758379012103235410, exclude, color 0xa68b708479b21459726a980491a768837946a70321203163420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17b30a86a77950926846ba45b69037a8564b156223451014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x104256468b77534b97a269a25b3745a903a97145a802131531420, (packedPaletteRows 10 0x1b01178040a20445026221708468244411220857014)) [(0x2971844670a35a7b5419ab1540a375948638425ab901232532710, (packedPaletteRows 16 0x6c014d4026810d402191044502224111086881341082028d0126610330219808ec02)), (0x128734a4057623b9b084576244590687a89731659463121051320, (packedPaletteRows 12 0xbc083ca02240571103882340c2e0297012861043022d8094c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x088274b7a01b95a6918a315b2b954095b284756341237032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09b432a786160287a547917926aa54879306347a5613521014320, (packedPaletteRows 10 0x2f40158043a804d082e6011280b9105c80aa108d012)) [(0x0283376aab78064a2b192895b86b8456a30459b75612541041320, (packedPaletteRows 14 0x2f00875007a20150222500d22089011c5006220710278243c111a0617014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x328067445908148296825a79565467b959b4779012313613420, color 0x60573a098a7b498b7208146578b5a069ba98785121562962310, exclude, color 0x283484756a7936976046915b0736485998263ba151252032810, exclude, exclude, exclude, exclude, exclude, color 0x537109a46a8598a562a478947638591664371740213021235a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8952071463a5536a81b67763b80a56b3b25347a6741242032510, (packedPaletteRows 11 0x4e802b011140299804ca026441320208225c10860601014)) [(0x58a6925bb93401823a40152ab8506574864153897b31621046320, (packedPaletteRows 9 0x139009a8054a02a405314098904c42262097084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x049727aa1b692836b360a89267789a4b3a48765114823031420, exclude, exclude, color 0x0727853a698032697986592b869750413596756143241041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a418974534585a1697039a8046a956a5329856731262032410, color 0x4692081355a62830a76a74988a6049987a52376151242049510, color 0x163403aa7629587072185697785069387951456942851014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58a7360429172981b7ba86456046985377136a856023401514320, (packedPaletteRows 10 0x1704178109a101cc00a5015220b8884c0c2e0297012)) [(0x36b950b746a94942538a2b7a80846571916849b52512312016430, (packedPaletteRows 11 0x1e8016a015440b9402c5022220b10808225410a20601014)), (0x9387038679172261b76b98456b50463975163a84a024501415320, (packedPaletteRows 11 0x4680270047420ba0244a00a440b202b8825c212e0885030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0879852486a79426b2107a683b7a508676b9856132b31031420, exclude, exclude, exclude, color 0x278542a49a907840986978306584a768a795256131532032410, exclude, exclude, exclude, exclude, exclude, color 0x8472058763766a43105a95799364507845387a6121321095420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a3793654615758a74b26a94328405ab9b57426a8912301214530, (packedPaletteRows 12 0x6c045e00ae805330039105c80a6281312098810c109e060f014)) [(0x6b981a632b057a744058578243470a85b853ab677b23121081320, (packedPaletteRows 15 0x368007200d8106c0436012e881740899804ca02644132021881540c0e0489012)), (0x2a4a1035b6057984689b7582434b678508743a655b63121081320, (packedPaletteRows 8 0x1c8055101e811540449404c88062047024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x463894b9057259a31b08a78245036784989b5a647a13a21051320, (packedPaletteRows 12 0x2c1015081a811728039014c50262111102b8425412160283012)) [(0x4297341b057a248680a76982456a04839783a964ba13621081320, (packedPaletteRows 9 0xb8047a011cc026501322058822c2116048b014)), (0x29374a84057ab263150769724503978467a4516bb463a21051320, (packedPaletteRows 8 0x1c084d1026841340289401c8092220b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0382a744b6a956503ab198295b604a93a625b56141293032410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13578a6076248a58a07675280a8536986713556432141041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0267a479455869834a8152a3527374089569a8476512931031420,
    color 0x830a2a59455a223978746a9671854671817864396901203134520,
    color 0x26a95634a74705196808974563087694587432567913212052310,
    color 0x421390349705782456a956824657a4830789a564a713621081320,
    color 0x8642a78647970594a09873126023a947639a54875611238032410,
    color 0x17896a24a55324a7841529a6460354789571836a4503621081320,
    color 0x67a4283537019835675102498a5906457185268aa712432014630,
    color 0x67874018a62965235a763465703495a789253a848911302a24160,
    color 0x2714503809a37a598a14985644987a560a6432856513262042310,
    color 0x796a8146204534728591a235734765890698475a1001231536420,
    color 0x782930a75845684915a1929a72865089174354760612303413520,
    color 0x3426509a458361a8949573a958721647878a42916701203132450,
    color 0x04512796a74a1865436a81546396047a59273a547813292052310,
    color 0x7553a968670838a49a07264753072a49542391788411261052360,
    color 0x086921a348087249a456725649a68375013754685635121071320,
    color 0x2a39145605784259960775824a0739865189756a4763121081320,
    color 0x25978041a5015639424835546a376398410837a23912762067150,
    color 0x96241806456a73a4728396798a5756491a5384975701203138420,
    color 0x9783026a2953148a737a955463508a791a9257866014802152340,
    color 0x98a71a49260577264305657245036789a31a58698943121051320,
    color 0xa02584234651797a96526379a3840596779546810a12301813420,
    color 0x32746a460572a983a895678249570a86489a35675613121081320,
    color 0x6892178a730a928301a72745630587a4613a96855645921041320,
    color 0x863a956975098372054627684407658a95943167a413821071320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2240 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2240] treecertify1168_2240 (by decide +kernel)

private def treecertify1168_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x035492583917b04a67784964985568329b024385b921161063270, (packedPaletteRows 11 0x55080e8111280a8902c210a085503058123b10298114c04)) [(0x037b92743616409a566849546ab75a3b2402b4a78921151053260, (packedPaletteRows 13 0x135003a041d00a6601310898823c211e089503078123b101d8114c04)), (0x7b940796571326486396852a8493405a792a5b83502110132a760, (packedPaletteRows 14 0x2f8017500ba205d082e8117404aa0134a012404708488124c04a18108c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x02794b64315327496835368b865320b938594a9721161058270, exclude, color 0x0564899477b38377849a37b865932ab0b2a9339221161061270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0128b492a5806783a667a9397524368a9509a6485641531031420, (packedPaletteRows 16 0xac205d4026805730079105c501e2417110b8845c412a0909024b6201308258116c04)) [(0x0b836a8425796a394597265a67816305478846a37921109531420, (packedPaletteRows 13 0x1c00ba8015102e8417408ba025d00aa4405048a8185409260250c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x438096b86435927457b48a527b5708623967569231101521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08b27a835448967937a429056723a158027a57285641139021430, (packedPaletteRows 10 0x2f40114206a045cc02e5017220b9014c48120855012)) [(0x061337475b4850992a85b986a7163291670829755641325021430, (packedPaletteRows 14 0x2f02158089a1035009e5007120b888544212181504848215c0c2e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7146a9a583a9566482320759376814a85472689021315027430, exclude, exclude, exclude, color 0x0963872549a7823a9780bb72a33b987aa79b356441121031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0623a4a5890443897789ab73858697b09758656241131021430, color 0x083b39a7490828795a57b97b8319ba40ba75856421125021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b672483459657a83795a80459b1583706979a4b4921124061720, (packedPaletteRows 11 0x56042ea017420ba021ca01a4045120a8881c302a0615014)) [(0x03a72595436590773a844836b8416478390986a58921125061720, (packedPaletteRows 10 0x2b400d4407a101d00aa601528028905c421a0909012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x03984374b65a28538292706b79659043a963549821141061820, exclude, exclude, exclude, color 0x04a7346458728369226a5b64759836a0586a939921131071820, exclude, color 0x05828994a853073473759a46167a8950795a649621123061820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7515807a6423869463b4273a9450869345a948a66921102351870, (packedPaletteRows 15 0x3e201f08178107c040601168055280990144482e22050c028215c0c2e0293012)) [(0x01988b7b46367a87a62708a345b653490b14652a5921542021670, (packedPaletteRows 13 0x17880ac044540068113300b9404c88264047140888444410e1807042)), (0xa5b309734825467843478a76a481805a376685a39021102621540, (packedPaletteRows 7 0x56801e8117300b9405c882e4045042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x089b3a6b942b7623a87a09a36791794a0b6427ab5641132021430, (packedPaletteRows 6 0x2281114048a014cc026404f030)) [(0x2984049b85374673a273b9a925810b8a945457ba56a1123031420, (packedPaletteRows 14 0xb100d4209a015ca01a441120208a034480222151083821340c1a048f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x41659479896b3749b2076a872538675b8b74956021531031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02499b860a8a9b272a6a32b919a84b303ba4856481136031420, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x432159a9842086587a257a296957a376945a69485601138031420,
    color 0x08442671753570853984968a8596a159420a36257921213036480,
    color 0x4136574a213a987274899a7826580a5946195a675601823031420,
    color 0x7a8840759193157a4936872574601964a8543a896012203532170,
    color 0x2697445a793a5352868a979872610574896486735601123031420,
    color 0x750369a8261823434798457aa9627068479124569a21305156830,
    color 0x0647934a3872a64a78890535879182a90474598a5621136021430,
    color 0x3658895a20a47947a27903a2168074a8951439585611263031420,
    color 0x024a6a597359432a7889769872617856a90695835641123031420,
    color 0x54a70a68a4786316359412583978540895a175469621302172430,
    color 0x0889436a576a704734a91782326a84789609a4265621931021430,
    color 0x098a274a7138a646249893075a9743980a1453785611626031420,
    color 0x03749a662a485077951a86a5623397456a0845935621921031420,
    color 0x3892a6474a7082a35909586573910975a428a6575641138021430,
    color 0x9234815a807642a875a7037812303579a41639585641626031420,
    share 0x847a436638a2b043ba571796b528675a84226b5a5601531021430 (packedPaletteRows 0 0x0),
    color 0x465402a9a87389668937873a75a1938754035746a521126041920,
    color 0x257946aa486830787a42539218a1a896457345985601923031420,
    color 0x467501969a2086373aa3588793a9a385760356475812212079610,
    color 0x18733a99a6745296a88765a597864258a704589a5601321021430,
    share 0x8935b646a8b054327504986b3297058436b548639621121031520 (packedPaletteRows 0 0x0),
    color 0x1aa677898240a27589908663927098416373769a564123a031420,
    color 0x83675a89098463794a7a369528312a94780267a95641126021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2306 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2306] treecertify1168_2306 (by decide +kernel)

private def treecertify1168_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x06418a343732506a97249a7b2795a725930b36725651146021340, (packedPaletteRows 16 0x8a8035082e8051300a910445022241111088844440ae085502498094310218408c08)) [(0x134a68943792b76785340752296b5b25869871365650141021340, (packedPaletteRows 15 0x1d40268807404698054a02a44130c0b8424c109e049701488095310298408c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23b4b97683758998453096145a8631b55926b65110242012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x349b857a481869772305466281a23658797a56385610124024310, (packedPaletteRows 11 0x1e201e8409402b98054a026405508498095b1025810ec02)) [(0x285563b34647a8bb7a06759ab46a4752818275347930121021360, (packedPaletteRows 15 0x160207004d5008a10450216500d12098840c408e1093048b8185c092a028ac08)), (0x084b653437729062a89876a924537589a176ab355651146021340, (packedPaletteRows 15 0x6042b01114083a024500ae5003202988854421e090503028124c04ad8816c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2749b63843894a70685ab6418364276528374ba510125026310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x156782b49a365a9865b372289a73a6b786b7918a0520101431620, (packedPaletteRows 13 0xb4085a022d00a2601522098a0243012108504898225c0c0e048ec02)) [(0x1829257674ba9b73890584a97b834b6a7489b13a5630121041320, (packedPaletteRows 13 0x17820ac045502228089202289014421e180f042b8185b10098404c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2a16b9b046289873a367538939a7b8895a63756170251031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x266b51a914a7374387649736793b5457a423904150202362510, color 0x72981b583ba6789254343567136457346751969010862472180, color 0xa92b79762b32b790156b457a6a9547457963856130241041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x459a674a7503658183697584894a738647927396b610212012350, (packedPaletteRows 9 0x98805a102d0226500d108288154300e1083024)) [(0x2a3489a43616435b7615657a983675b7a31752b30910202712460, (packedPaletteRows 13 0x178208a805502168091300b910445022241111088812421060917030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x507379216631844a93189279456a76a954456a6120302452130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63029a43775615a675a68a9648975a307832982018212519360, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa37b1b46930387a27986849b486968b37b17639a5620121021340, (packedPaletteRows 7 0x56802b0411810794024120a0491012)) [(0xa6731843850b37427b6594b846885b637b1783565620121021340, (packedPaletteRows 13 0x15a00ac4056102b0413810ac013ca02e405311098181409260293012)), (0x23ab1485368453a78a590764456674b38ba832759510212072310, (packedPaletteRows 11 0x35012e805530079100c482e20510c0584244121a0497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3827949b804b2768437a9b237648b3413b69856120169031420, exclude, exclude, color 0x45814523a67898a42076568a1654387a86154a5320127071320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28b57b843606a45695579a985a7a97b48147a28b3910212012450, (packedPaletteRows 9 0x17a00798024a02e440d120a8424c121a060d024)) [(0x853aa696b7037492b3b689974b61835a4493872a7210212018360, (packedPaletteRows 13 0x118808c04260096a00b4085a0134a0124055140289054422e0297012)), (0xb786264437078356b95a8735479156483a239b649810212012670, (packedPaletteRows 12 0x4c405e102f0217808aa0144a022404b110a881541096060b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1278945436b3734a270289a986263598787931655650141021340, (packedPaletteRows 12 0xac0415010a8053300b8a054422e1815048b82244109a048d014)) [(0x17b893449637a672350684a28698b549723471855450121021360, (packedPaletteRows 16 0xbd00560226a00d4207a044cc02e5017220b9014c442a2113102386044210e0891024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0278a941b37a7346a09a918b8690a7937ab8256142813032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x379413998604a67826a5a784a4225a83956837926510157021340,
    color 0x28137597a6049285632a379867aa45698497a8366510251031420,
    color 0x24956579a407a9148aa187381a587543973694856510232032410,
    color 0x7249a518561a41392760854679836a9475837624a902135036210,
    color 0x194678a43702a368965458972a567a758327219a6530141021340,
    color 0x573620849a9a138754689a346570854978297654a011202472130,
    color 0x178a298294a75632950564a75188493a74935a685630126041320,
    color 0x8a635347572a64238909762a8497958a2917a6386510146021340,
    color 0x2a4559a3470976583467684a91684756819692a7a710212012540,
    share 0x06891544b352908234677495a8264968091a5832653a1a1021340 (packedPaletteRows 2 0x2f100f810),
    color 0x89572437560387436719a1654566a314892348a74a10292012350,
    color 0x26438a5346098255877a3498763657a38513a976a710212016540,
    color 0x19840674a98169721870a6a27492870a465439a85633126024310,
    color 0x34713a299a86369a4505784851719853487359465620126041320,
    color 0x07943424688291529876639575a8656974136547a810203173420,
    color 0x084623a6957369a857315486564a93541324851a9710202142360,
    color 0x82491a368a03569347525825674a4586991368745670121041320,
    color 0x087a265a546479136496a53798545987152481a78910202172460,
    color 0xa76414998357a729560684498565249372137a458a30121021360,
    color 0x039427a5678945647149638a9433561877263851a810202132540,
    color 0x6234a4380897524a58a5979785a75a3968a371625610142021340,
    color 0x381649160359475293a7868975628574962957815640321021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2308 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2308] treecertify1168_2308 (by decide +kernel)

private def treecertify1168_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x91750246b720369384658392b85756824904978ba621513037410, (packedPaletteRows 7 0xd082e8105048780a5310118414c04)) [(0x0b296a88474930b5a943264874a3589a76016527a831152021340, (packedPaletteRows 14 0x2f80175005a103d022e809740269804ca01a28110c03842140c09840ac04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x647a9558919376b52134695b32867095264577a031124024310, color 0x6097685a621a59572387a93ba780136985461b0132205138620, exclude, color 0x5740869b4b832aa278345a9740a975823b59727121103534b10, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8550244673981986320679b56a98205b367b9ab721313052810, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x376120854985971b89a75645660248a7998173240921303463250, (packedPaletteRows 13 0x15810ba103d02165017120a88824122a0617024a8095b102d808cc02)) [(0x73850676981329a894a483456960248a72b76a49ba21103437210, (packedPaletteRows 7 0x3e200e804b30059402c80818090c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x274634a857861584956b6a30b645a8852ba3756031127024310, exclude, exclude, exclude, exclude, color 0x078904a311632951834574658647a9794638a6a221803974210, exclude, exclude, color 0x865a373ab50718460b745607425968b37a68574221143083210, color 0x709a68426379a9883474650b49716a34a7689ba112203834120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0398b564726455b8732a969a315b06948642178ba631102421530, (packedPaletteRows 13 0x1c007c203d1022600b220b8a03c301e090f044281843081d8092c02)) [(0x5a0193646284586b577b82b5a389b674524675930731102423610, (packedPaletteRows 12 0xae0055402a84154042a014cc006441312098885c12098800c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x53b8044762352765aa25364804576918876a4b0131102824730, exclude, exclude, exclude, exclude, color 0x90b38727196867594851b55b407289a37594206142303253410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b47a0664a157832351b987a36b86a5b473583a67921102326510, (packedPaletteRows 11 0x60122808930049102480a6221108428184409260293012)) [(0x096776ab482578943859385285a16a05379a93675921102321680, (packedPaletteRows 11 0x5e20128413408694024881224170c0b842240c120495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x854a8995b371b9385a714748206384793279b140122510a2350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a6597b4584313786273995a350b87467489b49621102325810, color 0x0b76945568b163b91180a85925a96043725a9a9412241072680, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28ab0a974516439397846785465573869b8362719a01202162340, (packedPaletteRows 12 0x3c1045022e804f2803910548096209710218600c112e0857012)) [(0xa239964b36074396487580b247a70ab36123a7695651152021340, (packedPaletteRows 13 0x17880ac10460426a005440b9400c80a6241111098823c211e0291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x283a9ba3993775b8a507445613689a68172a996071212082350, exclude, exclude, exclude, color 0x483439b7028528b57a70696b0b6938127936556651142021340, exclude, exclude, color 0x4826703572b6a4a620149a5875694a56b981798109251417620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04b876a34926a9852ba7839b76590a38413864b98912201314620, (packedPaletteRows 15 0x5e802b020f5004a043cc02e500b22058903c411e204d08418212c0c1a0483012)) [(0x0b47a5624815a06638789a5438673a490936a7843912321017620, (packedPaletteRows 9 0x17500ba205d0222809340249802488264043042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x07270b9431624869883a9585a67349438679139512601517420, exclude, color 0x956a85a8337184914a3b492063547945321a736012281042580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21b50369373b657894a9764657459ba306a732458601212452310, (packedPaletteRows 9 0x17a001a1004c02e4417202a8884c301e0895030)) [(0x2136938b37574678a40ba9456a4609b378a7b2367901212462310, (packedPaletteRows 12 0x8c014d4006841540499802c5026204b0c0a8422c11160851012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4097656b42818528973a967180946b3678491b0132203137420, exclude, exclude, exclude, color 0x21993ba76b35874570646503574a9bb475239a6601212452310, exclude, color 0x258a901577386a13796484650358a6977924589301212462310, exclude, color 0x8b52631a408b32179a075574503a8b597a4289b431212054310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x264383a8a557943938455a45610a9486776192a8a901212062350,
    color 0x4a0236779487451598368493a5870a93161854390a12206136520,
    color 0x28338799475986a14350a745617683a94764a239a901212062350,
    color 0x025384569872a0437846a472495986a7350a73855611162021340,
    color 0x4a397466581073982a87069850258367a2a679845631124024310,
    color 0x294a0a7516734678947985465530978a6a8362918031202162340,
    color 0x210536983498a837467a59456568930a4984a256a701212642310,
    color 0x0a23a753478149569348956159678036a54684374712201612390,
    color 0x679a245a877483139a6715a8465389a1682539675001202162340,
    color 0x70a63878494296a1a584952656840719a53649710921303153420,
    color 0x2883679a76349019430586465703a56849a4528756112a2042310,
    color 0x26a97309578a45a76887944566314859034852961001212462370,
    color 0x248a798613a4767359596a465359a1687a6732917001202152340,
    color 0x304884374656a7363859a764964257098a357a920912101251860,
    color 0x27a98466383569a9435772084579a786518a75265601142021340,
    color 0x8538276a6467a03734a546465193a748592153875a01212082360,
    color 0x7657438943a041524508963966580279323596878912121073540,
    color 0x633827a7a6a9395876568a456149085378215379a901212052360,
    color 0xa823015697684395745a6847a8097536464389517612201431920,
    color 0x2589637a093547243a904668713609a87a8793625641182021340,
    color 0x832953a9647389857472a6465a680713915267985701402162340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2312 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2312] treecertify1168_2312 (by decide +kernel)

private def treecertify1168_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2694375847b851653b6892153970746591aa84257610132024830, (packedPaletteRows 17 0x5c00bc2035021a8051280b8a05440ae1811084b82404112a085303098095310258414c08)) [(0x847b72aab96439792a46352a9b509b54a36164b75630121031420, (packedPaletteRows 19 0x47002310118408c10460223008f300b9103c481e210f104188134301a090104498183b081d810ec04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95174863b5260a86791aa5429086547398ab9715b420241a15620, (packedPaletteRows 12 0x9e001e200e5011202489024408e180303088091b100d8106c02)) [(0x5a6713961b840294b8362b743085746399318674b720251451820, (packedPaletteRows 13 0x15c005c042e00aaa011440aa1055022a809340269404430198110c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2833b89b6508b64655413908564739a94526346110242952810, exclude, exclude, color 0x37955baa189393a4824a870843752a8a237b56517012b024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46992151b74967b3a4a681ba30a87459335246a95620516032410, (packedPaletteRows 17 0x118083c013d081e4407202b8a014420a20970c0882404112e084f03076201b08258110c04)) [(0x1a59276b328066742905792b54063578984351965638141041320, (packedPaletteRows 15 0x57002aa015440aa1055022a809540289015c302e1096c40b6104b022d8096c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2417b89ab3957855939a78089574b3835927b65140212032410, exclude, exclude, exclude, color 0x014827ba059376248a82b66735b8a085ba6475631a624041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x163b289a56082399a3877b427568356ba49ba1785640141041320, (packedPaletteRows 11 0x4e081a840530039401c808a2417102884204112e084f014)) [(0x1a9b7138320782b2836bb94276569b8a347389655640641041320, (packedPaletteRows 12 0x1c4055402a8805420aa043cc026500f120788104110a0617012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x71398795ba27849632a42765604a3b59a596756031641041320, exclude, color 0x695356437548a6847b6876b212745098a48b579210213013460, exclude, exclude, color 0x915298b24746394b275896847176801436457a6510323018520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78420ba19b20456a4639b865a23965ab038164ba5631291031420, (packedPaletteRows 11 0x3e801f100f8407c103e021f00515008a204502125007012)) [(0x7a8447b2b5038699ab72136251bb8476538469575610623031420, (packedPaletteRows 17 0xf8809c103e022aa0154409a1055020e80512808910245012240104498184c092e0283012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2878419a16ba36814b38376b903a7b4969b6a2755670212032410, (packedPaletteRows 9 0x138024a80450122804930079402440820887012)) [(0x138269a7a30b87249278ab256b76394a8987b1a45640191041320, (packedPaletteRows 13 0x74403a105d010e804d300894024881a2405108b8823440ae1081044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x896aa3348639594b826465b58962a01362587ab021541021340, color 0x6550843a782b79281634b795b0468a75b256aa7131632024830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x326b85495aa9637752b642765073b689a14837b95610421014320, (packedPaletteRows 15 0x1e202b081544089804ca01e440d202a8a0444822211504808220c109e0603012)) [(0x3b2802569380a72978a242765753984a0178a3b45641591041320, (packedPaletteRows 10 0xf0817500ba045d0106804d2806860342122090f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8297164426075647835bb98243645a89771b3964ab30121081320, (packedPaletteRows 9 0x118022a104ca02e2107084b824041116060b012)) [(0x3a78923ba58a3256a768425670b85763a17368545640121041320, (packedPaletteRows 14 0x70053500aa045500a6601728098a04c4826211310418814430220901044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x65406539798127963b583b9a4017658958462a8121432024630, color 0x40752823b9388b687357467641a05b6295b7aa9110542672180, exclude, exclude, exclude, color 0x13271aa9803224b79986b92738796a87396a156480641041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x24179849a8083547935a365a7a476598383a59676510212032410,
    color 0x741842318797a326a8a5265740a86539493a51876550921041320,
    color 0x2434a95367716859a864856917a05a649178724a5710232012430,
    color 0x69578737845214aa89a234657034159684125a892910362063170,
    color 0x4828716a07654917a8361932aa349685256a34976520517032410,
    color 0x731889a305a924967a1262458a497635883751495620561041320,
    color 0x740a321469619878254956296749586107436457a810323753120,
    color 0x122a718a67097233895a925769a35986a84a93516540541041320,
    color 0x2563a348970687a786a95446531a84957479823a9a10212012360,
    color 0x56839a634772056852466a74909435a782154839a710212914360,
    color 0x024a86379867357892a1287959340a86731975a66514521014320,
    color 0x7938a6a9a2478835724a247560563794891a48375610251041320,
    color 0x27358474890659a948a2a6629a77a613859365475310124061820,
    color 0x96015497a5687a3125a34787a612760852437856a530124824310,
    color 0x74432853960896456387a46456513a79882579369a10212012340,
    color 0x933a265a54670485635774a850617394882479364910212812350,
    color 0x436782a12363728a959475864a49065373a159865601521041320,
    color 0x67428a7603964943a1587914a280957643649287a510213832610,
    color 0x741384a7a8965925a457268740129378687615396530125021340,
    color 0x79692936283a78a735a6426850783a64934a87915610241041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2320 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2320] treecertify1168_2320 (by decide +kernel)

private def treecertify1168_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0564640736150a8ab8b89434926271849309834a8921235a52160, (packedPaletteRows 12 0xbc082d080e810b40279403444061803042a8125c052e024ec04)) [(0x046b67414a57a03983389ba3b2425389140813957921267052160, (packedPaletteRows 13 0x158085a204d0812805730019404c881a210b0488821531019810ac04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x75a94564807526a06858526a42309687a871418331121024350, exclude, exclude, exclude, exclude, color 0x074230b317508a9575673849a38492603a914a9121295854170, exclude, exclude, exclude, color 0x0879a361653247b97b6543796590b4238647539221108458210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb7050a9417356a676385285498426509a359a7829621143832710, (packedPaletteRows 16 0xbe005e102f0217808bc025e009e80813000888144222108304888123404918092c02)) [(0x3255a094173567960ab884a6998b450a2694b283b021143832510, (packedPaletteRows 19 0x36009e84054086a0154c016440b202a8a044422a205308418243c0c1e049301468093b1019808ac02))] [exclude, exclude, color 0x08a342945697b79678417a7690b38224b658958231515062310, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b1869594a364a848b274a53ab9a503b168738b68921502625140, (packedPaletteRows 11 0x56010e880328049100c809a210f10238604c211e0845030)) [(0x0a476328352610a57a1854b48a775482930984573921631078260, (packedPaletteRows 11 0x5e02168417408aa0234c012501320268844c40ae0903012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a8673b4781373417a85386725408a639a86b69421621025470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0489532154078a7b7a4a46282684a350956a869721161082570, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x286b078a531a24b4b73065b7a367b609893645825641192023410, (packedPaletteRows 11 0x4e00a284114089a0154a01a441310278420c121e0887014)) [(0x397b0b4a81108a5478896ab728929b75062a934b5641323023410, (packedPaletteRows 13 0x158801a204d081a804f30079403480aa108304868211409220291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x41754ba9235883a205bb8a27975a4837b489a56021713032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07b9941176a839a6207a37292b7049893264a564a1b36032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b6876a5498530629b47ba39a96a3b180a3714981921127087620, (packedPaletteRows 10 0x2b0051440ba012ca01a440d20258424412120609014)) [(0x0a5826b947165028424795b397594386063795483921131087620, (packedPaletteRows 11 0x55402a8811420aa02550096500d20228883c412e0903042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x095784348645b7a48a279a85a3b740a35b61719221131078620, exclude, exclude, exclude, color 0x0185a463590276967a28969638514053a147949221847078120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07934b565b807a2829a51789638a749b0b29a3585641312023410 (packedPaletteRows 13 0x178027a100d021e804930069404c88222809102886034212e0857012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x0a397615b80a72929a6671b5389546a02639b56441312023410, exclude, exclude, exclude, exclude, color 0x013469a57208786897297b318ab740627459356341152023410, exclude, exclude, color 0x28a6a17076923b0a858724376098a4748935149135521081320, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x413756aa832979868a7269235207596a337a29865601518023410,
    color 0x095848aa4673a98634370819726824570a6a67455621213032410,
    color 0x6573a6774802149439064a9288039175415843679821256053120,
    color 0x368474a7057694a99a05a932120954a3782579465611236032410,
    color 0x839a617990176645a207732a504752a3925a79465641536032410,
    color 0x04837a4981178064696957a21393a7945205764a5621326023410,
    color 0x056a394947186a54a87305a986775846982457965621123023410,
    color 0x0784357a857a80949292685922948765063294575611313023410,
    color 0x36a9048946487a251526728955097a1488a543976721303153420,
    color 0x059748384627562528071a7687345a0963968a4556a1312023410,
    color 0x0279aa74186093a565899352a2a398470849265a5641136032410,
    color 0x065a781a98459a3346986764a32203968547356283121072415a0,
    color 0x1a74385a566840747a82a59726a57428623684575601313023410,
    color 0x057832964a16a78a8457437699048237a8396a524921105352810,
    color 0x15a32468254a8977397838a56647093a597248535601612032410,
    color 0x1aa2436947756284839a7568a6740a85238257465601513023410,
    color 0x043996862375469aa5785a819801a563976a14834712207531620,
    color 0x68749a3719205278805995a3707984a53325a6875641162023410,
    color 0x65784a9110a98267870592167082a76493a795465641323023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2336 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2336] treecertify1168_2336 (by decide +kernel)

private def treecertify1168_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x164873b437b86375a898522974502ba5367a21765650141021340 (packedPaletteRows 15 0x35401a811540289401c882622170c028245410a6060101498092308258116c04) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x23459a70b2876b2407513897a920b536b749856651134034210, exclude, color 0x17804a69326745296705aa4975a95082951a656323141021340, exclude, color 0x67b8a635753698b7a969865701934875257a8ab130212012360, color 0x1a37b89873871a303ab69347a472b9684961756220461014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48391a7793b7aa93054662b91302689b7274ab385618124024310, (packedPaletteRows 10 0x1310114206a044c808222170c06824540c2a0496c08)) [(0x968b4383a6a58729047612a6b8390b6a52b4a5385651124024310, (packedPaletteRows 12 0x9c4006042701138027a103500ae600728078123b021d808ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x847159395793b0248b567167938a25438265756210164024310, color 0x84933971955242389b7a130589473642385a7ab710142028510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1377a45492669ab22ab45b97a03865479b46a9578520131031620, (packedPaletteRows 13 0xd8201c011d080e810740269105441261817042080a5b0221808cc02)) [(0x769b14645262b349a52786a57038754693179ab69a20131031420, (packedPaletteRows 11 0x460216881730088844412160855030080a5b08258110c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x38476549a8182a30546a279520b8a69795a7856671124024310, exclude, exclude, exclude, color 0x9a721841768659a6b91358b9365478b29678aa8010232b32710, exclude, exclude, exclude, color 0x74a6239781ab90285ba57690735a6469352b756135612042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9275634a38176328690481b8925874593a6437895610521014320, (packedPaletteRows 12 0x9d0056202f010d500ba043ca01e440d108688154302e0901014)) [(0x8a9624b43757679b466ba81765a049758133a897ba10212812960, (packedPaletteRows 12 0x8c4046021688154200a024cc0265007202288124300e0841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18624a9734239a95360781b5928356a89986a3b45640251014320, (packedPaletteRows 10 0x2b04178081c015d021e500910878603c212a0601014)) [(0x8a3271997a23543b7a19b56572b05b79ab1953a75640241041320, (packedPaletteRows 13 0x11a008c4046082302118088c0135020e501720268844c301a0901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x973236a54049a84470534657581a79821795ab8101282572140, exclude, color 0x278649682b378920456a197568295795b246856130134034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x896526813b37857431b478456068374b57234956ab10212042310, (packedPaletteRows 10 0x2300534405a104d011a500d22079015c44020297012)) [(0x5ba42681353487a531687b45607a3658482369759610212042310, (packedPaletteRows 11 0x5d402e880f420ba024500aa6015280791054809a0601014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74a8193827985652ba572576404673a8931a68745630121041320, (packedPaletteRows 12 0xbc0815022a6015280a9105c442618130483821340c020297012)) [(0x654896a756389a7819342345702743698b43921a8710251012650, (packedPaletteRows 11 0x3600a6a01740249405c80a62117102b8215409020297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6395384361658a99a7375ab38a7965a7926b12b012201517630, exclude, color 0x3948a5a9b673947682a94505874369684a37156120521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0xa249475986035175a360847569a5390a627286458631124029310,
    color 0x8257038a9496537640756a948324980a674a95385611125024310,
    color 0x312879aa97849362071a6548a84a35679a1596385620641041320,
    color 0x823957480a5179a840759a846a240983635649285661135034210,
    color 0x2793a8434685758673657a7645a01a65348a52644910212012370,
    color 0x06278137a993534785a109598a78730a513a59876542241041320,
    color 0x39580674a6953678a37685456a039571481734a92512212014360,
    color 0x27936943475a69570538a6453410a5769785a2468a10212612730,
    color 0x8a69145263592743756857824036987544157869a430121071320,
    color 0x1639793678a489a3a485527640a45836787a41966520121041320,
    color 0x25497a6863347a368254876279807834659374569810121051320,
    color 0x69351848367a4523a60674a875623a57821489359a40121021360,
    color 0x95a32677698a54a36909474566413a75832758465710212012390,
    color 0x42a439878697383a5269256740a35964869831545610521041320,
    color 0x92782833a56a83648957571a90471935aa3549724510412072380,
    color 0x7584519696532976674846328038742592945871a810231034560,
    color 0x6a37897608a283794065a421782904367735a4685615125024310,
    color 0x8a275a936489527a701442a970438796a37596a85613621041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2368 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2368] treecertify1168_2368 (by decide +kernel)

private def treecertify1168_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x39512b8843b53964819aa73b6974a76b1542a7490601202452130, (packedPaletteRows 12 0xbc201e082b02078086a0444301e109704878225c109e0495014)) [(0x436209aa5907b3818745b169798b4876930958125623451012340, (packedPaletteRows 12 0x4c8056202f0203420298034880a21150c0a8425c0c220297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4b65a39a3207386a420979741b07392b73b5a56112545021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x43625a3b947390a9847b0783a7b10b974a28745a5612515012430 (packedPaletteRows 10 0x2f10055008a0134c01a500d22028844410a60603024) [reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6810a724a39b279a728b763456891ab47348aab021903634120, color 0x2b30595ba0476856a96b4a494a6891b08425a69131232012530, color 0x0784a9b34708417636928356984675a0a674156125531012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a7b57a3481768a936680b8342526b37045534b14912241012780 (packedPaletteRows 12 0xbc8045022a808b402b9803c8826241710838604c0c26048d012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x63046b3754968371854295389082536757813a7412201912640, exclude, exclude, exclude, exclude, color 0x0849a375638a3952b06948b66a5140b8ab62456121352024130, color 0x04879567190285264a1a35962945786016457563a2831014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x096a43b38920a13286859ab967547a25890785915612431014230, (packedPaletteRows 13 0x15900bc045d021e8055300694044442a211510228605c121e084f012)) [(0x084273536760573a6ba8411b587ba76415056a879541232012630, (packedPaletteRows 10 0xb20114201a044501124405102b8425c112e028b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3675a840621578380a6943874a8065277a48156212531014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0981b3572845aa48277905b2a876724809a47a925631135021430, (packedPaletteRows 12 0xac105e0226810d404a9100c4206208d084b82434111a048d014)) [(0x27b166b99a50439b420586a72934097a683835b95641125031420, (packedPaletteRows 11 0x16200f040f4407a1055021e805730039100c42062091042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x9a3720456a28369b50767928706893b18b57656113825041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x27360a4a793961859304868127a4a5930279457a5618126024310,
    color 0x97a01944482366739aa5828357a20465789165975632101821430,
    color 0x0a24343738705579a679582a486918a62308579a6516145021340,
    color 0x385a023716247986a97847158956a05a796484569612301451230,
    color 0x09a826325737851735616a9898a76406a9547a925611342042130,
    color 0x2a510846379627578963459a7a409764a58a65878431132021630,
    color 0x2964063347853a6792738598a5706475189a59245a11202814630,
    color 0x7341075347a9682a639684654a80856947aa84725921132021730,
    color 0x734053878296424a63a5796a48506795184924a85911632027130,
    color 0x382649343792605a956785a21748a2168377a5365601145021340,
    color 0x834a74538770265259610a8479469504a825a3979612613023510,
    color 0x9851064347264757256398693a80578a1964a59787a113202a530,
    color 0x05570a886748213963639424769978546a236457a912103427510,
    color 0x423036884779629a617045678a59835a076a97385615124024310,
    color 0x756a01583698a43896083784692574230a9937512912241041580,
    color 0x6a894436324a9792a32864947181738a065a87695601172021340,
    color 0x623479580a69734a9680a5a73857950a486495815612231012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2562 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2562] treecertify1168_2562 (by decide +kernel)

private def treecertify1168_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x08ba7b943714725948683536a48295063a75869a7a12201316940 (packedPaletteRows 7 0x4d0822809530049402c80aa280b102) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x071539b36a610495a28634b237945b204379a5962175a027160, exclude, color 0x01758664a813ba4a7b3832a626301a745432639412505725180, color 0x9669358078364755206a458180a19537157a878231142042360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5468627275798433b9125aa39b6ba9143981435b0401602312760, (packedPaletteRows 14 0x17010f4404a0444c026405112088884442222097084a8243c111e0853012)) [(0x04a847169b958037ab2798b86a2138a9b31b967a5623147021340, (packedPaletteRows 14 0x302178089a202508128107402898034a022204d0c068424c120a0605012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x596a7a504239394820a43756691a752954716a7101372625130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3174798a1b9870584b2065b160485926769253485652313023410, (packedPaletteRows 9 0x158801a10350092600f280690154302a1093048)) [(0x3b8059a49717a63273a0856197834a0699a837565621125024310, (packedPaletteRows 11 0x26202ea017440ba105d012e80492809901540c0a048f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84b21b63b95367691a05973420675483965137b8a402241581620, (packedPaletteRows 8 0x3c4046021284134084a012c3016090f030)) [(0x29a37b84970461628307b826570453986658b9715614521013420, (packedPaletteRows 12 0x2c405e020ea0134209a043d010e601528069011c420e2057048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71803387913a5ba96481295764085673aa3794855625921014320, (packedPaletteRows 14 0x1f0215802ba10250106805520208a05c480222090849822340c2e048d012)) [(0x69a74ba82431747938a5134590786453982a53645901102628710, (packedPaletteRows 10 0x1b100d8106c04151026804f300b9403c40ae1817084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x380578927983a32509726591735086495376865146214014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x9a81794a30268713820641657047835a92348a975665512024310,
    color 0x9a2084a761538735047685967237960a5376a4985618124024310,
    color 0x7682045347a938665a0a345897241865097369489512213017620,
    color 0x04a36099a789a156587243437565734982784a355811602327160,
    color 0x29870593875486947307166a79a68105465a4218a311232042570,
    color 0x07626533479164598a75489a275406a8959a4831a312201817620,
    color 0x4aa3609698784257785a537460541a9868293a549011302623170,
    color 0x0562589a7a936a3434874376557a01869284791a9611202872130,
    color 0x0a4761393a6529836459878495a2870645a86a32a012401521690,
    color 0x378154a6490396a7a39085a9871507896482695a5621124024310,
    color 0x387035a4768927a6919a64645a602948724789635012103483210,
    color 0x7539638a97128036a2a75364748071935842a1532701462954160,
    color 0x249139768338978a470585a6132657a98a9584765601124024310,
    color 0xa75601780623a8493845748a5953278a0235a8474912616057210,
    color 0x42938783a3706897045627a696059a8273a674585615124024310,
    color 0x743689a6154a28273295a65135890463769a52842401102359810]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2592 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2592] treecertify1168_2592 (by decide +kernel)

private def treecertify1168_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0xb5a690b81273948a527381276a80687b439374569a14201316420 (packedPaletteRows 12 0xbc205e082f02178080c022d4012840b4085a0234c02a404f030) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x3525b64a861658464a7a8675972054a8843b57b012313a13260, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19b0789a7034624b653869856324a598069571825623151021430, (packedPaletteRows 10 0x1e8813408b98014882e404f0c048423c121e0887030)) [(0x37840a1107269b85a3a296698b3956a40256b8415614352021430, (packedPaletteRows 9 0x17820ac0825401e840f4087a015c0c260495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa78350b42b4756827a062959617a86045b35468a9012313613420, (packedPaletteRows 5 0x158407a011412060497012)) [(0x3b7a594697304284971083865041b9856498516b5621523031420, (packedPaletteRows 14 0x2b2007802aa805d102e8415300790154500a2415110a88454412a2053048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x42738460745b3978ba802b6a0a784b85ba12756121535021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25a90b54347868ba05347936b1684509768a7259b713212412830, (packedPaletteRows 9 0x135005a043500a6601122069014c501e210d012)) [(0x0a9739542854656869028742914865097356ab78b612313713520, (packedPaletteRows 6 0x2aa005440aa04550126404f120))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a91548b307639a77a6281795476398502935a645624512024310, (packedPaletteRows 9 0x118081a8045022a808d22018901c302e108f012)) [(0xa3b219a96077b845098685a69406358971857b345643151041320, (packedPaletteRows 14 0xb200f820ac0856012b00455003a1014c00a2805120288814421a180d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18398b07a194851a6309a93787095a438257943a5624152032410, (packedPaletteRows 10 0x701094208a0134442e180f08468183c091a0285012)) [(0x0ab73185203439ab9827247893749ba806938a715612541041320, (packedPaletteRows 9 0x11440aa0435009e600d202688144301a084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3908a4a829896a720a36b21779b04878a463156141763031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x8631242409556a97756297586307568491a96478a902131831420,
    color 0x5963701421769768528a54986a40459681737456a012303483120,
    color 0x382506a47214595342a69767a894768a18a461351901203536420,
    color 0x085296873a519947a3867154643a087696237a84a711202452310,
    color 0x958230934681543767a5784690a756384a2358795011202642310,
    color 0x5687406a2349834a3792437560a987516294718a6011802a27130,
    color 0x7a9973048356398a4802a168210356a7985416975622164041320,
    color 0x5924706832617657a898a4768240439681747356a013205159320,
    color 0x2831a0746174574a85938686329496837a5946325702105632410,
    color 0x39580292047364786a78596459516783a6a58792a613412012340,
    color 0x372619714350a784a589891a792a47836a5682975604215032410,
    color 0x3565063727a199874896847a3068234a79327485a912105485210,
    color 0x873721a965aa53891867649814350786929463755601242042310,
    color 0x6214679385a2879a3785a932741a7563085971465604128031420,
    color 0x9724a6a58092837507698921330798461439187a5614525031420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2688 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2688] treecertify1168_2688 (by decide +kernel)

private def treecertify1168_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa53076851389a75386b03126487876590ba9ab584b12261012530, (packedPaletteRows 7 0x56082b010728079104c809e0613012)) [(0x2856b4370a64516347375ab47a3a84367b0762b49b10212a12650, (packedPaletteRows 8 0x8a80051022841140859105421060487012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0815937493a6679b37805a289756b0893975656214421021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0268b7314897a32785190697862a96042b5421685614535021430, (packedPaletteRows 12 0xbc011d081e50172023890444112180f084b82154092a0297012)) [(0x02a34b576875a7493a490b97a8417602a825b6375631125021340, (packedPaletteRows 10 0x2f100d4402a044500a24053108b8605c211a0911012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0ab9573ba46524b21633895290a675473695a56142791031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42685b94709a8158740296a719840ab37376924a5631132032410, (packedPaletteRows 8 0xbc403d101a5011110888444409e1813024)) [(0x94a17b822360a8b362708a6980a86947331985b65624191031420, (packedPaletteRows 8 0x9c103e04128409402b9401c80ae108f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x479569b304a585b94b187ab9704829289617556123325021430, exclude, exclude, color 0x486727980aa597602581723079864b986a45756231135031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9561786bb460a345a0b6284670b8a4597753a8194a12281092560, (packedPaletteRows 12 0x9c204e021f005744039103c808e2403110b8245c108e0607024)) [(0xb5407748108a98a36894234863965a7b09a3b651a612231012580, (packedPaletteRows 9 0xf880bc205e042f0113402794024808e108d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5629867a1639b91087a4653705b84642b387579130242842310, exclude, color 0x4871b90835b492805a54720958ab7437b954156132971041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7381ab8407621b7990b8a91456490385745798325623512024310 (packedPaletteRows 13 0xf8807c041d081a8089402b94034412e1817084a82434091a0289012) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3a28b235317548b98a14568b3097a54a9b78207101742542310, exclude, color 0x273960954573a17066415a9057a684a86924556831282042310, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x29696347758a68a735087656349a1085493742354310212512a60,
    color 0x4a70853a2063892534896aa8459796a801698a526531142021340,
    color 0x099467a651329275a8849625836705a91a8417656513274014320,
    color 0x2a6763479604535a87544579a0853679a513a286a910212812340,
    color 0x2161aa7190895346089a7a58630659784849a2365643252042310,
    color 0x1785690a38724879390aa8679709a263893a51276542141031240,
    color 0x08682928a69732563957a47a34849a57083473563410121561920,
    color 0x389754372a605897246785a24699367a21528a395601145021340,
    color 0x0752394883657659387694564491730a83287495a810212412360,
    color 0x241783278971a619852aa869445308679975a6385603152042310,
    color 0x0432195656873374879673659489670536279345a910212582410,
    color 0x726843498052758109564867990a68734a5349685613125024310,
    color 0x74a2163805495678596386a79438956a062394780710212532410,
    color 0x4769762390585a93a0166485709483675385a9475612281041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2816 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 2816] treecertify1168_2816 (by decide +kernel)

private def treecertify1168_3074 (α : Type) (reject color : Nat → α)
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
    color 0x237506243619785a53476831869a3a97685784a99401201512730,
    color 0x5a71056629746359843209a76898374a056359844a21321071520,
    color 0x8752659614037459a890a6374165460a837a63944a12312072510,
    color 0x738a280436a9756374853994a53109754862465a6901212512730,
    color 0x379039a5286976738201894276585973046a65375614241041320,
    color 0x394260a4361268557a298571a893784796a675a47901201514620,
    color 0x95760592483571683614a8274397608a49346a890912102372610,
    color 0x86a1793952285a7732452642a863970648aa86375604191041320,
    color 0x594238565a70a6297a08928a7194760985a36457a912412074510,
    color 0x759923a4369572758668748a64316805493a4865350121201a970,
    color 0x085a317678695375a89a066984326754098546a14012321921530,
    color 0x54589637746359a3843875174a88976401a2a596a601212012930,
    color 0x53a6717604819a63454091834276970458a754689521231082630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3074 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 3074] treecertify1168_3074 (by decide +kernel)

private def treecertify1168_3076 (α : Type) (reject color : Nat → α)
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
    color 0x13743a5896a0793562480863a7820a697726a1496594121021430,
    color 0x5970692346713858578a5449532647a232371a46a210208416750,
    color 0x238836a4a9708a935270916524a07358691a75385614521014320,
    color 0x385a297128a04648791053a25870659a7796413a5641263031420,
    color 0x467025a78926983543268a193579197651365347a310204147620,
    color 0xa5706398a329817432a562a964598631738967a17410502126350,
    color 0x675913aa9334a75278968383756406859185649a5602121021430,
    color 0x7230425369593186438a67a58966a145242968719810507172430,
    color 0x3a317a99574867852424064976a65a7988a963275602151021340,
    color 0xa7302546593144578984a39a4673856a928957a16710202132540,
    color 0x8732a2984093662a480769a579890a73838697a45614121041320,
    color 0x2426a7959073864a8708951785a80459aa5968425631312012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3076 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 3076] treecertify1168_3076 (by decide +kernel)

private def treecertify1168_3080 (α : Type) (reject color : Nat → α)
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
    color 0x95a30572488364989606a27854172a059a7469256512313017480,
    color 0x06716383599077253a8a494569487a360a3749825821612024310,
    color 0x28a81a36176397629a957146554798a3639a45826001402524310,
    share 0x62850379433576b739b8b7944ba06a4592359a42a912101421670 (packedPaletteRows 0 0x0),
    color 0x64531a878984256a2869270597a765948195a4765603131021430,
    color 0x461258738979a06147a365a98879a546192684175603232012430,
    color 0x7682059a47561839a407384a93587906493456a18912621017520,
    color 0x487387aa433057a861604529a02a5683793256785615124024310,
    color 0x54890136738543a45804a6a762674509885976a16912321021530,
    color 0x6787aa693980794368206a4565a09427887523490512151421360,
    color 0x2409885a07639a382578a696262a7389039761525614145021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3080 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 3080] treecertify1168_3080 (by decide +kernel)

private def treecertify1168_3104 (α : Type) (reject color : Nat → α)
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
    color 0x23887404375a6569743aa6954107658499a842766901212512830,
    color 0x048763a553427938890724756765380a4a13798565126a1041320,
    color 0x65409a27364876937425168657290482357983a4a712801351960,
    color 0x974273843682a05a5665a938796547938168354759012120174a0,
    color 0xa450691798548763642837683607a395183175299a12402321540,
    color 0x64a2670a2854839364978795a1908675a9827a657501412312640,
    share 0x59a3b68a6384787a74951847345708693693b25ab701212052610 (packedPaletteRows 0 0x0),
    color 0x47a085965371434a906585639268450976495781a712321026430,
    color 0x3a9586350a678769480a2576480a375469487a355612121041320,
    color 0x528634379a046a45649389475169053783279a857501212812a40]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3104 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 3104] treecertify1168_3104 (by decide +kernel)

private def treecertify1168_3136 (α : Type) (reject color : Nat → α)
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
    color 0x0a7383a28a568957712a2475695a0734849836755612641041320,
    color 0xa755268869413982673904234a764795a38543670710121345620,
    color 0x3a892677a9086295631047854a270598667945385641251014320,
    color 0x35702194a6a389483586a7645785634a9237a8656910212472310,
    color 0x3836a27986785129a395257464750396aa9645315601421014320,
    color 0x3682a1746384a75305867489653608947925a634a710212452310,
    color 0xa82281054966597a7a48935720786453934765815910231431620,
    color 0x2486567907582763509496824745038963597468a913121081320,
    color 0x46a29874059a98541802257367058346a94a67835631671013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3136 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 3136] treecertify1168_3136 (by decide +kernel)

private def treecertify1168_3328 (α : Type) (reject color : Nat → α)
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
    color 0xa783a943268518396242915978a6731895a654370510504174620,
    color 0x93701a58806537325a62894987aa96780285a6975614142021340,
    color 0x8a9957382a7315623a48716456431a879324789a0710502124350,
    color 0x87812a59296036425a97425873745689a91736585603141041320,
    color 0x5a8244738345a653368764a71057186499286a717a10202162530,
    color 0x17539234976a18329a064276507658394693a8175684521014320,
    color 0x32aa4689a1442879637a549620648571978695319710203136820,
    color 0x87614848a06a539209a7379829045a768637a4915621231031420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3328 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 3328] treecertify1168_3328 (by decide +kernel)

private def treecertify1168_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6146 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 6146] treecertify1168_6146 (by decide +kernel)

private def treecertify1168_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x364a8349a87018591253a607457914204a7824a8635759126026310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6148 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 6148] treecertify1168_6148 (by decide +kernel)

private def treecertify1168_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x53a5290848634a718a74676196459083765a6293a85071202152340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6152 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 6152] treecertify1168_6152 (by decide +kernel)

private def treecertify1168_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3867a1257a24279885a4362246859340567819587345601a1041320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6160 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 6160] treecertify1168_6160 (by decide +kernel)

private def treecertify1168_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa07528795433754a4639657893a64360915862941830a1202162470 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6176 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 6176] treecertify1168_6176 (by decide +kernel)

private def treecertify1168_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x39a8712393569a6284a84572576447a083961a56879560121041320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6208 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 6208] treecertify1168_6208 (by decide +kernel)

private def treecertify1168_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x487a05986537649654a347127649620158798935216a01203132540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6272 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 6272] treecertify1168_6272 (by decide +kernel)

private def treecertify1168_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5a817543a329867846324a5a9645173650a996231a8650172021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6400 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 6400] treecertify1168_6400 (by decide +kernel)

private def treecertify1168_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x37845343895a07a927608952a4786091a2877289a36561145021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6656 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 6656] treecertify1168_6656 (by decide +kernel)

private def treecertify1168_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa903673a5975282698a80974275674a86035584613a651241041320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_7168 : Classical.choose (branch_form_goal 0 3 [524, 592, 1168, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1168, 7168] treecertify1168_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168 : Classical.choose (branch_form_goal 0 4 [524, 592, 1168]) := by
  apply from_cover_form_goal 0 3 [524, 592, 1168] [2066, 2068, 2084, 2096, 2114, 2116, 2120, 2180, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3074, 3076, 3080, 3104, 3136, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [38, 54, 54, 78, 78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 592, 1168] [2066, 2068, 2084, 2096, 2114, 2116, 2120, 2180, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3074, 3076, 3080, 3104, 3136, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2066])).mp certify1168_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2068])).mp certify1168_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2084])).mp certify1168_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2096])).mp certify1168_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2114])).mp certify1168_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2116])).mp certify1168_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2120])).mp certify1168_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2180])).mp certify1168_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2240])).mp certify1168_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2306])).mp certify1168_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2308])).mp certify1168_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2312])).mp certify1168_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2320])).mp certify1168_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2336])).mp certify1168_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2368])).mp certify1168_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2562])).mp certify1168_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2592])).mp certify1168_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2688])).mp certify1168_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 2816])).mp certify1168_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 3074])).mp certify1168_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 3076])).mp certify1168_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 3080])).mp certify1168_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 3104])).mp certify1168_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 3136])).mp certify1168_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 3328])).mp certify1168_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 6146])).mp certify1168_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 6148])).mp certify1168_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 6152])).mp certify1168_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 6160])).mp certify1168_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 6176])).mp certify1168_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 6208])).mp certify1168_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 6272])).mp certify1168_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 6400])).mp certify1168_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 6656])).mp certify1168_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1168, 7168])).mp certify1168_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 592] [1096, 1168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 1096])).mp certify1096 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 1168])).mp certify1168 ht
