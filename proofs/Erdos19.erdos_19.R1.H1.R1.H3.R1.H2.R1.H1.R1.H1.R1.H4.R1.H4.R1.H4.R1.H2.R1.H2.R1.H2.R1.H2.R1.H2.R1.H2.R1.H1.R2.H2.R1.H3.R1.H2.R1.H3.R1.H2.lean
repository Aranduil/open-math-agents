import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1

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
    reject 13,
    shareMany (0x815230a69b79b742873a45290656470869b37b5864132a1015320, (packedPaletteRows 18 0x2340118809c20460206841541049101c10aa0609024780a5340256016940a4905242292092824)) [(0x3150784a978b206a9329043a7b46529ba58ab2695014351614230, (packedPaletteRows 16 0x3c405e1022a00342089805480a2281112088844440a6120d03068123ac01d4416904)), (0x302b4261a15473ab78958706928a579b0649437b6013621541320, (packedPaletteRows 17 0x78208c04550826805721099011442160a0b030a8122c052d840cb0045104250212090844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0173584629a3072895497358669a89a0a247956214561014230, exclude, exclude, exclude, color 0x0837b26a972a8645233a406b8a5b80b54b85656112436041230, exclude, color 0x41973729952a3627a862895a85806594354a756013461041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36152740a9b056493781893472a89b58627981468607231421530, (packedPaletteRows 13 0x780859102c809e211710418485c11120494c20a60152c011210a842)) [(0x9231874a0a205641578b89347a3b96589579a2418a07132412530, (packedPaletteRows 18 0x2710138402a085c8416405711078845c242e0a1703048125c048d840cc0265103280992808908)), (0x47b59834aba05692647691287b27b3981163b54aa805126013520, (packedPaletteRows 16 0x4c4026020700515007a0144c01644011408890444222204d09026101ac0254046908))] [exclude, reject 21, exclude, reject 63, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b420b5aa749437889a243b7b9178a2879ab565102513032140, reject 0, exclude, reject 58, color 0x2b75aa42193503ba654579a6178b637268b7381101324064250, exclude, exclude, exclude, reject 22, exclude, exclude, exclude, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38045149827506a74b2a7699b22b856a2b845a910a316562130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0936438ba274a7b684192b0a537598697a2415b85615132012430, (packedPaletteRows 14 0x308134209a0134841a40471084822434025421094084841240a51216842)) [(0x0743218b9254a5697a895a260b973a087b3857945613214043120, (packedPaletteRows 16 0xbc010d401a840d22039085c809a240310288485c10a20616d0085804242251214842))] [exclude, reject 57, exclude, reject 21, reject 21, color 0x36819b3a255604a58798a43a4506759a564818b214132012630, reject 21, color 0x35414987a820a97a27a160398b5306756951487212654014230, exclude, exclude, reject 21, reject 21, reject 21, reject 0, reject 0, reject 58, exclude, exclude, reject 58, exclude, reject 21, reject 21, reject 21, color 0x5914742ab380b7ab88534791a9a79b297851a36028425015240, reject 21, reject 21, exclude, exclude, exclude, color 0x094391857a0358648763ab9a756750126784556212319042130, reject 21, reject 21, reject 21, reject 21, exclude, exclude, exclude, exclude, reject 21, reject 21, exclude, reject 21],
    reject 57,
    reject 57,
    shareSome 0x2851703944aa631725b4a375986987b9698462515602385014230 (packedPaletteRows 15 0x5e042e821721099015450022217090b8285410ae061701216105b00ad440ea02) [color 0x389971a344b86521b04b759ab6793a24ba59856105132024310, reject 21, reject 21, color 0xb87234389a057426a147368a8b371961ba27556026145013240, reject 21, exclude, color 0x149b832792ab3782507a31b65479a8281a67556405381014230, exclude, reject 63, exclude, reject 21, exclude, reject 21, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 21, reject 21, reject 21, exclude, reject 21, exclude, exclude, exclude, reject 63, reject 63, reject 21, exclude, reject 21, reject 21, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 57,
    shareMany (0x36a8012975b9a78415403879a7b2508ab948635a0613124543210, (packedPaletteRows 17 0x178403c0435401a840d410990124142e084502426805b082d8056a20b50112482d2104902)) [(0x4b2931b0653857a48368042b27a807a65a5128b70613641521340, (packedPaletteRows 21 0x13a004c043d082a805330079104c8426404704268094b40098412c02b58052880d405294094904a42252092902))] [reject 21, reject 21, exclude, reject 21, reject 21, exclude, exclude, exclude, reject 57, reject 57, reject 57, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 22, reject 22, color 0x31294096587a4ab35a67b529b5108978a13b40621342a541320, color 0x4b2353186806273b9849579b9a736218795b656015471021340, reject 22, reject 22, exclude, exclude, exclude, exclude, reject 57, reject 57, reject 57, reject 57, exclude, exclude, exclude, reject 57, reject 57, exclude, exclude, reject 57],
    reject 21,
    reject 21,
    reject 21,
    shareSome 0x405718955839a17a83983a52b672a6497a2391866301260420154 (packedPaletteRows 11 0x5e0202804f2028884444126120704456105b00ad4404a02) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 21, reject 21, exclude, color 0x8a3534891629ba5919ab2295467085546b2a77b102143063410, reject 63, reject 63, exclude, reject 21, reject 21, reject 21, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 21,
    reject 21,
    shareMany (0x623548968b7a035842b057149617b093b7a9a752a211632051340, (packedPaletteRows 11 0x26401b100d8044a805d042e4209140488444242e0617012)) [(0x2a003529b3168485619a3b650279b64079886a545b11423843120, (packedPaletteRows 12 0x2c04550826820922078841c40a6121305098093b401d840ec10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x57094b26a08637513a0794298107684545a78a4211253981620, color 0xa9450a6b62179385268ba39013480598644658b122531014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x05b32347a9160b179589657a65a74856047659819822341012430 (packedPaletteRows 12 0xac4045040e441712028841440a21211030b8125b40058414c02) [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, color 0x074865a4609158368517a25983756037b5284b9122134042310, reject 22, exclude, reject 58, color 0x4395812a7038ba1047695ba9803b9a7985a6256215136042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    reject 63,
    reject 21,
    reject 21,
    reject 21,
    reject 21,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x49678524540a92358772a1083698aa06819653743617123014520,
    color 0x6719a3844a84928965713506a4956261832a87595605123013240,
    share 0xa0ba37945b0468916a63b017955760ab2423987a9514213723410 (packedPaletteRows 0 0x0),
    color 0x58423106a68959573a452978679734016146a7232a02318984150,
    reject 57,
    reject 57,
    reject 21,
    reject 21,
    color 0x7824a7936103948582593671a59468570179268a5a02341612430,
    reject 21]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_1156 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 1156]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 1156] treecertify1096_1156 (by decide +kernel)

private def treecertify1096_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x07887136a212a9643283a40769b9a9b607846a785612431041230, (packedPaletteRows 13 0x171089842141095900ac2055802a8815280a92034842a21150888824)) [(0x293a94726a7308158630a86472789843a79b47a95615251014320, (packedPaletteRows 23 0x16201a9003420ba0124c02a4417202088824422e204d084382104052d9016c20b5804a88012816920b4845a21010896824)), (0x915820753a27822387bb43a706564a05b4847b866416341015230, (packedPaletteRows 17 0x13c009d004e402710138409c104e02270083420ba085c241e0885024a6401a481d2116844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x634b35879a8013765958046a96805437719b525122721018360, exclude, exclude, color 0x5177320b825b9a9823b84a79a538b7494398a6401a241015320, exclude, exclude, exclude, exclude, exclude, color 0x0a623848a917021a67893a4456795860947a254312361019230, color 0x218b5a9896337b2697625a45644039aba43b664015241015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a7945386a9056481b723a1b797bab78a32879468604213023410, (packedPaletteRows 19 0x4e8007010d480aa012cc00a420114058902c4416210b10268425c110a0612c8025015a4225204a842)) [(0x3a16a8405b905729456b3914681899a8b726b34a4605213823510, (packedPaletteRows 22 0xf100f802aa105d041e804522079015c442220570509822140c0a048f01276400b0811600ea2025013a5011210a842))] [exclude, exclude, exclude, color 0x2b6640a498905873517b2a9156758a3825746a7134312032410, exclude, exclude, exclude, exclude, color 0x87b0159674347a9628053498753695612539646120214825170, exclude, exclude, reject 0, exclude, exclude, color 0xb946127a45b063265902947587655671a53b6a9130324734120, exclude, exclude, exclude, color 0x5697108945361271467a598ab786a99386a7242102425035610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x298893476a44707a48a0326719b5a09a8136a9855615253013420, (packedPaletteRows 22 0xb2005880bc043d08068043202b884342112088904286405b042d8056b00b5085a80ad281691044815a242d0a0e842)) [(0x2981634767b0abb258753028498ba5476437861aa010523456120, (packedPaletteRows 15 0x4f000b010d4809a010cc02e440714038903c0c256012a0294a02242252046842)), (0x0b3251a3328490a98778495ba36789580841a9725612514042130, (packedPaletteRows 16 0xbe0055081e8217402790834421e1213084780a5ac0154056940a4845a40ad1216842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x6177049a83625b4374293a89ab54762586147ab010312526130, exclude, exclude, color 0x75128b583694838b70a263b74a56456867a2560120317425130, exclude, color 0xa4310742656588b75279804b4654767825b410b310132612530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0179324b6857a646a73a4078b5a82a059a9275165613421013240, (packedPaletteRows 17 0x1780899804c880a240709068423c1122048701286404b00ad6006a0294815a212d0892842)) [(0x0847217ba929b8476a3980b4b392a70b668b327a5613614043210, (packedPaletteRows 19 0x452022840f210188434408e120504498211409159008c0255802a8095280a90854812a2115088a842)), (0x298a410863b059ba9774539b87b4a8750396b5485612123043210, (packedPaletteRows 15 0x16009e820740219803c842a404d090684224091e0246c80b5015a42291094844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x412b59027863b3964796b6972a57b887b356256013541012340, exclude, exclude, exclude, exclude, color 0x348b4a112b058937ba679a75706ba4896a34b56219132042310, exclude, color 0x0177589329a9546683570a3149872a846275956213416043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x549109a3846066317232b8475a785265791a26b9b710324514630, (packedPaletteRows 17 0xb8208a402500a6601520298a03c420e121108408284b202d8214b00b5100284212116884)) [(0x2a51430b78b065a87447389a516b78357b097386b61242a013240, (packedPaletteRows 14 0xb041340259104c8096240710848484411259012c2095105248252206884))] [exclude, color 0xa9775139250534a82430867b8a89a7525146960120431241530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x841b9582380454736905736b27b267a518654a61203142b8130, exclude, color 0x518730b8970624567768b51ba93657806b5899b412421013240, exclude, exclude, exclude, color 0xa19440a73805827537489615b99847a02a975b5312321014230, exclude, exclude, exclude, color 0x5a684399b50672941470356a683047582735989112421073260, color 0x05783a969a567a516748509ab74287639832a84210421613250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43978b39a7625617240a26847995689a512a57635601413023140, (packedPaletteRows 20 0x4d005e400e9017300b8a05c48022217108b88144211a0496c80b6105b04258050a20a5084280a92216890)) [(0x298b904385a371728643759b6a6b8a75871ba5925601512024130, (packedPaletteRows 20 0x9a404d08128217300b91024841e404111048482405120254c803608430091600ea20a5012242112046890))] [exclude, exclude, exclude, exclude, color 0x827ba573b99b46909b34587a68748a138467264103412023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x43a867055b289281331b4a6a792875184a2b765016534014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x637b478a240589b2150a32976356953b49b3828110264534160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35a7421882614a78b96195b248a065847b54a6289b03732076310, (packedPaletteRows 17 0x78203c012d082e804d21079015c40ae0855030a8121320258042b0055010a48052112884)) [(0x1644370b89b29a289332a8565640845b9ba9528495b1312064130, (packedPaletteRows 22 0x1f20038201c0155081a804f30078a03c481e220b10878811c24020895024080a3b201d840ec0275103a80a9204e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x238b551846a78729b493a517a9983b934a21806100524134250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79b543664a5aa473671b9819067854a234895b9102723053210, exclude, exclude, color 0x377408a5b3491a48217a592ba1487b89a547365205123013420, exclude, color 0x720a4594a1398168763529385168742658a4968100632425130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92a53649460751b572304a158675ab697a2768198610324134250, (packedPaletteRows 16 0x9e004e1027010d108b82254108e0607014380943080d4400a1035013a502d2408902)) [(0x54b14a06b508b2387586359a719a8796b32981646912123034250, (packedPaletteRows 20 0x5c202e02129015300a8a054482a2051090082804110e0851014b61033041d8048b00751002441d210e902)), (0x2570614546a8b358a29348750b7a9867ab9238716010324134250, (packedPaletteRows 22 0x2f0053410ba014c842e404314018900c42261213050a8214c0c0e0493014960132c019440ca1065015a50292108902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x057b498837a0a24758a9b5195a48b0238a1b416312123043250, exclude, exclude, exclude, exclude, color 0x0629485b575647227861309839a8545638b4a9b110127473520, exclude, exclude, exclude, color 0x4620a859765773431276a088a15894735824909120316432510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x735b064a460a1239688a9574587125876a9852639610423135240, (packedPaletteRows 18 0x1f800fa007c0115082e601722089085c809a210105018125b082d8048b00b4a05a482d2112902)) [(0x2a77a5484660a3826b98027ab57165873834b6150b10324135620, (packedPaletteRows 23 0x16022a9013410aa012cc00e441321079014c44260a1303018124c05260252c2076014ac0254406a0244a02248252112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3572487b80128a235a4068779446731b5b67360120658134520, exclude, exclude, color 0x498237a56705a5803928b3b982b937a9278b565114145032410, color 0x218934546a3576173496a69aa0539bb74a69556012527034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26359b71588a4a75893012a97b94378a92447a580610231421530, (packedPaletteRows 12 0x6a4035081a820d402598044502e210f08438185b200d8400a10)) [(0x32ab065a54184473927256910a59a94671889a3b0610623135420, (packedPaletteRows 17 0x17a003c083d0422805730049103c8422404d12078883c2426109304478095b201d840ea20))] [exclude, exclude, color 0x3870a39812955768461b703b5714679847b6506210342521430, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7682945b37057945388120a467a3a981b16983455020316462970, (packedPaletteRows 16 0x7d005e202e900d4201a011480a6240310288481c05219016c2016085b00ad4416a02)) [(0x3b692486870575413b1047296a2a9b875879b5437b10314532810, (packedPaletteRows 12 0x3c025d04228053300991034212a0890c8066103300814204a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x18206743b5087ba8171ba6393587646a73b48a8240312462510, exclude, color 0x4928572957631491083a657a3a7489784956256016312032410, exclude, color 0x078a48a468293754a520968b69102a23165a756113435021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x318896a57a057a4951450367b697148392a763489020312482150, (packedPaletteRows 13 0x7a00bc040d00a2440d120b884540c2a0496c8086105b00ad4412a02)) [(0x124a098b870574783131b56969b5698b483b96477a20312632810, (packedPaletteRows 16 0xbc400e020a9005402a98024882a421520298a02448020a0b024380a23202d804ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4857ab792056815a40673ba1365874237654860120312432510, color 0x853442a2960797802a7565b92158b476a514b97130316b62130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x749a2573860b88a996730ba4ba420947813846726413216023150, (packedPaletteRows 17 0xf8807c04252006804b3008910548096280b11058844c140a049301256402b0425804aa10)) [(0x3742a6497b48083ba09872b4b580983a612865735612617032140, (packedPaletteRows 12 0x3d001e021e84154101a0154442e2115090a8285404919014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0895349a472a4528a9306ab52485a7632a7b556116163023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38167581924a5927204598a674a065847b87a4519a23631061320, (packedPaletteRows 16 0x3c101e00a2841740269012c422e2041044b82154092e0256c8056105b042d4416a10)) [(0x283b93594a5ab918105498a64ab0658476548a937812623063210, (packedPaletteRows 16 0x2c101600868215220b9083480922103090984204112a0486c8076103b009d440ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x673897223a92b01b5a847456a2674989ab436541081a3036210, exclude, exclude, exclude, color 0x38860b9b429a3a0b358975469a50b425748a167112321045230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x67b5037a49159821463986470b278408b91b35429812623013560 (packedPaletteRows 11 0x36202a900f4207a012c882e2047090a8422320298414c10) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x6127965a43488374a831956a75957a242847a40010623531260, exclude, color 0x63439588a4726455896a301ab610458b2a8b449012123513260, exclude, color 0x765027a4b835359460641971b9495028658439a211723031570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38741096b9084b15a77153a895a295760a437859562b213023410, (packedPaletteRows 11 0x1e402b004d480aa01248806210d090b81814091d9008c02)) [(0x028694a1397508a67137b6a9b2847a820a9437285613149023410, (packedPaletteRows 11 0x5e020a8215402698044881a405314048124320298416c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3a57124986055b80b4273249b2a8458b7364a97180317432610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85260343974a6b822795860aa6b908b4114687937b1a123013420, (packedPaletteRows 9 0xbc008c2046020e900b4205a015c0c260488c02)) [(0x2344036a655898946785290a79a908a6115a7863ba17123013420, (packedPaletteRows 10 0xb80058083a40350412404b140582223202d8208c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x563779a068b5a1029b856ab982b79a28965439a310125863710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x761b4a2b0579475119a207688b92038645629b433a35317062510, (packedPaletteRows 12 0x8c043e00a68417220b90824422a109302486402308258210c02)) [(0x19a34734068b468529743b5a5276527908b59246a80131ab62130, (packedPaletteRows 15 0x3e200704038029a40150422804722029085c48122117024880953201d8214c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x26a31a94680545472870a62589b7398a713375648910215473120 (packedPaletteRows 8 0x2c405e02168415220a9015c42121093044) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, color 0x80a374a275069687148967375a1938a56324ab3210312982170, exclude, color 0x53786990b413467406b287568a94b58374589ba210312532160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x36280744a9b097485197835a156a2749089763a25615213023410 (packedPaletteRows 9 0x178404a4035080a4413210b8a05c142e0891042) [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa82814392307646830ba2657b6565a8b473a59485b10217473120 (packedPaletteRows 12 0xac804e202b08158088a403d008a441710818814c24261087014) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07a889643549234b27a915066b75467831367a98b610821531420 (packedPaletteRows 6 0x3400f4202a0854880a220b024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4935826786a072378564201a59569975168574630a10324134720,
    color 0x827a583436294a14973674058294a7a59173596a6501512023140,
    color 0x39089347a567aa2768502716895851934248561a4610432125370,
    color 0x21537a497a490849615a2687165384759a2479636506312032410,
    color 0xa473682425095754952071835a927916a36981748010364132650,
    color 0x6712439a84891356398705a27452a957485a47165601236024130,
    color 0x4a807865934247916597a403a79326781596a2180610825135240,
    color 0x91359a4250783541084a596776a47689319a83426a20312782150,
    color 0x187394620123796aa93405785a8907a26847a6916524631014230,
    color 0x788a647aa5014837035a12796159058a639742685624312032410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_1284 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 1284] treecertify1096_1284 (by decide +kernel)

private def treecertify1096_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x547843012a691869568639420773a06547828795b921231074530, (packedPaletteRows 12 0x5d002e202a9009402389054242a1096d00b6405ac02d2814908)) [(0x39779a0266a514751b3285b30a864065487b4a954521321016930, (packedPaletteRows 16 0x3d0046022aa0134809a104d012e804f2207901545022211510468485c109d9010b00)), (0x5987430121abb96a5b7639420883a065487278944b21231081530, (packedPaletteRows 17 0xba005c402e102690134209a0254881a4217140389034242e0a17044b821340c29900c940))] [exclude, exclude, exclude, exclude, exclude, color 0x730a9831415858049ba529a7394b657424576ba021231721830, exclude, exclude, exclude, exclude, exclude, exclude, color 0x620b538978907a358443a01b98a7a7b54646594112632162530, exclude, exclude, color 0x85a17529a399433451347584b7784106278abb9021123087250, exclude, exclude, exclude, exclude, exclude, color 0x034781139890753626a783b653985460a769456421251021430, exclude, exclude, color 0x944b7389365150b18a34ba55a206547887ab9a8221321014930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4326a07b39b48679a12b694a53a351596b7275a95601124014230, (packedPaletteRows 15 0x1d201a44172106901445002221105088214340219010c207580428821240a908)) [(0x2396a05a78479378216b684a53a39182657459865601124014230, (packedPaletteRows 17 0xf8203a405d0412805721008885c24260a17030b80a5b40119012c20558052882d240a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74a3208978432a389ba684b37693b27992b6756101164014230, exclude, exclude, exclude, color 0x415620375ba928a2363ba8967a798a15768ba5620137b014230, exclude, color 0x43183569679a8298637a40835b8a974a1645656102512024130, color 0x4127a37938b968961a0568973a74957b6845b56201328014230, color 0x482a7348796359816705964725179538635a856201924014320, exclude, color 0x06137498a53508b5842ab96293b569a092a5446123814023510, exclude, exclude, exclude, exclude, color 0x21987a6a498732a90794368a4686291a4865756301327014230, exclude, color 0x2a3b03b98457669815a964b8395a2ab54257a56101324014230, exclude, color 0x362501748b575476489376b57a948625b36946a102213023170, exclude, color 0x4812a867a92892b60794ba3a357b981629ab656301134014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85aa5137041604273ba304289696b065847b46857421231861530, (packedPaletteRows 16 0x8c10460216900b420ba0114882a421520298845c10a5a012c2095802a88252406908)) [(0x4978a63141b7603ba79b392a4858a06584724b85a921231071630, (packedPaletteRows 17 0x98089a404d0126804d300290134482e220d102b8283c1082028ac20551002502d2406908)), (0x367b926344580b15ba80a89673785a8097b927a45421136016230, (packedPaletteRows 18 0x2f40078084a4035008a6003220b90114500a240f1084848541122084302476805b08154416940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03ab65193a89b88b2a5804689721609776ab367132215025380, exclude, exclude, exclude, exclude, exclude, color 0x4b78361a16502352672053489ab45647682b478021371451630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8493306267095178a4675a375ba587604b5a656221341012430, exclude, exclude, color 0x644a56a83022357153196787ba8674a0b784a17012153236450, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa12833b79b6b78785490764593465697428249655401321016230, (packedPaletteRows 13 0x15c00ad004e202b0815820ac040d0822404510208285c112e084ac20)) [(0x213677829570893a296b453678a9585a479498a25601631041230, (packedPaletteRows 17 0x58801a800d202e821721049015c441e210f102b8484421020a17030b80a5b20298408a20))] [exclude, exclude, exclude, exclude, color 0x7423a26994383a9a7b0764b93683b67aa9b7656101124014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x013294b875a892875967b044b8724b989b56264351731015230, color 0x217898a7a9398a2ba6528b456434b96045b6a64051261015320, exclude, exclude, color 0x07823a96799a8326268047aa9283a0794ba7656141136014320, color 0x468918b9a3672b6307b924897b13a8963487956201274041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05394b9a87a39626b1772b06a94187390a4a63476521126014320, (packedPaletteRows 15 0x2d4016900b4205a082d0116804f21099015c502e209710288481b200d8410c04)) [(0x415b70732b939a6384582647095903b8675a62977621451012340, (packedPaletteRows 15 0x2620068415402b91044842a404d12088881421220a07042a6404308298094a20)), (0x46885076394b7923ba192748065703b6a85a5b861621124054320, (packedPaletteRows 13 0x178409a085500a6421510278425c1426060f024980a4b202d8406a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37a1845365248296a7a82076457368158479a96021194015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a598b3990b782512480a79507ba183583b9516321124054320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5783b05949a6088b2b18765aa342a968b53965311412271023970, (packedPaletteRows 12 0x7e002e201b080b8084a403d0802221510808822424121093042)) [(0x0b5a828713a47997563105a484556247038746353912129068710, (packedPaletteRows 16 0xbe0056802ea0174809a1035042e8097402a98054882a40451086828340c29900cc04)), (0x026384a573b8739816740a93546153860a2b4a96a921129015870, (packedPaletteRows 11 0x4d080a804d210390124501220971028821340c2d900ac04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71a8935495bba37b2297ba4848a0b39784554a876401231015320, (packedPaletteRows 13 0xf8081a10148416404710228485c10aa04810146640330819808ca20)) [(0x3174829b795ba28730456b79564953764b88b9566401231015320, (packedPaletteRows 16 0xac100d080a6009220490154480a221110298224410aa0615024080a5320298084a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x315975947824632b68ab7297807396a4ab56764021431015320, color 0x3a459018a8175329974350ab8a09478b42756872215310b4230, exclude, exclude, color 0x5132786b92a3869a8a536079ab6ba52975a9864021731051230, color 0x012789ab93587ab6975b602536507a98ab67964231821051320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8643b191ab7325a66ab875454a05726489546ab201821051230, color 0x034b38a8a71a9127748059397b89274a2b74864521a31015230, color 0x56623592a71971b65267a79a04875639b3a45ab401231014320, exclude, color 0x76932a7aa129a387256944980534967a3489764501241015320, color 0x7382b9b4a18b92284957a49805a3894b3954b64501231015320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08673510b3a687a46954a60714927048a1357a834921295325860, (packedPaletteRows 13 0x17880ba40450826820712038845c242e1093030280a5b40299016c04)) [(0x0563450773228b6989702543843173960a8ba867a921195b15620, (packedPaletteRows 8 0x4a802d0092600720248902441122043024)), (0x7406b92835894a5910795483ab41830a2462647b8a21517b67290, (packedPaletteRows 9 0x78801a0204842e2417110b8820414160486c04))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x41375072a78899b3394ab0882b0ba89547564b9251431017530, color 0x0961752b53884846657a40ba4373091847a8bb9221165017260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x095361463785ab28a390714aa760193b8b796b97212b8081620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b063929a83a17834948b502465a830b95676b850421241516320, (packedPaletteRows 13 0x17c00ac020d081e805321079011c409e0853030a812540529900ec20)) [(0x71063b986a90b583724085b94658a39b546597630421241516320, (packedPaletteRows 16 0x7e003e201f08178207c043e01068417220a8a024420a1215050882254108a0600c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0827215998ba73b8456083934594602b6b59456131628041230, exclude, exclude, color 0x0821165749b375899478356a478917407645856231325041230, exclude, color 0x3146a957498276b3b8275a85703685a4854b656021231041320, color 0x83195476508a4507498a264a2580a496a924679163213023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b229364767a06387595a4b628573ba597a75895641231014320, (packedPaletteRows 11 0x5e802301034209a085500ae4413210b9015440a6120d024)) [(0x0183372bb9678a628754590a63a5926809b97a825641351014230, (packedPaletteRows 13 0x17880ac045d200684134026910248412220909028423c141e0893042))] [color 0x3a8510b39614852b8799b8563b4678945462767021321041230, exclude, color 0x5b2771848a140a9783560479b5025948345b1a4132231095370, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b982832961078712a7564893456765b6745b56041351014230, color 0x0a2839b8939a812b36684250a570a389369ab56441261014320, exclude, color 0x5326a574367047490736985a899086246843589112215023170, color 0x01a372439686287575804a385b28b09647ba256941351014230, exclude, exclude, exclude, color 0x32928a8910ab71a5058749395b70b89a8ab9756441351014230, exclude, exclude, exclude, exclude, color 0x972358a96092759a0a62754456a057393647a56141231041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06a735a6b34180537795483a84926387a40984274921521016250, (packedPaletteRows 11 0x56802f100d4806a083500a6404710838815c242e1093042)) [(0x0318839464a756475a560923b6a974150682657a5a21832021430, (packedPaletteRows 11 0x5e0227009521088905c4222204f0509822540c260495014)), (0x0a541970ba16784759b6250323a7b039564358698521421341720, (packedPaletteRows 8 0x6c204d042a809540299083c210e0853030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x549729a63b106b6526b3a79a97875a317a5b936014324014520, exclude, color 0x0a7868383b17046970943345950473865397869221921415820, exclude, color 0x395a978751049a08754938b427408356a3428b8121521037290, exclude, exclude, color 0x5684076735075324796bab4896ba1450894b2a9121192026570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07581543837043679294a568a42963872a06a278b921591061350, (packedPaletteRows 8 0xac040d401e820b22069011c108a0609024)) [(0x05279518138a436a77a304686438674a052a8627b921951061530, (packedPaletteRows 10 0x12840b4029980148826241311098824c409e1211084)), (0x08972513168443a89a460827348765a40295347ab921951061580, (packedPaletteRows 10 0x1e8085300a9084c808a2105102a8483c211e088d042))] [color 0x579820a4a3698356b376ba964576398ab9a8719021152072850, exclude, exclude, exclude, exclude, color 0x563710a4b87437623b975745965382b42498689021951061270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x031764378635a8a6529b4b4785ba4310278ba49521162012860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b72289b3a30179b3045ba7256430875b49473986451241015320, (packedPaletteRows 9 0x11880ac204608230103420ba0154502a0895042)) [(0xb672192515a393b688702ab446538a4b056a43760401241561320, (packedPaletteRows 16 0x7d004e082f01134208a081d011e4411210a9015440a2120708458282c10a60613024)), (0x0475b912786a27546582460b9a838604597ab6746431231051320, (packedPaletteRows 11 0x4e02069015402b9805480ae2805120b8845c41220847024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31275b5980b943b7a925878a49b38a57a548756021431041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x48265907378a3a8175a247569829639a576a38455601124014320,
    color 0x7433820969468a527530597a3869a528796a87465611124014230,
    color 0x8934612436a104657986804779a3027984558a93a721521051360,
    color 0x86457328195a9043285073928aa67109a87655647a21342061430,
    color 0x07517a342498876239836495078a6490618928565621135014230,
    color 0x4938560a9384972761587269a281a739685756485601124014320,
    color 0x8427320a8759463a725096387465198726aa659856113a4041230,
    color 0x0344916a2315a3726a8580746798574a03698374a821261051320,
    color 0x8213a76563890a457890543786a987490561a4655612312042130,
    color 0x724a93a89a650618937356487a465287a69874296501321014230,
    color 0x0347587a8354a9278969a8260426910a835a96355611624041320,
    color 0x51347942a262678a253a879698630784a95786a46401531051320,
    color 0x02158794a936455897a638043a883504a7994a684612712023510,
    color 0x215789828a334793aa49657256430a549689653a6401261015320,
    color 0x946507386a97493281687a2504a35102a7856546582113401a930,
    color 0x8345078a2a6a0672519a298619593745180698355641236014320,
    color 0x873a09a745220826364927a597434158970a95675611536014320,
    color 0x095823a9837083215269745a6a914763a90743a95641125014320,
    color 0x84433256a7810765189097865359a76a058245469a21321014230,
    color 0x05483486793139621a7a4905839a57a4056867255621721014230,
    color 0x057924936a3830978a557892a2818a65730368a55641124014320,
    color 0x2945075a846106328546278a6a99683a7503a945a871231014320,
    color 0x8a95203a9179a217879652045640367549a3546a6441231015320,
    color 0x7638299a8a3819724296740545664a57938857345001251416320,
    color 0x297835849a6126631a24350897a797a28568467a5601531014230,
    color 0x8493407667aa983521a065247851893507a758965621124014320,
    color 0x286406138579a8a85a357904579409a3568357467912412023610,
    color 0x485623a979541a97687a546297835608749a34786401231015320,
    color 0x64570a917a08253874a356918927326a590356479612124034710,
    color 0x9664593511a4890512483976436783a62455a326a201801783097,
    color 0x170293285837953a67695402a9860a43978347a55641261014320,
    color 0x8208a92966029751379645a2a5713857960375685641134014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2066 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2066] treecertify1096_2066 (by decide +kernel)

private def treecertify1096_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x31429780a65805b29639542761579834a754a86ba610231714320, (packedPaletteRows 17 0x178206a405d082e440f12078814c241a109305088224409260256d00464052c0212410908)) [(0x3a89467934b505b2168137496579b8b2379275a85610421013240, (packedPaletteRows 21 0x15c003c0435402a9015420aa0855010a8057220990104501a210d104688144212208970305640130811440e920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b41380936a05a76b31ab65796682571526738a4103247142b0, exclude, exclude, exclude, color 0x7839340b15b059851649763a67561872496856b210234724130, exclude, color 0x2348506790693127167285a8a9583a76a798479410231514320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43b68043971b358295a782b563a9815689426789561024b021430, (packedPaletteRows 12 0xac041d201e820d22008a03c441e0a1704278183b202d840aa20)) [(0x21378ba49a504737468692318aa968694a248a675610231021430, (packedPaletteRows 12 0xba805cc0022817120b8885c422e208d09088422b201d840aa20)), (0x43862073931b98876a57516839a591947622497a5610248021430, (packedPaletteRows 15 0x5e101304158083a103c841a4041140a8845c142e0897042280953202d840ea20))] [exclude, exclude, exclude, reject 0, color 0xa2437984697807352606b3459725905b4b86756118316024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9b4337a783058148b95a92b37a7b814975564ba210412052130, color 0x2967a4583505374639381769298687654298556110742021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x962384a28b9065541a81540679b249a867a89642a513315032810, (packedPaletteRows 11 0x6101f004f40239101c809e2045084082213201d840ea20)) [(0x43a65b74a75028936ba127986428b39727b8269a561043a021340, (packedPaletteRows 15 0x26202704134201a081d00a6440321008a05c440612110241809430095440aa02)), (0x27413035391679a89244b97825b82a5b395ab8315610847021340, (packedPaletteRows 14 0x2b04058027a403d081e805522008a034141a088d042a8182b00a14416a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x285370248b067541a8b984a529a786a13b54779130215463120, exclude, color 0x92356577a604874938a05726476958a89b43685121123036420, exclude, exclude, exclude, exclude, color 0x4a697529058781341850469682a67537589429a213314032710, exclude, color 0x4265a7493b0938b93615894272865278125b656310679021340, exclude, exclude, exclude, color 0x0b745426876a5134176053b9347b06635ab425621aa12032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x283790a8459b7594631a9782167a6489758723a46410213023510, (packedPaletteRows 14 0x2f08114205a012c80822807090a8425c142e0897042a8121b202d8052a02)) [(0x5184a658b9670424739607a59ba0374868672954a412215023810, (packedPaletteRows 14 0x17100f840ba400d040e420d140388834420e1217084380943201d8046a02)), (0x28359078374b5a9b271a398416445b89aa8976426410213023510, (packedPaletteRows 14 0x2f08158028a10550096600b220590104501e0a17042781853200d8056a02))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06127565673984a57380a6bb84a478013845284125213037160, color 0x51327644659057a934589a68929764a82693764012713032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2473495896057a5b1b9a562b836b8967a2b435631021a023410, exclude, exclude, exclude, color 0x63a48b98489792910a3761568a7604274936850012213623410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x512342687ab6b746a0754298465a5b6818ba71569803312032140, (packedPaletteRows 15 0xf0017100b8208a011c880e4045102784254112e0612c8096101300a54412a02)) [(0x4a713095658b7916836871928262b436598423755610549023410, (packedPaletteRows 16 0xae0026082aa015480aa101d040a809540279105c140a089704278123b20294414a02)), (0x23543ab89866142750862759ba77a348687416a35601125013420, (packedPaletteRows 13 0x138802c041d201e8089300a890544426108f04456402b00ad4412a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa02639404572578a65249895397681478a65358110324136720, exclude, color 0x359863b9467217540497b56456a79b6b14983a7102213023150, color 0x38152087690284979375a8154798a6a754392b9140213a23410, exclude, exclude, exclude, color 0x3618029853a927468b79529774596b479531656140523013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2739640aba807549278398246186914798a5b34aa810123613720, (packedPaletteRows 13 0x178802c043d20168049220689034411a2047090b8422c048d900ac20)) [(0xa3284789b3a05628b4515326799ba64398176b485610125013420, (packedPaletteRows 10 0x132015840ac104e020e8041140b8485c211a048ed00)), (0x9835042667945aa874516738927b92b8a713a78bb210123013a90, (packedPaletteRows 11 0x3620270415220590804501a10890504822241091a006c80))] [exclude, exclude, exclude, reject 0, exclude, color 0x729302568b4a4336b484b2948a5396b89b86565110152012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x247b038a383965869a82a9b04409568391b2565161542021340, color 0x623551638710b7964297648ab94b89718439b97012823043160, exclude, exclude, exclude, exclude, color 0x723263a808995a3b19ba6486458539a6ab86556410152012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2460b5975359a4b63972a65927b6497a16753488710123013420, (packedPaletteRows 10 0x2b8015808ac01150802281708458220c04a1a006c80)) [(0x3b27640a8930752485942b6a4891a7486a6793419b10123613720, (packedPaletteRows 15 0x5600aea011480ba102d042e80974025908344216121504258182c0495900ac02)), (0xa2490768b535897843972a6562545a87616753488910123013420, (packedPaletteRows 15 0x57002f1015840ac045600ae9005420990104502e120908418095b400d9016c02))] [exclude, exclude, exclude, reject 0, color 0x7238428738a056b5a913b7269a4968917ab485614012b013420, exclude, exclude, exclude, color 0x517606258a69779a87354a384319a6325491698210432045170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6248a3385057176454072968b2857468a7a856439b01123a13520, (packedPaletteRows 12 0x3c4036020a8403220a8a054442a210909008222320258412c02)) [(0x9235307280576b5181b724638a9b4568aa17b6484840132612530, (packedPaletteRows 15 0x4f001f10138406c104e008a804b20238845c412a204f084b8225410aa024ec02)), (0x3a59204ab06569358b26387a8b976458b528a7411810132762530, (packedPaletteRows 14 0x131007808aa8025202a809321099015c4412120f084b8283c092e0248c20))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x231a54367b0645674a892947583749b59246387190216023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x451a086225473ab239797b53146b3384a918394aa9102850158b0, (packedPaletteRows 11 0x26801f0809808ba104d04022817120284814211e088f042)) [(0x25760368b741848a39547a289195aa87934349a66910251017350, (packedPaletteRows 10 0xb40058802c105d20168215404390104502e1215084)), (0xb527036835479a863b71765849a4948193a9348b6810215025370, (packedPaletteRows 11 0x16802f2017880bc2056020a440521029010450060609024))] [reject 0, exclude, exclude, exclude, exclude, color 0x562784561b437a83498317696b3708454835979012291021460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x64b413a0396075798237986ba875b4782827364a9b10216823410, (packedPaletteRows 10 0x2b01094805a025cc00a421720218880c420e108b024)) [(0x27531604356075b28a389b6748a9b7a8589573426410216923510, (packedPaletteRows 14 0x1e90154108a015c882a421712018880c420e10950509822540c260495012)), (0x3b9764a05980854b989a13621a7243a76a63284b7b10218623410, (packedPaletteRows 13 0x7a005c401e022ea00b480ba02248826404d10858482c212a0851030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x053864947983ba65932085b7b32b860998b6a65114215024130, color 0x8462490758076978239145613579825963748a6310214523710, exclude, exclude, exclude, color 0x85723762687645438275914aa41568356a8419a010213043620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65ab0249498ab3a4812875362a58b164534856b97510623031420, (packedPaletteRows 11 0x36802708074021908548082281712088424c112e0603012)) [(0x2a6349608085374827241569b6a59867a1a857439510321731820, (packedPaletteRows 10 0x132005808aa082d011a440d202488424411e1207024)), (0x20a389a44b70749b2129758a58b3756489b671a36a10321831420, (packedPaletteRows 6 0xb0111102b8285c11260847024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa2b724940657ba569357259a367a899376b4a65110321031b20, exclude, exclude, exclude, exclude, exclude, color 0x436842076b95231749b5883a5b2786659b1429b710231051630, exclude, exclude, exclude, color 0x59301546247b89a6b259378a378462b9426a886120315035410, color 0x78239a09794a6b1b4a6285a84968b3386b1a965210431041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79824968506754a68284135715ab459823a75649a930217023610, (packedPaletteRows 13 0xf8801c0435202684174043901045012211710468425c112e0485012)) [(0xab56682450751b94748b196385a31478671639429820312032750, (packedPaletteRows 14 0x2b4015880ac2056082b00574804a085d011e804b22059083c8082280d108))] [reject 0, exclude, color 0x43a781618056a467b2578b8a263b78735894656120134042310, color 0x76a3493870589a1354809679a70865724968ab5121324014230, exclude, color 0x2437089875b6b192967b8a967b9364816b49356130241013420, exclude, color 0x8543654671aa52b9794039a2038591398a15627102426136540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x429510389867a25847a73a698597267593a584716510143013420,
    color 0x2783407289a3a9434a569a784695a387681576326510152012340,
    shareMany (0x40b917682279505217a8a5416968b351876a789ba910234654720, (packedPaletteRows 8 0x4e0026200e8097220b8841c410a1217084)) [(0x9623641ab5a805b89a22b409658b90486714596aa513325034120, (packedPaletteRows 17 0xfc007d003e401f100f8207c043d401e900d4207a083cc00e440f21078903c4412210f090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x9527a30744695618652236a874a79485963815498401123013520,
    color 0x469270273a385898a1636a927158596743a19468561024a013420,
    color 0x59867203897065845163a2487943a298712697457aa1135012630,
    color 0x2766901a8454379831587652a5484269737259845a10123036910,
    color 0x034593944a1a6827a8582a790378a980746276956511532021430,
    color 0x827162a54395066458930948727a8658a958a346a901123413520,
    color 0x237586a49a5098716a341976584a4987283975a26510236024310,
    color 0xa241527379650696a853487247839a584835a9466801126013520,
    color 0x0397538654aa79a6281a09676179456082879a534612213023510,
    color 0x17843215695aa54733a69718546827a592698a759700321086230,
    color 0x63a5042683441a79845217359a529a57981798549810723013620,
    color 0x128409a78a3a76726547265a935453781659a8415630126013420,
    color 0x52960345a7894aa764372968829658479316475a7810123013520,
    color 0x325420a69506674a803948728a946738998763457911125853620,
    color 0x4663025898a719278a4832a5613565473a6a7359a910241013420,
    color 0x06278134738a8914986915a6075a7096a39765486542213023410,
    color 0x074883a6756a4919872a730562594085a3a514795621123013420,
    color 0x732839a74686055a409413789185409868a79645a412213023610,
    color 0x380a5149965074536268347a96a49758287a5241a210321781530,
    color 0x275349764057a95461a8526361a461a8738162479a80312032450,
    color 0x295762709a50484368a7a1483285938576146375a810124315620,
    color 0xa40628696293a057824937158a54178568371a967910243531420,
    color 0x362308465a779a573a9528144298a735697185366510841012340,
    color 0x691793722a36a285432a587985a45078674a98565601143013420,
    color 0x0843269558407549a9a814565a8324678621a793a910321631250,
    color 0x9a494037806768275831945aa5817658951683477420123513620,
    color 0x23084a8a7a9667892768392a92549768134a69715610143013420,
    color 0x1460a9a3897581674093756235243870579453a1562a126013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2068 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2068] treecertify1096_2068 (by decide +kernel)

private def treecertify1096_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x84b1775802933b563a06943a78b32a54b029a8616021156214530, (packedPaletteRows 16 0x4e00462023010f5004a40050412805320278903c421e208f102a8225b0411420c890)) [(0x428b635041379a7936073a94828a1547806a57816021652124530, (packedPaletteRows 16 0xbd0026022a8057300b91004842e404714038844c112da016c80b6084a442d2116890)), (0x85b1745802a33aa63206a4397873b947b02b78616021156214530, (packedPaletteRows 20 0x4c80462023010b4200a082d01168055220b901244226208910298225c04a5a016c109580228425210c890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x40950386286ab956434702665bab1985238a997112243153840, exclude, color 0x3209469577a614a3b54a3b2164570486b96a1ab021352126930, color 0x5174a7830469a68158309426aa6259012a367b0312458213540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6394a27487265bb876129385a390754869851a748b01132014730, (packedPaletteRows 14 0x13400d8086c011d082e4405140289004410a2053042b818234025900ac02)) [(0x230a678195974089ba6802a4ba406548714a86799b31213436120, (packedPaletteRows 14 0xb400f9002c402d200e840740279803c481e210b09076402b00954050908)), (0x4a87b2798b65963b9412a37553a0754868a41b296901132017830, (packedPaletteRows 16 0x4d0016401301154803a1055011e404512008825c242e109304456402a809d210e902))] [exclude, exclude, exclude, color 0x2395619b640a792784a251a4057486864a971b4831213036920, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6384571a82774542b9863ba8065487a45b6311b201213036520, exclude, exclude, exclude, color 0x290a871278569384b452a49a5604871539478a4031213735120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x086b775239b2805328671a3b34949b3a0135a678a921156016520, (packedPaletteRows 12 0xbd00452012809720278903c4212208908448222405294048908)) [(0x096688514a347334972530b854978b9041372689b912251021750, (packedPaletteRows 13 0x154806910348422210f08448215340298054b00a5015250292114902)), (0x096174523a338754916b8093b4687a60423869477912125086210, (packedPaletteRows 14 0x2f01134805a104d0112601710838222c0c15a014c02b580528095280a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x016276539978a4982a307748347a06a35617989521215046120, exclude, color 0x043729a56ba879682286057378856a035793a56114241031420, exclude, exclude, color 0x4821573669709a7914786295968752385a42956013134024310, exclude, color 0x03687516a481748283049743654937539271649912251026580, exclude, exclude, exclude, exclude, color 0x05a7b34297419283a7b908136589753a948a5581242b1017420, exclude, color 0x572610646ba87b372350a3490a87b67358a6149821215035b20, exclude, exclude, color 0x531045a8682478394b635b6926895089561ba3a0211432b9840, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa09b073815754038752315469a48985a470942a86b12231a21730, (packedPaletteRows 10 0x2b1015808b9805c882e42132028842441116084ec80)) [(0x0a32760915754bb6533810469a86795840749b827b12231421530, (packedPaletteRows 14 0x2b8015500aa405d082a809540269802c501a209308458215c0c218210a10)), (0x64ab873a1570783b952315469aa4989b4a0927b85912531021730, (packedPaletteRows 14 0x1b800da000c2036021284114044a01148402280f120788244210a0a14c80))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x43928b8056907a193347a8b8a47094a5574b207112231524930, exclude, color 0x058ab3815774b34952315469aab974804b75889912231021730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x534194a5785a0982762394068ab068475978a3616a21123015720, (packedPaletteRows 13 0xb8023a401d0822440914048902440aa0896c80b6082300ad4216a02)) [(0x83a5b49079564a2ba613297804a068475964138ab521123813620, (packedPaletteRows 11 0x3e200e900140449802c88164053042a6403b00ad420ca02)), (0x4358797a59860b2965132b0698a06847576b938ab821123013720, (packedPaletteRows 13 0x9c004d0026101302098023a400c841a281310418095320158056a10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x957340127822094655b7894a83ab7041987b3ba132851043250, exclude, exclude, color 0x528ab14897a0bb95a47901280574867a3154849321123037520, color 0x0275a4833a64084173658241ba6570781695a9511232406a730, color 0x920a868054549419a67b4a5b3576097b952680a112324637210, exclude, exclude, color 0x318a5788797099b764526a156a5b872a49b6846012214025310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9284581a5376797983346825145056487a26b451b601312024930, (packedPaletteRows 16 0x9d004e20270045420aa013c880e420f12088844440820895042a8095320218056a02)) [(0x4355b219a26604b967947b3286a07548613846757a81213035120, (packedPaletteRows 13 0x9808aa401d080a601712008824c242a1093050080a4c04959016a02)), (0xa46846a97955032378321a49b8207548615964789371123016520, (packedPaletteRows 13 0x15a00ac2056022b0049420688404410e1201014380933202d804aa02))] [exclude, exclude, exclude, reject 0, reject 0, color 0x9633a528769a76564a7454b9073a49254179bb4102125013260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x692848b78a7b3941469083b9067485a9716424a231132016730, color 0x24358a3365047a96572ab639845768397695869101192012540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x534b9915275a482a739a286b1680674856a78b518b01213037420, (packedPaletteRows 15 0x16201701074203a0124881e420d20248904c4226208d102a8220405118050a02)) [(0x534b2418275a86a96394287b9ab0764851b8673a7801213034120, (packedPaletteRows 14 0x17400d8105c042e008e8409108488134241a0a15044080a4b0411804ca02)), (0x73b89241a87649ba132a9b4692b067485b6a43785a01123063720, (packedPaletteRows 13 0xfa003a4044c0224405120184854212e084101418092b20158048a02))] [exclude, color 0x9345a19ba7428b61985ba76b065487875a4936b201213035420, exclude, exclude, exclude, reject 0, reject 0, color 0x386a767141394655243ba28a0546787a9824654102123083710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37685a66289a27b439a25ba905748657912a828101132056730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0271369863b78448ba951a2403547a608b78351bb921a93012840, (packedPaletteRows 13 0x54804a101501124407140684854211e0853030980a4c049d900ac10)) [(0x63ba8719196730954bb098254a48a0752865869725212b3036140, (packedPaletteRows 11 0x26020e84074103a01444812210b042b80a5c0491a008c80)), (0x0576364bb31a8928974538096b94176850289ab11921243023740, (packedPaletteRows 14 0x2f10158405a805d2016840b40269101c409e10950507822240c1d9014c10))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x527b6a5a469843592104a3926739b5a74975b69021134017530, exclude, color 0x12943b554660931ba54a3b9ab6804736b82a19a062521314250, exclude, exclude, color 0x6b82318ab7409746a42086b5760652878a7b115321314042a30, exclude, color 0xb4a38861340273a603a2978a5b0672857b61457121254046130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9386a41b256407b9821408537a807548683549ba5b2121303a920, (packedPaletteRows 12 0x9c404e101f0115500ba1034c01a440d202a8825c0c06024cc80)) [(0x04a7a32997b29769a416038585bb58a0734715695621153013420, (packedPaletteRows 16 0x8c042520128087402691054501a2415110a8845440a61097044b80a1b40219010c02)), (0x0a4125368974796578b2058972a9843a738947515631125013420, (packedPaletteRows 16 0xae0006102a900d420aa0855008a2417110b8485c141a0617014b8095b40119016c02))] [exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x39867a542630687a2013549a485604877489a49121273013620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x032b2787a490a675189a365265974a56093516a75641123013420, (packedPaletteRows 11 0x1d202e44172109901144222108f04448215320218216c02)) [(0x734651925469295a837b2604ba606748519874baab81213037120, (packedPaletteRows 14 0x1f100f8083a101d008a440d20258a02c4202208b10288484c2122060ac80)), (0x0a3631958497b45828b4560a876750b89146ba57562121a043120, (packedPaletteRows 16 0xae004d201e808d220b8901c440e2107104388114241e108904428181b200d8206c02))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x893ba219840758b0491734b807548635a19b86a271153039520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54a7197660a274695024a4b9085476165743bba321213035120, exclude, exclude, color 0x834b52790ab59905a38242780859b734a975b56121413043120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31b97495586260a48390a413826580864754ab968b21312025730, (packedPaletteRows 13 0x7a007c803d4016900f300b9105c841e240f10298482410a60613014)) [(0x7284389b9656a0b674107a23b859a086475a67894b12321019630, (packedPaletteRows 10 0xf200f8805c045d080e600712058844c21060a03030)), (0xa2544097b7518374b8837a260135a0864759854b6b12621015430, (packedPaletteRows 8 0xac4056102e901320288485c21260853012))] [reject 0, reject 0, exclude, exclude, color 0xb248973b5ab9a395414a90738a6875468a2656501252101b230, exclude, exclude, exclude, exclude, color 0x723408965393a85a608a671434936705a728956112728041230, exclude, color 0x8463237546a0612b961539779b2087349a518370b5521814260, exclude, color 0x394951a7654263917453b2aab457648067b59ba021312027630, exclude, exclude, exclude, exclude, color 0x0972475a5b48b74693194067a698a70b816a556132523013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4315204ba9b56395a679130b67a075486b3a69748a21123074520, (packedPaletteRows 12 0x4d0026022f004742079080c808a2405108a848542116084f030)) [(0xa29b781ab35450348654382969b07548612854678401312627130, (packedPaletteRows 14 0x1f2015880ac2036022b00574802a103cc00e441320278845c242e108b030)), (0x89b73a4675b509675b2108a94b808547616a87b5a931132018730, (packedPaletteRows 13 0x98089a403508268093402b9081c480a2207108284814140a0605012))] [reject 0, reject 0, exclude, exclude, color 0x89b450b83786725a971245ba244a59157934a49031127013820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x013795487a8025a746a23b7884a6324905374129b921615063180, (packedPaletteRows 11 0x561026a01330098904c421e1089050a8222c1092060b012)) [(0x09b826741570ab298561a7b464845ba9073851293921167058260, (packedPaletteRows 10 0x2f40154204a0254882e404510488482421120891014)), (0x017885b962745842367504a9b4a943b08a39b1824921512073150, (packedPaletteRows 11 0x5e022b0047410aa013c880e420f20288841c241a1093044))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02568a7482397353a980572a9674980678a9b65131512024130, exclude, exclude, exclude, exclude, color 0x0767604482b9335402978847589b46936152ba9121952386170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42799a5b865236588a91720ba7407648518b6594b231132017630, (packedPaletteRows 11 0x268013080b4802a101500a2420f20298904c42022087030)) [(0xa97558b353406b94204197a34ba07648516ab3988921123015620, (packedPaletteRows 13 0xfa00ac404d201a8413404798034881e404b10858815c242e1085030)), (0x9216583a968445b2a2479b0875b086475b764a538431123013620, (packedPaletteRows 15 0x4e802708138089c0155042e804b30019080c809e2101104a8285c10aa0615014))] [reject 0, reject 0, exclude, exclude, color 0x7510456518129483246079a8977645a62794894031632827130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8167253692a4972980a43a6407648594851764a351213075120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x67825819353a906564a4706837a0678a34938572a412214023510,
    color 0x8543a062923607a97872143a6595a675480786494911352012830,
    shareMany (0xb107882ab9687923a4345207a965775464ab9138a90121343b120, (packedPaletteRows 9 0x178803c082e0226900b41059102c80a2240d108)) [(0x7966aa3275ba842345124803964987645845196a350112301a720, (packedPaletteRows 15 0x3e201f00575009a404d082e8211402b9805c882e4217202b8905c442a2117102))] [color 0x28198593145ab47b65670926b728643692458b7103435028310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x2a3487629176a0397a04a18254807548669814738591123036720,
    color 0x342175976450826958903846a7a5360757689a518a21134014230,
    color 0x326450791459848a75046a73692a7860572386595a11123036840,
    color 0x8427395aa690a7562330a64798276980562479856511314024130,
    color 0x2946731585a4a9a597306a8274792296518726595601314042130,
    color 0x03a74746a951804258621893a759856408371a955621623013420,
    color 0x782a9a36369430975804159368505748615679a85421123016720,
    color 0x7415856934790a56263709846a409865aa3827658912213023140,
    color 0x9736845a2610a94232890a4745606748557418368a11253036120,
    color 0x0a893a2573546924a682971a03974570486537a46411123087520,
    color 0x240664127853a9895a938254975570486136974aa501213836120,
    color 0x0957721664839a644a358207a858a056956743811321213095620,
    color 0x29640468a379a392132a87048570764857a513494951123015620,
    color 0x2089047153497a6579489a67033657a3952a2835a511264324160,
    color 0x92571a488352603a49608a39477456475a5197824801312625130,
    color 0x461a689439503598520938478275704867546a91a721123016520,
    color 0x074532578a696064184963a564878a45053a8947a921123013260,
    color 0x73a58649a0256523307128a94975804761867a349421163018520,
    color 0x43892a2659043479a51287367a157648067845a91801213635420,
    color 0x80064937a8654071582a59671337a6754809a2749512231416830,
    color 0x84a890341650a739624925176866754805769a437321123085a20,
    color 0x13469762795540849a981a356580754863a85467a821213037420,
    color 0x465228197950897460387a9215a0764859486571a731213035420,
    color 0x2a45083687693675637a190494a5473a88713245a912521041260,
    color 0x62a94126945058629038a1248a507648518549677431132089630,
    color 0x239561175024492330472a9874a6704855684731a981163085620,
    color 0x28127986535674a5a31782099a45804766735a944901213638520]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2084 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2084] treecertify1096_2084 (by decide +kernel)

private def treecertify1096_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x03493189567547268aa2709585379a43056b746356211b2023410, (packedPaletteRows 15 0x5d00866013220a9084c80ae2055090a8283c092a0250d00464053012d2110904)) [(0xa342086096570545725634a7b8a132786907a1389721145813240, (packedPaletteRows 15 0x56802f01158043a40445022241710858095b40259016c04658032422d2086884)), (0x467503697b85057862209437a9815402698831a59a21143213670, (packedPaletteRows 15 0x1e402f10098086a403500964411202b8485c212da00ec80b6025ac02d2116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x32a19b49a958554874750367b8752a9883769a8021143013240, exclude, exclude, exclude, exclude, color 0x37528ab4873a51ab6413790b48b6a9586473559012261013620, exclude, color 0x412367686b8ba29433576a8b80b239a47a9489a031421018260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2176903873b9a5458b765489b898b2793952367a5601421013240, (packedPaletteRows 9 0x74801a0124882a280111036805320296006908)) [(0x2386307b894a124295b7a486ab385a2797a129835601471013240, (packedPaletteRows 16 0x9c401d200e808d30049105c841a4041110b8485c14220497014b8092a809d2112902)), (0x23a6b04299361b4987b7468aa98783a298712a635601471013240, (packedPaletteRows 16 0x2c404600ae820d22008885c24220857014b8092b4015900ac0255802a8095210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x43b780923a91867a4a846b793a17898769ba35620146b013240, exclude, color 0x03857a4894b80219772495ba9349578027a9865113532024130, color 0x35917548462867a290347a998a8946a27934864201153013250, color 0x01395748298697b26497ab84860a93a87321656321a41013240, exclude, color 0x926758396a7474651a0b831a896357b7835a9ab102512023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b2a076885a495493614861ab4596a56893aba9102213023510, exclude, color 0x241a956859646b80a743bab78ba9567386ba956301143013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0761765234338b548a95207624789407aa386954b921195082310, (packedPaletteRows 13 0x158027a010cc02a404d120688434410e0895042880a5b009d4056940)) [(0x0168765349b487a72839b2a054ab40a98738a9142921261015760, (packedPaletteRows 17 0x15420390834481a220d108b8821c240e0a17044b8121c0515a00ab0035015a5029210a902)), (0x0b61895ab476703976a26493247531a80835a29b7921159032560, (packedPaletteRows 15 0x5f00129017420ba0245008e44032028881542422084b02488095340216006a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x015a767b388ba98832950743960b376398a1b29521261017650, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57167098b4082652a43a694b4a6b90a36745989221195054710, exclude, exclude, color 0x08a7524b9605ab4658a7b84776b830b37681229321231017350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08528934631470543a175b8ab4836a74590a97347912291051320, (packedPaletteRows 12 0xbc0435202284114048a0114c02a4053110988434242d900cc04)) [(0x5a849057b71609765319b83536423769480842369412281021750, (packedPaletteRows 13 0x15c005c402e022aa015480aa1055042a8095402491024842e1086c04))] [exclude, exclude, reject 0, reject 0, reject 0, color 0x0468757463583396828564074995302647a39b9121291015380, color 0x025568347368ba7851879456477968109432649312192026350, color 0xa45b006793768516303966942735a09b7b29a3b112251927560, exclude, exclude, color 0x62873413511a387a65a8740ab873842645673940216250a5210, exclude, exclude, color 0x685020898414797574629b94473568b0a156870231231615320, color 0x03927757415b69a9480566b956a3907245673a3121234064710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x853a2124b67097498a2478967563a4875978534a6401139052310, (packedPaletteRows 16 0xad0046202301174805a100cc0262045090b84204140e0485014280933202d8044a02)) [(0x798a5143b6350a42b905984b8363b895a29a8b436421124053210, (packedPaletteRows 15 0x3f001f400f8807c203e021f00534801980548802220b042080a332029804aa02)), (0x2451a3b27b897887ba03459a564ba6247a32874b6401153013250, (packedPaletteRows 12 0x2c404e1012900320298a0041426089304288124320258050a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48239a6673a359ba80589265795834286539a56101412042310, exclude, color 0x31668a4793a49450823b7ba147286992b786a87201213063410, exclude, exclude, color 0x284932117b056a7599728ba593574a73ab84556401132042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0633479aa988b0b27624986a41ab4398098a136b5621126014320, (packedPaletteRows 11 0x3d400e440f140b8903c441e208f10256402b01158048a02)) [(0x437b010865989ba89524798a593a725b078b2a450621134542310, (packedPaletteRows 16 0xbd001d401a90074202a081d00866015220b90834241a109104478213b20298096c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x84a9305a37257632b674b710b6537aa4713b556221164014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02343699a4897a96578a062468a47039758a456121135014320, exclude, exclude, exclude, exclude, color 0x0a1364b87978092a328496a49a46b0a46983b56321128014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2197867293884269b54379a5104b8275637695285601453043210, (packedPaletteRows 16 0xac040d200e804f220b9085c441a211709098425c1402029701236404b01298054a02)) [(0x4126b7529a382a49b9a356a5103b62a543965ab75601419043210, (packedPaletteRows 18 0x13004f500798034880e404f120b8883c421e20970908828441122084101476403b01098050a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x07487ba6a59216542b075ab631a9b0768637a56123314034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x297a3a46548458603987aa7589a526938621556101623013240, color 0x0b19735839927b83078a793826509b6487b5956421164043210, color 0x35541a78b746563a942b7406935748a2436577a201612023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x057b154783a7809683a8064234a26097a43498656921195325710, (packedPaletteRows 12 0x5a401501066017220a9084421120845024a8095b40299016c04)) [(0x0b69657a83a184498ba24057249378240a9718ab5921561012860, (packedPaletteRows 12 0xbe005d20128407404689034441a210710438221c090e0286c80)), (0x046a758323718653b26a80b3b4a37b4a08291ba78921251017560, (packedPaletteRows 17 0x178084a402508128209402798054881a420f1089881342426084b02498092b40199016c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x517a80b373884968259a2b46263597ab3a7b649021261015380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x068947a731939b22478a08b3a630b87945673b7121264094610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa004879b58328b98497a09ba359087a247563b3121214a24510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xba9217325708487502468a8a99840b3a767382b55631165042310, (packedPaletteRows 12 0xbe005e022aa0154806a014c21260893024980a2b20118092c02)) [(0x01548723a3799b35687ab0a91b4306a82782a3545621415042310, (packedPaletteRows 15 0x56022f00934206a0824881a4211140688844422e208d050b8224c091a024ac80)), (0x062a1995a497278535607884a7832604ab7896545631125043210, (packedPaletteRows 14 0x2f004d420ba0154882a4051108b8811c24261097042380953202d8084c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5093312a64846a6798b87ab3816a50485971376201254143520, exclude, exclude, exclude, exclude, exclude, color 0x04a17758896b562468a3037b80657b623584756231124043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0697b54353b18087b2785643a48263784a038a7b4921521016250, (packedPaletteRows 12 0xbc8056021a901330099104c84264057140b8845c411e1203042)) [(0x0a6817342ab8b05738965287b6a358b7460475637321512062410, (packedPaletteRows 14 0x6a0154209a08550126421311018844c240e109305038224410a60293012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0a875b453618a23684893b0642364095a25bab9921921014580, exclude, exclude, exclude, color 0x6427358a970866558301985a70395a463675a9a112241023780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02623845b78190a6974a79689467a5280859a2635631541013240, (packedPaletteRows 10 0x2f10054802a101cc0224047108b8485c211e0883042)) [(0x0b622893378190427a8654a7a46756290951a7835631541013240, (packedPaletteRows 12 0xac045d402e9009420ba085d009a441121069011440a20293012)), (0x031784a3b8995b64a94b20a6792a630b923695a85621145012340, (packedPaletteRows 10 0x2f10115003a1044c01a440320288a044481e2111104))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x4a23908739585b39ab54275b13a759879123a56021148012340, exclude, exclude, exclude, exclude, exclude, color 0x9a840811a70566573426828a4587a0376a94556731136042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ab735181284659248209374b5639408793b471a89219510a7520, (packedPaletteRows 9 0x17a006a1025042a808730069105c840e2407108)) [(0x013865ab42785b27a7436094286407a35738a91bb921591016820, (packedPaletteRows 10 0x1aa00d30059103c809a210d102a84844210a0a11024))] [reject 0, reject 0, reject 0, color 0x0597153a4867b698432b0647b68073593784639221152084510, color 0x0146956ba822a83342a80b4873049663ba41989521931016520, exclude, exclude, exclude, exclude, color 0x0656510ab7848362b837a14a8035a4835a24639721312742510, exclude, color 0x7193542a80758ba76856b126085493b96832438021317596210, exclude, color 0x01a767948958a532084748856490b76384519b9221961017620, exclude, exclude, exclude, exclude, color 0x03825b9847156489563b0746a64078923276469121951042850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4b2183950b767952946b57499720634a85b62975631615042310, (packedPaletteRows 13 0x15a00ac4006102b01118024a015cc02e440310828480414220851012)) [(0x0a459672827069283587ab195842ab650b8692545631413043210, (packedPaletteRows 15 0x5e009e9015420aa0124882e405314098880c4226209710238483c21220887012)), (0x0a621785b495b79624a09897b389a205b746b9a55631134042310, (packedPaletteRows 9 0x11480aa10150406600d21028883c108e0485012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x687985b308a6532ab6992417598640b396547a5201723173820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x7328420539a857a67447a93069803a65928896a55611421013240,
    color 0x28aa590746944a728543987638679386a13672855601521013240,
    color 0x432759016a853764a889a21922a73689587925465601a14042310,
    color 0x0851a2635864705a347968a592a927a60a3479626431194012350,
    color 0x49865326a3a108742958075970a7495868613594a721241016320,
    color 0xa7013438326076856a6207984659580a3748a7455921152412360,
    color 0x2981405673a058a287647a59479a68740897a2435631125043210,
    color 0x4a23909a63887693852768a55086359a47a542395611412042310,
    color 0x21487372a523a878a9697469a90a5673848356925601514042310,
    color 0xa714832a37a2065664309556405376948946587a8912812053710,
    color 0x078832a69a1549a7345960a7829308a67642957a5611624043210,
    color 0x08a9342567595647a92480a7a87736a8059238a65611132012340,
    color 0x824302a77539a4378995806981086935aa7613825641162012340,
    color 0x536768294a98905407a324a2710457a687384a569421163013520,
    color 0x0832876594a5a47395802724a79a28064372498a5611135042310,
    color 0x039824536a7870425a3a4956a96726835905a7985611421013240,
    color 0x078594a34951806872a945673a637895072198535621421013240,
    color 0x98340218739a73657a958015980a754962a356875641612042310,
    color 0x6378025a49815764a938508a990a3765434156875721421013620,
    color 0x356a107970484385a6429589a78436a9092a56785621132042310,
    color 0x048a359527984a9725607aa723276a0896897a545611614042310,
    color 0x2065835048157a36740a41789a77682a05378936a912421361540,
    color 0x157432696a789029644a3857a372a3679973a5165601425013240,
    color 0xa578047989217348366948a05306a7952931a2855621451012340,
    color 0x234862171a7878a5356a8487994a06527a5423795601693043210,
    color 0x26487051307268535934a8349a57846909347a568912192064710,
    color 0x187392975843346a4756a9a512a37605869a85725601614042310,
    color 0x19027967aa38386a92a680781803596742a683975641412042310,
    color 0x83023a2786593678729450a951096375898517365641142012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2096 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2096] treecertify1096_2096 (by decide +kernel)

private def treecertify1096_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7a8935016b764362a925913a071a8057846467a88912352021430, (packedPaletteRows 18 0x1f0117480aa02250092404b12058842c40ae1216d0086105b042d6016a20b5085a482d2216908)) [(0x534680b5146a9b97537a29458127a986b201978b8612134024350, (packedPaletteRows 22 0xf80019005c045d080e8087402691034841a404114078883c241e0a15044780a5b40298216b00851052840d240e908)), (0x417a3902bb474268733a658209895056847694ab5b12362071430, (packedPaletteRows 15 0x460206a0174801a080d00a6601522098a04c410e1210c20a6082a8421220a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x725140b3646955398738a462b696948571087519a812132024730, (packedPaletteRows 12 0x7d00064002280b03068125340298414c04b5805248292114904)) [(0x3b4571039a9078621a2a486978549865a3096a456512132024310, (packedPaletteRows 14 0x2f8017500ba405d082e8217404ba012c88121096b00651052482d2116904)), (0xb251994384665739ba3870b28a7074b581a57a14a812132024530, (packedPaletteRows 17 0x17c00bc04060116404d14098884c4226209310268280411158408b006510324811210c904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa72430488b068592963b7697356978409375856114152023410, exclude, exclude, color 0x32471035790896ba7a9b2b8a8964a730a79b865412132024310, exclude, color 0x3547099806a62832b678978449386b50879b465112132024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x492632811ba0637589780a4952ba7ab871354ba68901324734120, (packedPaletteRows 15 0x36801310034809a024d009a440b20228842c409e1215044a8123c0499900ac20)) [(0x7655b21796a0612839a3b48156485328750b48a78a41321034260, (packedPaletteRows 18 0x1f800f8807c103e02269015210590104500a2053090984254142a061501456404b042d4412a10)), (0xb2418819a6b067a8b2320a475695b6a1739473a85901324634120, (packedPaletteRows 7 0x3e080f020322088a03c48222108c80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63b7258a41062571b309758b831ab762845765a401234624130, exclude, exclude, exclude, exclude, exclude, color 0x80391176572571664573908368a486927925a9b401235824130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x394a77a81870b5623120846b9ab4910a87386b476521326034120, (packedPaletteRows 15 0x568026a0134805a104d0096441520278a02c4812108b030581223202d8416c04)) [(0xb29654a1a6b063a17b804a73525135097867638b9821324054120, (packedPaletteRows 15 0x5e802f00914107a0134882242071204881442406109105076404b0811820aa20)), (0x4289589673ab0394a1a06b3195507549a826b2a81621341052430, (packedPaletteRows 12 0xac081520226007220990144501e121704486403b01294416a10))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4136983ab657967b1279ab80438b16a37a4958a021427043120, color 0x72386b998106a961407a452514a06789497a86b321423073120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x073879486556a32912467a9054904a739a65b65121325034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a3892549a808b2173142b7a589347a5b9849a756501231014320, (packedPaletteRows 13 0xf880bc103e022e841122089015c482612010446640330819808ca20)) [(0x41059a80b560772315946758389275186906a8428631234724130, (packedPaletteRows 17 0x98801a404d042a600b202a8a054482a211510468814c242e109305098095b082d8084a20)), (0x4a79b3478690663128186b5a79b283047595b894ba21231014360, (packedPaletteRows 15 0x2680130115500aa4035082a808b40299102c808e204508408282b201d8416a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2837745395a648792689b958041978656b83756101243013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a324429b980775b36970452156507826919153b6712413053840, (packedPaletteRows 15 0x5700234017880aa8055202a8415410aa0255008e1217084364033042d808ca10)) [(0x473a8365b750b82610b283979b7264087b5587466512143023410, (packedPaletteRows 12 0xad004e022a601522019085480a6210710218484b20298212c04)), (0x0738429ab526098718653974475a94875203597a5612a13043210, (packedPaletteRows 15 0x5e202b00974801a0814c022404d140b84854211a089502436405b042d8096a10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x683153409a56298429a15a954809357656b8370012142a23810, exclude, exclude, exclude, color 0x76049389525728614a32609b85378645397b886012412543710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01562437786869378a4985b1a9537804956b45975621231014320, (packedPaletteRows 10 0x2b0117402691034808a2417102b68053202d8414c04)) [(0x9b37407a16505358168934676a9246187905a68ba721235024130, (packedPaletteRows 15 0x5f002710095001a405d082e80893007901244212205105028122c04a18408c04)), (0x03547246a869a24178180279b9587934056678955631251013420, (packedPaletteRows 14 0x2b10178083a401d008a4409202788454242a1091044b6805b20298414c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6194859724068376226085194a08675453849a5371231014320, exclude, color 0x28577ba6ba06541b86872a633840257949825ba131241053460, exclude, color 0x14764a395838215718a6929180693a75a957456023574024310, exclude, exclude, exclude, exclude, exclude, color 0x8474083372ba95a42ba0723509b75413a3b955612179a013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3451941a76a0653b6807395ab7529805714a65728021236924130, (packedPaletteRows 11 0x1e0212900940298a04c48262113102681853202d8216c04)) [(0x2756074aa96b31924819520684630a946579348a5631251014320, (packedPaletteRows 13 0x158807a403d081e804d202b8a01c212e0a17044b6805b20218214c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2479305a46a86898a670589b052687397984256113154024310, exclude, color 0x452a9359b664207739b2516ba85178341b76a36010726415024, exclude, color 0x4218362750b418a8356a7a9557a8263465a7136002731415204, exclude, exclude, exclude, color 0x03772484829ab9345970aa9b15a03b788ba5156213154014320, color 0x347832a657786961a2b05a59190436a8897536002124b513420, exclude, color 0x8317a544585031620489a6767b4397a19b685b9021235714320, color 0x896256a348a81572916745644173928a7419897030150206352, exclude, exclude, color 0x236733b4a88a640952a3798a1a7962385874179016104214602, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x413906397b428a4b7086a2916598793a06ba47835621281013420, (packedPaletteRows 9 0x98804c024c8826404f11078283c0c2d9014c20)) [(0x4138a5394b7287b97065328195807968a5b683b95621261013420, (packedPaletteRows 17 0x98204c0255401e4215120a888544202209510278481c2102088f012a6405308298206c04)), (0x0a789363170285b13549b2674961465b890b96785621253043120, (packedPaletteRows 13 0x15c00aa8055202a8415410aa025500a6280f04438093b2021840ec04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06137952a474a2549898a40356b748360a7387615612985013240, (packedPaletteRows 12 0xac405e020a840740219103c501e241710898481409260293012)) [(0x4b932976a730565a48105a4b67783806713367a85621425013240, (packedPaletteRows 12 0x4c405d402e8403410ba014c8806421320228901440a21091044))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x8712403564b79523a94625b27b397b6aa5b61560136a4014320, exclude, exclude, exclude, color 0x318684a798566a75247513a08ab9571626759b5021324014230, exclude, color 0xa16b62445675825a749538157b287346b83a738001421716250, exclude, exclude, exclude, exclude, exclude, color 0x2994b487a0176287016239b856059b4a64b9556331251013420, exclude, exclude, exclude, color 0x38251375b8675b4798604a328a4b6782a756106104631421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x048478a995710629a3256498b723964a850a86575613521014320, (packedPaletteRows 10 0x2f01074044a013cc01e280f120b8843c410e1095012)) [(0x1364408ab570728139895617a9297b34850795645623521014320, (packedPaletteRows 12 0xbc40560212a007480691044841e404910888484c21260891012)), (0x0957321a83ab07a298187653456a68479502549a6841321054230, (packedPaletteRows 8 0x9a403d080e601714018485c142a0883030))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3804548a9557612732361897b94690815765498102362124530, exclude, exclude, color 0x019382ba688a52ba68961b5429604b8a4a69b67341321014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3425a46759205769178a04629618052a7396a983b812314034510, (packedPaletteRows 9 0x7a00ac802500aa2815120a8844421220891024)) [(0xb8734058246069a7a6941b5317a3a4257806ab985912316034210, (packedPaletteRows 12 0xbc805e022f008548099103c841e4049108488154242a0a13024)), (0x378418a947506b3520ba3659a949580a764645b85612312024130, (packedPaletteRows 14 0xf10158087a80150426808d4028910348086208310298424c110a0617024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x49b02a8b073266978145b159238496507598386512317034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a39401ab06735182a879356675186357409752484213420721a0, (packedPaletteRows 8 0x6c0425402a8413402390124422e1203084)) [(0x7b2a52399a0891b710a746824560698a735376a96841231014320, (packedPaletteRows 11 0x3e0216a011420ba085d012e804b30089102c5016240b102))] [reject 0, reject 0, reject 0, reject 0, color 0x326a7452869685a18a90653579578a24a431749012341031260, color 0x8a761368356952747a983254574096a2493a19a012341021680, exclude, exclude, exclude, color 0x361947b7564b139268a3b0797a8a9761ab7298a021342012430, exclude, color 0x481b359a7662107592b835ab273154ba975a636001236425104, exclude, exclude, exclude, color 0x3ba4890a05754b340176897b508ab723158798b212341721540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb9591a6a506a21482081935b75b482017963b8248631423043a50, (packedPaletteRows 11 0x5e802f100f8084c0235202a841340259802c88062115024)) [(0x08b22869ba618975451a9873347974a5b207a94b5631531014230, (packedPaletteRows 12 0xbd00352022808f402b9805c88124205140288124241a1093044)), (0x7a8a3596507b31781943085a58620794856496a76521321014230, (packedPaletteRows 12 0x7c405e081f0115480ba1055012e4409202b8902440ae0605024))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x3174288745a2b368627b19b4403b685a65b34560a12a1014320, exclude, exclude, exclude, color 0x7148963856257683457ab01ba564573886379ab021321014620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    shareMany (0x4829530466877271b51ab3928679239b587b67855601541013420, (packedPaletteRows 12 0x4c1056040ea015480aa105500aa6005220990154480e2107102)) [(0x153964ab52897b71823087645979342876b874916502631014230, (packedPaletteRows 12 0xac805e0812a00b4805a105504168055220a9085480922115090))] [exclude, exclude, exclude, color 0x38557a4049a5987a2409765ab82978132b39870101324134250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x413259083782282a97796a51a963a749658647535601541013420,
    color 0x32441573a56a068974097614829680897358596a7a12132025340,
    color 0xa367268154504279833460a5459507a694898a728911231026730,
    color 0x74a230873815a692840195367aa698476a0525649512341021830,
    color 0x48a36028681067591aa2709453295305786569489711324534120,
    color 0xa973801976357842a512a53806503589674487a96921421043720,
    color 0x3a2287937a468193724613958569015628a456a75601754014230,
    color 0x97382a8756906426304a578947928a01956a69326511543023140,
    color 0x234a7a6478519823901826a74655379a864896756501291014320,
    color 0x418a8063975523928773a94801a69029a47654566521361014230,
    color 0x743904623a9a9281572a3806658807a5649986575611273013420,
    color 0x84723956241603a2703948565a80581679a968a2a611234074130,
    color 0x0456479a15612678693217048792380675a7a958a831241023540,
    color 0x532440a7a6808317896891357a9768a6291406547912435015230,
    color 0x07794256831609a64114983a575895a67202a386a631421073240,
    color 0x023796a4a57504856245837969723859670798368a11421013240,
    color 0x0a824359397707a6a493165868a2587a690936825611241023740,
    color 0x947328a9740621841082796a8560a934875a645356312a1013420,
    color 0x491a3885306a285130a9275676968201794264a89751423043150,
    color 0x83976053489091428739164a75a587a3590765285621421013240,
    color 0x2468701295605897a643958a71aa7592630389465612314034210,
    color 0xa7186084453958267995270129a0147a6587563a5634123013420,
    color 0x48370491893782852069a157653a3765048956735612142023410,
    color 0x3894437a6806921520a71498a5807498a36798655612132024310,
    color 0x62438a57407361821497365aa852a748690759688591321014230,
    color 0x230a69689a81786292173a0589770453698375465641521013420,
    color 0x352067683a9127840716a2858939a58706378a595641241013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2114 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2114] treecertify1096_2114 (by decide +kernel)

private def treecertify1096_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x719260ba8456132876b697a59a48356a253ba978a81023b02b310, (packedPaletteRows 16 0x7e003e021700494801a1014808e240111048422c10918408c0245102280912106902)) [(0x31987054646a162b1a27b865b479835747834b295610532024310, (packedPaletteRows 17 0x7820bc04150422440111098824c212a0a0f04268124b40098414c0255805280a9240a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x9423708a29a7786b48a2b036a90b68a73748656114361031420, exclude, color 0x62a9529645a7396b8748052b8156a3538749ab8110324034620, exclude, exclude, color 0x2986a4a145136b5348b6aab873268087236b556015124034210, exclude, color 0x02ba1957349082613a659a4869b5a075394a256413162024310, exclude, color 0x8249064aa77285995840367509a567357629a56113124034210, color 0x952a6249ba5886375a7809237a7913b44637543110245071620, color 0x04178395456a59261962b08a56067528a945776312b34024310, exclude, exclude, exclude, color 0x836927463a2598607548a748a4b576978456356110523034210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4376ab5783a9a7912302934758ab818956a249765610214024130, (packedPaletteRows 9 0x9880ba8034c02e281712008885c411e048aa20)) [(0x43867b738549a721b803624b75ab61b5769295685610214024130, (packedPaletteRows 11 0x56020e900742098a0044422108ac80a6105304254414a10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4397a079974b8213a3a46b7ab31b4a6962b7556210612024130, exclude, color 0x4713806754912786b3b948a698a2963789b7656120324034210, exclude, color 0x6748357a81385726412950643943658a9a478b5210621031720, exclude, exclude, exclude, color 0x36484a7961b8859130736285a7a9186a29564a9210235054130, color 0x075934693a206a24929b5a3ab586a1704ba96561143b2021430, color 0x267aab574383516035749ab9b7149b724a27656310216024130, exclude, color 0x34984517925a618230673982aa7829714556485120346069130, color 0x2439a658b379685b3037246a9957852b4976556110b14024130, color 0x2a1708ba4796786a39648b26b98176ba4b2a756310234024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28417b34695a8736850516947b4976b2838ab7525610235024310, (packedPaletteRows 14 0xb40175008a404d0106441514008885414260492c8046015288294216a02)) [(0x21a79b989b5a383625054a68b14637ab234b6a595610215024310, (packedPaletteRows 17 0xfa008c101600a2841730079103c840e4041110684244091d900ec2076083b008d4408a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7928508745a94a63234b675231569ab97a4585b110324031920, color 0x7238557b9848a87646b19053235b673a693789a120621031720, color 0x42b938b673a6187450516a829895b7b26598356310512023410, exclude, color 0x7394b579866867a84120ab35a26b892389476ba120413032710, exclude, exclude, exclude, exclude, exclude, color 0x362b098597a26284584297a5b79a6b315647348110315039620, exclude, color 0x082963a945a973985248b06434082a8a654b956115216024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8349108669ab42a68717b4a9465a297167b9a2685730123013240, (packedPaletteRows 15 0x46200b04118083a401d009e4057140a8823c1086024ac8046102b00954402a02)) [(0xa6127074358b973481835a494659a87561456387582021306a120, (packedPaletteRows 15 0x56802b01158026a104d010a441714098425c142e0852c80b6104b00ad4412a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x82a5b3984597a2b61342963a085647b6194a849101432028530, color 0x0617573934852b5863ab607a784807158b47256142316024130, exclude, color 0x9466b793815ba73122579385084756749568183101243056420, color 0x35192b8649a787576438b293089b42873b52946105417023510, exclude, exclude, color 0x9b48a836b7061257469583794958a38539b7156201246013420, exclude, color 0x48396917072a574623851a73349587789256b56102146023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43865b639b519248092b4875a3571869382917565610b42023140, (packedPaletteRows 17 0x98083a403d010e804d220088854422e2097102784244109e048ec80a6085300a54214a02)) [(0x07b82386a5490465135ba768b752a76b06a34b725614213023410, (packedPaletteRows 13 0x11a007a100d0422405314098284c108a0492c8096084b00a54212a02)), (0x27a8b0b7a369642a1736598bb83394b8a64839b25610142023410, (packedPaletteRows 11 0x3d2012840f4047a0144c006420111018482b2011804aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03497367809a212ba6497a7b269b407b96a4364515213023510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13980467985726321aba853467a58249781475895620136014230, (packedPaletteRows 14 0x2f0217410b90804442e1205084b8285c0c2e0297012b6805b20258414c10)) [(0x2399b42a78a836a73503846951a7914758a458a75610126014230, (packedPaletteRows 16 0xbc8016082ea0074806a105cc0264417140b89004442e2117104b8815b20258416c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x784059a9a52781693a4386b1736857284946569120431015230, color 0x93602653b7a77694a841739b517b95165b86a48210523013270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23880367954451429aba2867a787146896a749835610923013420, (packedPaletteRows 16 0x9c4016020e9017410690104442e120f084b8285c0c2e0297012b6802b202d8416c02)) [(0x1479023a63b8b29637b9821aa567a49b6381b5675640271014320, (packedPaletteRows 11 0xe082b01094804a014cc00a441320208881c10ad9010c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x03a694841ba0239a781397678a976a80789ba56124231021430, color 0x2984439a7517312786128097a5a657897365a56053621014320, color 0x24aa539895683718606a79549874a2739245856110235024310, exclude, color 0x031564a438b98279705a67952a7658a75482365124613023410, color 0x7248367a51327ba0a846569b93486b48ba57956110832024310, exclude, exclude, exclude, exclude, color 0x456734886956a279593057438a931a1b63248b9210127013250, exclude, color 0x372408a983b748b049a87a968a3b9272b916365161247023140, exclude, color 0x18aa5659798452606325b3274b8371937146856270146013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72b5043638a98a594597a6138a561792b19742a8b310423017250, (packedPaletteRows 12 0x2e003e201f010d4040888242412060d024480a5b4021900cc02)) [(0x1439b82a8b526367057836baa757a42816a159745620836014230, (packedPaletteRows 15 0x27000701175004a405cc026421712008885c422e209710278421410a59012c10)), (0x17b4375ba26b22a90425a896658934b718a4163b563017a014320, (packedPaletteRows 10 0x23004f4109a023d00a2404111098424410a59012c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x24751396b46a73252781b8ab35078469a4723a8016132054610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa6355979723a829863ab7b861748508254a717b016132012530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a7a394967865582603a4657281567316a82907120413523140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14790b65375b89712365a784a49817ba9395a84b5620213043120, (packedPaletteRows 14 0x2f04158081c0125012e4401110388114241a108f0422818532021840ec02)) [(0x3756b34768a21895049a8573a969a726118274565620134014230, (packedPaletteRows 16 0x3c045d4012900f42019015c502e2401110b8844c412e2053084b6405b08118216c02)), (0x327b0a79867a2468819a345b45696ba1718372965640123013240, (packedPaletteRows 13 0x7880ac10150122420320208884c41220a13024880a5b201d8416c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39a639a708572b176052894b294876ab5746384101523653120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa628430976b16b9812023b895a94a59ba61365748b10243a13620, (packedPaletteRows 10 0x1f10095007a402d0102420912048823c2416108b024)) [(0x8515026369437943284379a2b6a75284a71b49a57610286015830, (packedPaletteRows 10 0x2b010b4809a102d0106441720208885c40920a13024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x69894ab7a5411b2790275893a55b718636574a7210624065120, exclude, exclude, color 0x74a92a36532a94610278965b6756973a365749b014521041320, exclude, exclude, exclude, color 0x869a894b291ba84579a280376ba015763657440013514736120, exclude, color 0x24875a3968a019428392a178765397a83647560014251713420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x192704a8a35833875b7b94a1652b35798498a7b55620194014320, (packedPaletteRows 10 0x740158801c015d01128045220088834422a108f050)) [(0x149a0895638a779b1236ab58256b647a98ba73415620123013420, (packedPaletteRows 8 0x7c10252012841120208885c4122084f030)), (0x17380495a358b2739a617498b5298371a49a78355620124014320, (packedPaletteRows 12 0xac405e02070049402690804441a12130846828340c1a028d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb725078346b569a53958a7426a91a438b8249176a810217023150, (packedPaletteRows 11 0x5e802f20098803c085e022f004741008884410a60487012)) [(0x7428b2396a75687a096a83429571548673486175a610213053120, (packedPaletteRows 11 0x5e400f00575004a405cc02e281712008885c422e2097102)), (0x296a03a9795568b537b5864aa57184a924b38179b610213023150, (packedPaletteRows 9 0x5a002c013d2012804d220490104440e120f084))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x749aa23b2875659b5203ab96597648358146786110243013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa3803a9b65568655b784a478174a26628a1737b210213023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5677631414238a50468a591b898ab67235428a79b10234026310, (packedPaletteRows 9 0x5820ac043d4016808d20278a004441e2111084)) [(0x720439ba46553916120975a8861ba86749a38426a810732624310, (packedPaletteRows 12 0x7d002e081f004542009802c880e209708418284c10960497014)), (0x268b3956498ba7140697a523a5b1a769474291a85710432026130, (packedPaletteRows 12 0x8d001e400b0407500ba103500a2440111038843c10ae0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x578b2a67b894a3134509268b38457646ba578a1120341035720, color 0x2785a4649768a1204279a83a3539867578a5656110624034120, exclude, exclude, exclude, color 0x794a479b2a5260b43567aa9b3165b9615738256130612023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x231802798b8671ab8397a265456971a84a16473b5640253034120, (packedPaletteRows 10 0xb04158023a1055009a4401110988254109a0491012)) [(0x1565943487aa863b03b76581465ba3724274b81a8a20321015260, (packedPaletteRows 11 0x2d01168053300a9103c5026240111098844c41262057084)), (0x724b09a5b1892631698157abb843768548a957325630562024310, (packedPaletteRows 10 0x13400f8207c045520124041110b8841c2126048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x328a0492a7681727428baa4b73a49641763a956190631014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01a69ab93082a751825ab27497b3607453a1656435621014320, exclude, exclude, exclude, exclude, color 0x3740998ab827b835b439a46558ab47a175b4889120321071230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x41872209357469a3179a5462a6835a987837a5916501284014320,
    shareMany (0x3586491a8562547193a237048576476298a25746b91093a026130, (packedPaletteRows 4 0x3c042508022213102)) [(0x4315908a3648573869a267493597657a82a7816b65102a4024130, (packedPaletteRows 15 0x5f002f4017900bc105e02130057500ba105cc02e4405202b8a05c48022217108)), (0x347b17619468595823a23805646945a692896b175b10237027130, (packedPaletteRows 8 0xac081e022a8209402b9105484222801110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x32778013645498691426a57395aa486795a89724691013202a810,
    color 0x0597a7639348521789348205a6a644186a7824696512315024130,
    color 0x23887a74a95594612504293768936637a71968256510415023140,
    color 0x25748a87963a389135019a47624349a7873a26956510215024310,
    color 0x241a89733a9648754153987a13678a49294a75865600215023410,
    color 0x25178534a988a79a0a7563429373a974864238794610612023150,
    color 0x1268347a9a379a5202945681a86489537574981a6530521014320,
    color 0x7a269018439263867a547938028a408769a945766511352024130,
    color 0x025783a6749a5427a99623086a794086a38194675611823013420,
    shareMany (0x35a60265652844989147ab56b894b39a8ab347927910132012360, (packedPaletteRows 4 0x2c80152016808b402)) [(0x6b270435386a83894176ab957969127482b947138a10423017260, (packedPaletteRows 8 0x5e002e2017010b802ba802d2016808b402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x046a81579a71325a81765409796950873348795a6522314034210,
    color 0x46627104593a92893a035a81763568a3759795329a10281721460,
    share 0x218304694891756b42a74b36989ba8b957925b816530521013240 (packedPaletteRows 2 0x2b0217808),
    color 0x38468259a9770176840136595a709a857914568a6524123013420,
    color 0x67450493a8475a9692a0736831a238941836a1455910216823470,
    share 0x9a724371468b86950186a5945b9a5b632253a647861023402a310 (packedPaletteRows 3 0x3e800f2013802),
    color 0x3a974865947287a609863a51a1576a49282349675610213023410,
    share 0x29a867a9b3692723b5061382a95a438b4a5563748510b51016720 (packedPaletteRows 0 0x0),
    share 0x4928a239b37679ba78378a0612586491b54b16897610243013420 (packedPaletteRows 0 0x0),
    color 0x439772632953018a2514985684aa98437658147a5601265014320,
    share 0x37247a9343a85564a6250893b9668297452698a19b1017a012730 (packedPaletteRows 0 0x0),
    share 0x72450461557b798583b6a492a699386a729173a53a10432026140 (packedPaletteRows 0 0x0),
    color 0x57a46128937198728539a4064656481a773284619102153034250,
    share 0x19a385924276a37b08796ab13748a962575b62a45640631014230 (packedPaletteRows 0 0x0),
    share 0x4784b37ba26358b9a3780916b959578146891a755610356014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2116 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2116] treecertify1096_2116 (by decide +kernel)

private def treecertify1096_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x28b94164a3963a35294182a679b0658475a31849b810253071520, (packedPaletteRows 16 0x7c042e00a29011420188404410e120d042a8122b081d804cb0075103a8099210c902)) [(0x7402b041987a5398a29a78251565978406831a9bba13243531420, (packedPaletteRows 19 0x16801f040f8086c01250082600d20208a04c242a088d042680933082d600ca2085011248192108902)), (0x713844a85a9b92b5a33261b79570768456241b5a5610672021430, (packedPaletteRows 16 0x8d004e021f005548089101c8422404914008821c242e0890d00b6104a88254054908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x027345478648638a991603579aa560476957a58112392021430, exclude, exclude, color 0xa79545189a24682398a4517a056847864125942310362071630, color 0x0378a46948679ab7130b8a1324807998b7a4656132916023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x14b9253046a8531a67a49529b7a1983a984b667020536214350, color 0x274573413590582966843b4a0658476a8b9528611b372021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273980a2a7968348b5816927ba71b54879a46a9b5610243031420, (packedPaletteRows 13 0x13a002c1025009a281710808820c211a088703088094b2011840ac04)) [(0x324720abab19585b62651923b7818965b4a4397b5610643031420, (packedPaletteRows 11 0x562022840f30079103c8402208d09088183404a1808aa20)), (0x38a97043a856724768715b3ab5610657ab942a565612342021430, (packedPaletteRows 15 0x4e800f04178088a08450122805330099104c8082280111018423c04a59012c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xa362857854983b458369ab944b10a7526a5b474120216036180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37782b4b9585936689752a29095867b34658b56110321031420, color 0x2379a149978a7363268a9a5207a965146843756410628034120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa69820739b8752815b1b7249456b3796831498b65640261014320, (packedPaletteRows 7 0x57002b4015880ac1056020f0047042)) [(0xa1b82934b85372573608b27a6454a38b6736a8b45601261014320, (packedPaletteRows 21 0x15880ac043e00a6a0034204a020d00a6601122079014c5026241311098844c40921092c8076104b00954412a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31487ab973058a9517356a58658a2942876ba56201263023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4356ab48a38978912312569a2029a635878a39545610614024310, (packedPaletteRows 19 0x26201f00575007a015cc01a440d202b8a05c482e2201104b8813c0495900ec2076025b009d4416a02)) [(0x24a85073932a6641b81ba2875b864a7357b84a563610312052410, (packedPaletteRows 14 0x2710058024a4034881e404110498484c212e0892c2096024b00954412a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2643a8587597351967498409b34825783495656110267024310, exclude, exclude, exclude, color 0x24680a59a5a71527341268a7987265836a45756310814024310, color 0x276445a39496852138759a0398657478659a256110872024310, color 0x24b80946b87553646527a93708564989b674356110312732810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4136a79ba54952798a736bb86095ab8623b824a95610213023410, (packedPaletteRows 15 0x2680130083410890834809e2811110788404411e205109088181b202d8044a02)) [(0x213856a4a879749a762358b950789352a3a578695610216023410, (packedPaletteRows 13 0x178082c012508068207202b88404411e060902446402301118056a02)), (0x4197867aab39b249826397b78038467ba32a498b5610612023410, (packedPaletteRows 12 0x4c400d040e40411046881442426089103056402b0115804aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4136705956b49788a1395a972489a77893a52563108a5023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x835459643aa841793869670a8496526728a9579210153023410, color 0x21a966749b782876a3ba390b93a65234ba78956410217023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x715a40793490823681683b7598a89451670b26745612352024130, (packedPaletteRows 12 0x7c045d00926015220690824421a1211084b8215320298414c04)) [(0x4356029728678b7a9391b4a8a9513869a5787a655610254014320, (packedPaletteRows 19 0x2700131017820ac041d202e8407402691034842e240110428480c11060493012b6805b20298416c04)), (0x045927681b9b93286167b045a9b8a156079734685613253034120, (packedPaletteRows 13 0x9c008c0225010a60132202888544222109104478215b20218414c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x53167648b9432349aa7395696b09a867125647a120215025130, exclude, exclude, exclude, exclude, color 0x23487621ab95a7178954269a4059716aa987b56013253034120, exclude, exclude, exclude, exclude, exclude, color 0x78824b3a3669924a67a283a509a7b813478a656110246013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x437a03871948171b9a14b5b15652937a82859ab75620954024310, (packedPaletteRows 15 0x5e021300474206a021d0082208d08468221410a6060d024680a14049d9016c04)) [(0x7842617a48b13b15a6187995b023967853a5742b5630a54024310, (packedPaletteRows 16 0x7c0445009a600521068a034481a2101104688124242a0617024a80a4b20098092c02)), (0x437a03a629b8276595246a628b5173a9818459675610974014320, (packedPaletteRows 16 0x4c405e010a90074203a014c842a4041104b8220c10ae0497014180953402d9010c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x124587979a93a918416465306a4789873645a65032182024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28704628946a35997629a8a7935184437a59856110236014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x123797b56a3328916018a54658a463579589a42b0407142526310, (packedPaletteRows 14 0x710174802a081c881a420f20298a04c4222109104468095b08298086c02)) [(0x23a8b4986a71372649781a6ba0723b986748a9625610134024310, (packedPaletteRows 15 0x4e200b01175003a015c502e241711008825c4092121504456402b0815808ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73908ab74b85b4a165392625a4576b345b69756210163023410, exclude, color 0x8993aa574674523579a5380a413596615a97476120217043120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50b3628aa9613482952a498176b8430b5a6364759b10421516320, (packedPaletteRows 7 0x2e20170117220b9085c809e2111044)) [(0x8ab905ba7b513638422486a1948560984b3364754a10621315b20, (packedPaletteRows 9 0xf8807a4055080a821540409805c809e120f084)), (0xa0836287756134829527498156a9430a5b636475b710421516320, (packedPaletteRows 7 0x56802b04138049a0244809e1093044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x283a092767446947b8791a32a8bb4a7181ba43865630126013420, (packedPaletteRows 10 0xb01038026a404c88022097084b8224c092e028f012)) [(0x789802535964a2b467327b85a69b47691147b6596530125013420, (packedPaletteRows 11 0x3e020700515008a10450086404110438485c212e0887012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0872943453973a7866540a2a752a7059465a756113216024130, exclude, color 0x073254a971a629813867045448607a68a473256131289024310, color 0x764608583b1ba813248575460a486b21ab4569b32a321014230, color 0x098768343b5095431697871b275860a83249565142619023410, color 0x178329497b2817b48b526a56083b976b3978156340261014320, exclude, color 0x197803265279a819475a62960a365843657a956342541013420, exclude, color 0x0397b689a94218686307b7b893b072238746956141246023410, exclude, color 0x21b035745798648528b27a867984b687694b156310263013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a740783b974529689b1a51b9324a86b798ba4726a10215023410, (packedPaletteRows 11 0x2e200f008b8023a02148822420110438424c10a20607014)) [(0xb962078354b45746359172139294a36b8863547ba810217023410, (packedPaletteRows 11 0x5e802f200b880bc044d2026804d21089010441161091042)), (0x8a960387649457863621b41b9294a86b7523b479b710213023810, (packedPaletteRows 10 0x170055480aa082d00a6440b20208821c240a048b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27170135ba8682399a8751456836a7954398a4565640162024310, (packedPaletteRows 9 0x58027a104d041e805321008824c24221087042)) [(0x17390784a93b82618a195745660359ba423b5a765642182024310, (packedPaletteRows 12 0xbc1035010e4401140b89004441a108d04498215c0c220291012)), (0x297435a941463281a5186759b0846579386ba729ba10632025410, (packedPaletteRows 11 0x3e800ea01140269101c42022087102a8484410aa0615014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8ba439ba012ba363648b595a645087199256a56112352024130, exclude, exclude, color 0x5ab364b9863953ba152947290465786297b8417010231524630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2ab10567898196a375819b4568397a65438b495a5640132024310, (packedPaletteRows 12 0xbd0016080b004f4103a015cc01e420110468483c0c22048f012)) [(0x82a198ba87a3265115674b64507b4658a45a76825630132024310, (packedPaletteRows 14 0x2f10118084a014cc02a440920298a04c4826221310808824c40861207024)), (0x247106978a918a9782a146654b47a683939648275630132024310, (packedPaletteRows 11 0x16082f0093480ba024484022097084b8225410ae0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x975a8401936058a2533a6879516687a402491a856712342021430,
    color 0x32861490a457556a7169388a6059864379235764a710132429510,
    color 0x43659a829720721785896043a89701489653478a65125a3034120,
    color 0x28663715a97183157a79431845682654a54a82769a00321046230,
    color 0x291a96435a38738679758a91403a8752447825a66510216024310,
    color 0x2148a783a933998672724a45660a487397394a865601261014320,
    color 0x0518643743978974389a56a75284965a09a256476512613023410,
    color 0x1477826a6a393a25286741a580459786a89134a55630251014320,
    color 0x49195276284083687a75a092a7480a17954a39786513253034120,
    color 0x234908978317a412a5a697951a75462986a853925610643023410,
    color 0x93a6014548756428267315739678a5439a2547988510132027410,
    color 0x179a31385299427a836571a280786945265427895640613023410,
    color 0x275306984859a314728241697a5698435a746375a510621078320,
    color 0x2479036a57848912858a3297a678469a11a749656530125013420,
    color 0x4829025a8a77891a638462657a3495687379461a5610231014320,
    color 0x6729014384675a863a4857539428a3659a5367429810217023610,
    color 0x2356670444a9a52338915778905986742894a516a110231726430,
    color 0x4a9285a7916215a7784269569037a486589674a16530231014320,
    share 0x67490217368a69b2382a8517849784a5b6356374b310321041620 (packedPaletteRows 0 0x0),
    color 0x2a3503747934592816897265a894a5873645a8715610126013420,
    color 0x599602684a1a9837142871695374a9865682a7437510352032410,
    color 0x9683027a74864573524136a982539a74837425894810156062710,
    color 0x24a805395587a12637416843a69874a5282a54199610931024530,
    color 0x518539a977a3892616a827465038756a997a64156420231015320,
    color 0x340768452899156261a57819aa893617473814695620735014320,
    color 0xa30a727236837859298451456896543a7945631a5610291014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2128 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2128] treecertify1096_2128 (by decide +kernel)

private def treecertify1096_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x31708953a6b472987a4a05892385259081774a966012314245130, (packedPaletteRows 13 0x17840aa404cc02e2813108b8285c112e0849030b6105304194416a10)) [(0x593392a6ab0671a64b740b59328b9410876b572a6012415245130, (packedPaletteRows 15 0x3e042301134207a084d01268047300391014421e121704236104304214410a10)), (0x507a33561a2688a6477810234b4b9b80a569b87a6012351241530, (packedPaletteRows 16 0x4c044d00aa600f21099011c482e208f090b82214109e029301296104b040d4412a10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x78b9534a75273827534189a69815609749ba2ba014132024530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4507269b69a814613097ba289a76089497a2820312431847630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x037a519446b38281678429056a798a05769475a35621523034120, (packedPaletteRows 19 0x56802f08074201980448406280310288485c1426089704298124404ad8416c10b60142882d4216a02)) [(0x34597728ba840691341082965aa06a98b28945a35612315032410, (packedPaletteRows 14 0x1ea0094804a0234881e280d12078883c411e204ac20b6013a881d420ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b374163a59a2594868453b0a7a206b96594294121823053180, exclude, exclude, exclude, color 0x564937ab4a40873297056213a6086954ab45923112273051870, exclude, color 0x9483a754650616a98870593b089a763a9618475221324034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x368a4295b30571247a72196b49b573894965b1438701126063520, (packedPaletteRows 15 0x1e800f01174806a1054842640451087848041126084b02478094308218056a02)) [(0x67894a21b50568135416a4792a534086557968424932137072810, (packedPaletteRows 17 0x18406c0455402e900f420998044882a2815120a8825440861201050b6105b00ad4416a02)), (0xab914426566383278923597178a0a79b896871b48b01123034620, (packedPaletteRows 15 0x56802b08158207c04560092a00b480ba084c8092210910408222b0815804ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7158392a4650829b0a47b5986b7380756b4795a3a812314034210, (packedPaletteRows 11 0x3602068217402291044809a2113104b8211c0929820ca02)) [(0x82573a46466b0592091b7584179b7896334892569612315037210, (packedPaletteRows 18 0x2340018108c0455402e8095300790154502a2215108a8825440ae0481014a6085300a94208a02)), (0xb593474b46a806398017259b17a079346938264a2612218035410, (packedPaletteRows 16 0x5e0056102f01178025a802d0116804d22039083c5022220f1028848541122060aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb821523454a6ab7143a89b7278a076845375a8419401123073620, (packedPaletteRows 14 0x2f400d820bc045e00a2900d420691014422a08810149610330095440ca02)) [(0x68b139183242956b749a2b63a54067845b2475185a01352067130, (packedPaletteRows 19 0x47001f020d8086c01452022840f41099800c882e405310898824c409e1217042080a4a8811420ea02)), (0x8b31645ba4352a71296a784b7b90768456794a139401253036120, (packedPaletteRows 16 0x8e0046801704118088c015d202e809740229081444122105090080a1b08094412a10))] [exclude, exclude, exclude, exclude, color 0x42a51348436a597978253b79075846569827479103612062a10, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4562789aba302a3254194603a88750768156b3979512143016240, (packedPaletteRows 11 0x560813010b4805a013cc01e280f120b848540921a006c20)) [(0xba66703a281743ab19954b2a0753b075826491688921234065130, (packedPaletteRows 14 0x2f0815404aa013cc01a441321078843c40a6121305038184c05198408c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4a5232a849683a789103749a658667156972879012134014230, exclude, color 0x275a3469a6011897572945359a4397a88172a36041832024150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x561309728631891647829037ba0758269b875b8421243065140, color 0x088a371b474b574593468024a52506873681a67121253023140, exclude, color 0x34725a8659196432630ab755a795b271b76a887010136210932, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x074965a8a53804963718b795b31294780871a9565621245021430, (packedPaletteRows 11 0x5e021a6007140688434412a1207050281253402d8408c02)) [(0x864145b99220679852017593b78370548a3981765621346031420, (packedPaletteRows 14 0x230817808ac0135201a841540279105480922055042a8092b40298408c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x798523a3b450a96752a682a405684763a187986141123073520, color 0x06294834b27954737590ba86750b98893574256113182023410, exclude, exclude, exclude, exclude, exclude, color 0x89301a665a09428b392418a748b5902a385b656153642021340, color 0x07685393848079584a593a379467a02497158561212a5021430, exclude, exclude, color 0x08957a2290746a98a297562a374680479185656131345031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7965145747a09b1a234605786a3038b9a38a1b598521234024170, (packedPaletteRows 12 0x9e003e0226901742018a034422e0605014280933402d820cc02)) [(0x5186804126069375743928b697ba56740439b751ba21243031520, (packedPaletteRows 15 0x4e022a809130079083480a228111208884444122204f090a82254092a0290c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x45798151a23960aa23947a0378413682367a536015672425104, exclude, exclude, exclude, exclude, exclude, color 0x4ba2073735a1ba89745680236508a9735294a89112264043160, exclude, color 0x07a15279828984a680a45b38716039549236769312534047280, exclude, exclude, color 0x9472418483b7a6a381b29a6926894783596703b010163270412, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a2b257819783179389a065247a6480a795731845641325034120, (packedPaletteRows 15 0x57002a900d404aa0144882e4213202288434411a088d024380a5b082d8216c02)) [(0x023a7a6849295428187b39068793607a5b45768a5612154043210, (packedPaletteRows 13 0x178029a101500a6440f120b8810c24120a1704218184c092d8406c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x32793497205a6190a524b65b057846b94a653a6141163053720, exclude, color 0x3a58027a96815673b8902b89067845591637a7b121253963120, exclude, exclude, exclude, exclude, exclude, color 0x029268b49563589870562a717980b3354178956141325031420, exclude, exclude, color 0x39ba32099586116293b4a6485678404ab15688b021153463520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3974074846a0228b6315839b6ab9565a890896b45612351014230, (packedPaletteRows 11 0x56102f01134802a1014881e420f202b8840c142a0843030)) [(0x069847537b19034968a38526b1256849a5052a89b612341012430, (packedPaletteRows 9 0x158107a4055041a809521048813c24160855030)), (0xb274135a6989035a92a048913b98b086745524a74a12651081230, (packedPaletteRows 8 0x7d005e100e840f30039103424220855014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x768547694385293a8405326a1139815952a67a6012274014830, exclude, color 0x4578ab2a82148796553ab71639973b241073836020a51410254, exclude, color 0x329a49bb56196536742a31bab75768404629575012341012930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72b341480238257653a184b4a9586740a786294012531651730, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x831b075a4690b6328176958aa562845705274831ba41123034260, (packedPaletteRows 10 0x27080d8208c043c8416404510478483c14260893042)) [(0x758324a9466011975b370596ba50967389816754a621324034120, (packedPaletteRows 8 0x7c042520168091300191014480a2107012)), (0x859b15204674ba78642395a1b270489373974a186a01325135420, (packedPaletteRows 11 0x46802308118083c015508168053220188404110a0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0528963a64870a9415b32947341b9738043765987912215085610, (packedPaletteRows 8 0x5a4014880a4053108b8825c112a0615024)) [(0x03972584b948aa2956b8031474384796a136ab276912561017250, (packedPaletteRows 9 0x18402a801d0116421320258482410960611024)), (0x084735b2a618a2685648930bb46930b5a63954217912591014280, (packedPaletteRows 9 0x178088a401cc00e280712038842c241a0853024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6515826abb1778929a7143082b415ab87849694030423036521, exclude, exclude, color 0x51673518a40798a2846a7794a78623283a61536041235025140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x62437585490273a816a024bb94076b89a698348123371016720, exclude, color 0x0b895a37367037b602a14241a0439b136a85949821926168320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0974293b597627ba48a65901b58a20847876a1431631123043250, (packedPaletteRows 11 0x5e022684094109a024500a2404d120b8841440aa088d024)) [(0x8a14b3592347236936291b0a95a086745691a8544a01682521830, (packedPaletteRows 14 0x1f04154807a1055012e600f220b8a03c482e2117104b8811c240a084f030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x34674a629056283083947847078645729168b9b151352021630, exclude, exclude, exclude, color 0x8139ab50957a89679ba85ab7378640456817356641345031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0493581625580a43697a943863778a9509a185722612241031540,
    color 0x8395a48946a07271850247659373a9705a86528a6511234024130,
    color 0x9827369a4634815342604815a758457892a71593a701126036240,
    color 0x74329864688053a78202a195365a507989415a6756112a3031420,
    color 0x2a158754699084a293463a7873918a36989371653605412025140,
    color 0x842374952890a67a03562a747a8a6053959a17686511342032140,
    color 0x3968a043a54682757281a90347907684515a98745921362071630,
    color 0x085759314664a139a4327905867a694802a61794a821235025130,
    color 0x243a07129a8043987a8792a5658756940a4985735611253031420,
    color 0x0498235a5a750436328914676a8a74850872594a9611132072530,
    color 0x713a869a405397640259168a859640957a4957635621273031420,
    color 0x6539537184409723860862451a97a280347a4879a411265025360,
    color 0x8597247546108a94313a26059862a946753846717601328135420,
    color 0x8a930498344257986305196a156a570485614a8767213a2021430,
    color 0x3a279275a85014967863094289a05387a46918756511264043120,
    color 0x096a81252575378448a79506a467806a33752a819612341031240,
    color 0x25430a820497a95337a985266855867409647251a911362071430,
    color 0x4896301a59094235878534216a7a867584062957a412231061930,
    color 0x29870684a340368751341a257997658405349a689512513072610,
    color 0x26148395455903278136782478468a7599547681a701132026530,
    color 0x86687032a497457a4573690234901836a53a41682912215058170,
    color 0x9517631846a328a724730865a948a5769784692a5601352024130,
    color 0x46542678678123892a715934a9485746035971a89801123035620,
    color 0x72285aa9190958713068745267404983a83a16795641325034120,
    color 0x7548a687a90534816054298794708369a376a9511621132052340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2180 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2180] treecertify1096_2180 (by decide +kernel)

private def treecertify1096_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x568942484570583926136097b690917685437568a712213034520, (packedPaletteRows 8 0xbc044c80ae210704218185308298094a20)) [(0x6849729546a0b135263b609a75408175694ba4355912213034120, (packedPaletteRows 12 0xac20360222a0114808a101d04228053202a8a054110d840ea20)), (0x064852961a390978a471b586a3848379650b795a5612241031420, (packedPaletteRows 14 0x2b010d4806a0114c01e4211202289054420e0a0704298185b082d808ea20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7142a984598a35a72835409a653765815897a69012214034720, exclude, color 0x7106325a928646527894a548357480969685389012371431720, exclude, exclude, exclude, exclude, color 0x0a3b2794978071a34ab598a519b48a30958b765512217034120, exclude, exclude, color 0x633489246580258740456b1a950a54399583aba112216036820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7325ba67450a4148356482b92688963759876153b501124036720, (packedPaletteRows 19 0x1f001f0813802aa8054c0064413202a89054442a211310288420414220893042181213080d4416a02)) [(0x8239616745b54728b90ba573ab83768196a9123859011250362b0, (packedPaletteRows 13 0x11a007c1025200a8097140a8842421020a0d01246102300914408a02)), (0xa76591974507595316643a82b322a63753b2a4698201124034710, (packedPaletteRows 14 0x2b0815820ac043d201e804d21059015c42020a1302486104300a14410a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91b5685ba80313a4162390787450a2896b4a89256021643235410, (packedPaletteRows 11 0x4f00270809104b821140c2e024ec2076023b009d440ca02)) [(0x42978589ba8769a76ba53092103ba9187356b1a86021325135420, (packedPaletteRows 15 0x27001340098404c102601130041404798054841e4041044b6023300994416a02)), (0x60718a4985396748a153b026b4395a0282563ba99021146235410, (packedPaletteRows 12 0xaa803c8816420f120a8883c0c1e0496c2076023b00a9440aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0274967b4348538a4a3850268510ab74895a77a121523031b20, exclude, exclude, exclude, color 0x796a84782b63a983720955058972ba4913b5820121361537460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa253787a46b0569501846316b9b30574a73862a55412412032710, (packedPaletteRows 15 0x57002b011380488a04442222093084b8284c112e084d024980a5b01218052a02)) [(0x8206407b46569b973105a4154734a5069a9832479712312532610, (packedPaletteRows 17 0x11a008c204602230095802ba1055009a600d20278423c11160847030b8125b012d8052a02)), (0x025799754656889ab130a414a3a0459b8a38b2456b12312432910, (packedPaletteRows 14 0x34001840ba0855009e440f21079015c4426205705038125301218052a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63b591844597241586723ba8b052764892376984b401123036510, (packedPaletteRows 12 0x7c1036020e841121059015442020294c20a6023b00a54414a02)) [(0x43b6319726972518b78453a95052b78a98745a3656011b4034210, (packedPaletteRows 13 0x158088c011d0122804d30069104c10ae0601014b8095b082d8044a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4295aa99b78342ba385263260b648359683b765101541031420, color 0x61994a74535243b835607ab2ab6792732614927051621031450, exclude, color 0x1269887ab7843a1a12745630794a686293a8457039162029310, color 0x94832972b5ba6a786b3732043b67828a6b4396510114a032410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74625304619685a8423ab980265917297a165b5081534124630, exclude, color 0x866772554b31830b165a1b04935768237a684b5102432842710, color 0x34b0a46782931578496198a8295b702ba978397051324534210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31657496644012ab43087b69b9a87305962978baab21231027340, (packedPaletteRows 13 0x118041a100d0096600b22059083c422210890508822440915a00ac20)) [(0x9130809b4565a3a794b8a302a46270569845a1497821231421530, (packedPaletteRows 14 0x1b0813808ba0844c0222811108888134141a0857030b80a5c04998416c04)), (0x614505967647bb3548a374029872083567b3b1858b21231021640, (packedPaletteRows 14 0x1b04138087a4055042e4415210a88854142a0615014a8094b40298414c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x347541665108763492975689ab58492386a4ba9021231025470, exclude, exclude, color 0x84763ba3aa06b679230782a50437b2a67849a56121148023410, exclude, exclude, exclude, exclude, exclude, color 0x758541a46690387590378b293706584918354b6221431021570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1593078460768957369a4634290a54785487192b821231421530, (packedPaletteRows 10 0x2b800d808ac012c808e240105058215b402d8096c02)) [(0x3a78143746706b5908b52395a682059472615b845a21431021630, (packedPaletteRows 11 0x1e022a9015420aa0855012a8051300782134092d808ec02)), (0x514a9b8546601357038679b34287059648694a527921231028530, (packedPaletteRows 8 0x1a100d00a6601521038904c422da00ec04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x182984b2b697796368a1ba794a017b89ba48756034306134021, color 0x6375386491598142475039a74678597954168a8021231027630, exclude, color 0x4729541688931966872a872039a675375682456031154024310, exclude, color 0x419537665793828746a76a302948658a64123a8021431021970, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4857664904a980273a639a83a072492a3497875121631021460, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072815b6237a836994a0b745669b2a05837958a65641193034210, (packedPaletteRows 11 0x56081e90154207a020c481a0885042380913082d8084c02)) [(0x628b764515982795348a0b9a253086a19a4971850901324134620, (packedPaletteRows 16 0x6c2036081b0045410aa011c842a404f14078883c421e208703038093b082d8096c02)), (0xa7b31583028b8a196270b545790437568238b6745641162024310, (packedPaletteRows 16 0x7e0056102b0113804ac013d081a821340439105c48261093044b8124c052d8092c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09271530a868743a8234ab06b4976083ab953ab88912291b61720, (packedPaletteRows 12 0xbc044d081e80892205901244806220f08438282c1092048b012)) [(0x07582563a38701349898a735b4946b18a7037ab46912512042150, (packedPaletteRows 11 0x5e020aa00f4809a085c420a205305048224410a60293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07985031486443857654109546795b63a293839212271681740, exclude, exclude, exclude, color 0x02a7548478b362a1360456425683b07a83ba739712b51061820, exclude, color 0x538104989073b36788a4994546b239502376579612251061380, exclude, color 0x05861ba870a3b4830a94724595834a2b19a3549721951321870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5b9978546160234a63a04897536157828296a450401234125630, (packedPaletteRows 13 0x17a00ac205602230047410b98014882e421120298a04c42262083042)) [(0x957ba8b546160324a6290487857615783b7a39450401324135620, (packedPaletteRows 12 0x9d0056402708078209c0415042a2805110a8845441060857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0287a497652098a323967a5a9645a67045a3865131741031420, exclude, exclude, exclude, color 0x0427b2958a3885b97805332784207b74b359265191145032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0647250a1b98632b740139a495693704bb3597168912251347520, (packedPaletteRows 7 0x56022f004d4807a082480ae084b024)) [(0x0b2735868a5807a2163a79a4996573a806395b184912291016520, (packedPaletteRows 8 0xac041d402e9017410ba021c500e2407108)), (0x0b2895a414570672a93164347763ba490437581b891229103a520, (packedPaletteRows 10 0x2e900d220a908344826211310278422c111e0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x63248694a107a8279058387a358674598643195012251714620, exclude, color 0x4b9271a6919571b47b6a892063b7a9357b4a256031234024310, exclude, exclude, exclude, exclude, exclude, color 0x0285a17a76b5339ab168415637a09873b6285699125b2082710, color 0x5089083a427486b30926a647b65a90483a58b49121951b61520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb7896a460313287552b46a2a917485960a435b789501523134720, (packedPaletteRows 13 0x11a00bc205e082f01178047a4055009a6005108688154108e0603024)) [(0xa5b81446098763a2279534957872a5690328591a6b01423135840, (packedPaletteRows 12 0xac2056020f005730079105c842e404312018840c41221091024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x531684669484731547b93b20895b637849532a7021127035810, exclude, color 0x5130646886a74248735a456a3854b0738415a97021721531620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x32659a4297a20789350a68928764059a86348a656511341031420,
    color 0x263969a145308854a758764974572691a1a98273a801123036250,
    color 0x954a3285467092816707948a687205a933598a626a11324034510,
    color 0x26375821453491a7459a7396a80476a92a7894655901123038410,
    color 0x0475a25826a396899a708338a843690a579234566511142032410,
    color 0x83776261453152895497a6a48209465789a845736901123034210,
    color 0x0a5913648768a9a46849a0727452739a058287965631251021340,
    color 0x8329534a45741a6789a8239a71780694525946876001632125430,
    color 0x3949581a46104753635089a67028659478a749527521231026430,
    color 0x82940a47a36728a99385066540762a8343a458975611129034210,
    color 0x357028764604a52891a23094869970458369a5676a11321437520,
    color 0x6aa0539645174923583890a48975168722478a567801234126530,
    color 0x639254a7461703a7895326a8170265918259a8648901534124730,
    color 0x85176045460283a1974a657a9a637598054893723921132024810,
    color 0x94851057786a273809a2566a9376450984386a975621341031420,
    color 0x32789a46601a57622a4539948164759805a396788701523134620,
    color 0x763850366107843529a8419784a954273609a7452912251041380,
    color 0xa8861a974554027453974586358346782721a6936301231021a50,
    color 0x368920765a0384713978a1565a49367809825a646512412042310,
    color 0x269750a1376895840836a774385976034a3462794912152082510,
    color 0xa88693154563a72453a876697274068591467a527501231021430,
    color 0x289a91461356217874836a597370658928576429a601a04324013,
    color 0x2970413a18682163967a05a590a85637467538a25641752024310,
    color 0x6a249546830a2796328a751787631598095837145801524134620]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2192 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2192] treecertify1096_2192 (by decide +kernel)

private def treecertify1096_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x398843a17560775469018693b9524609587a74855621231021430, (packedPaletteRows 11 0x1e0226804f22048a05c421a0845024a8094320298414c04)) [(0x0b59287641430789a41a578389a37498a50a78b95621251031420, (packedPaletteRows 10 0x2f80175006a405d082e8207404289034241a1089042))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4a279a281806978451576926985694383487a56031351031420, exclude, color 0x493a5715a3982749a89756897014658a875a356021243031420, exclude, exclude, color 0x712534489940837593861a2697b608524946505201531621430, exclude, color 0x964b1b842775948019682a75385490b787b9556231351031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x635a0698a4108983481359a773424975360ba4525721261024680, (packedPaletteRows 9 0x74803a0154c02e4057042b8095b202d8212c04)) [(0x0673b5a93aa8954725960843846762340a14372a1921159026750, (packedPaletteRows 16 0xac205d401a900d402b9802480ae2817120b88844422e208f08478223b202d8216c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07329798639868425a703a7584105a794a95856151243031420, exclude, exclude, color 0x74507948516891339645107a540693522985a63821271024870, color 0x82ab675176b3152958647465734a85b128b7a9504012034a263, color 0x04a4a665339077385946a97328759160869a256121274024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a3498b5a3966279a2831760b173701a89962ba5641246021430, (packedPaletteRows 8 0xad005e2022901140248903c211e0885014)) [(0x0172958853693b38a738794a05476a078122a45b5641215024130, (packedPaletteRows 13 0x178209a805d082e440721079014c48262113104682834111a0857024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x218329a5840b7862479512b6953679589b45656041361031420, exclude, color 0x237b9689a76a185402973ab9541b6975a74b656041612024130, exclude, exclude, exclude, color 0x012535b79323918483a76058746071b2b845956941285024130, exclude, color 0x0a34a9859395725838703ab97827a895b827956141241021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06743a8958496a7924160785b2928754069845725631531021430, (packedPaletteRows 13 0x15820bc0435200a808d402798054880e2407108184814112a0615024)) [(0xb6a22a617b3474a78501869298b8514a0b774b855631253031420, (packedPaletteRows 12 0xbc204e021a840d4046a0124882a420f20208884c42221087042)), (0x0a37478b41650789421a987b295834b79a098ba35621321031420, (packedPaletteRows 9 0x17880aa8055200e441320248a034141a088d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4282a5951a07379a8179b25b9387492a7594856031831021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a6837b73827043585496a37b4816345980964825921512026170, (packedPaletteRows 6 0x2f01155001a024d008e2103024)) [(0x0a874851377806ab956b7418349264a5970b346a5921b21064280, (packedPaletteRows 10 0x6901341069104c840e210510498483c10a60613012)), (0x07a85a96342709434567893a34716345a8085362b921812025170, (packedPaletteRows 9 0x15a007a400d0116601520258842414060489012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x03974b635289836614937b43159740ba4b85279521612024860, color 0x895487415a0663521067b2740645b8797683a69132123035810, color 0x5387567348153608b7a24948067453a12a45349a21612027580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01346729268736894a950872b5aa984b01384b565821316034120, (packedPaletteRows 10 0x1f0417808aa023c880e4057108484854212a088f024)) [(0x083b652426873a59594a0b7294a1ab49083a9456b521316034120, (packedPaletteRows 13 0xf8206a803d082282034048a013c880e404d1205848541086048b014)), (0x63982544a36841a90786a592b9715986074567837a21413035120, (packedPaletteRows 11 0x360803020d8083a1014c0164045140088814422a0895042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8326844a02139577a08956294a5167845698369021513a34120, exclude, exclude, exclude, exclude, exclude, color 0x4789a21590675983176a22563605a74989a65a0021341631420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x412657a9842a9876323098425a79638a716a59675601314034120,
    color 0x37a15579710488236446290a359a0964571543786821628031720,
    color 0x48315567213a828679792a53697a0746951943765601248031420,
    color 0xa42795886a50737a1786042598404165983364896521312034a70,
    color 0x4732586926837189604a2795a951a975368859735601214034120,
    color 0x478a84536a05763289a016392597a129058a75645921314024830,
    color 0x073548614989a98a757195033a7a2508746649585621231021430,
    color 0x065874a842276915429506a79a813795068a87535631314034120,
    color 0x82538196a0732179049a28657a5974051836a5975641326034120,
    color 0x6347085591389a47831a53760272a80627a596549521421041830,
    color 0x03257896418a49264a187a0963375968072a96755641231021430,
    color 0x0a8924698732a63278720a89a5774896053495765611641031420,
    color 0x0a85384a379209762843756a67974659a80426595611312024130,
    color 0x83426879309157820756a4239a5a4108569745a85621613034120,
    color 0x328961587099715a24970a68a820a68913565a835641324034120,
    color 0x842943537a6391a276a5980473728178a5696a825601514024130,
    color 0x471983465994076852032658a16a0691547357645a21123073920,
    color 0x82632577a9456361586832a95791974380593027a801012407164,
    color 0x2345098784503a646a71598389a9687542035764a412123069210,
    color 0x694a247857512a3673520a8997834891a76a38745601265034120,
    color 0x68540465a05237987598143a869492768503a7969712123034210,
    color 0x12a4867590528769038a2165796856094a73a5895641321031420,
    color 0x830929816a72756a10675289a2875a460833895a5641341031420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2306 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2306] treecertify1096_2306 (by decide +kernel)

private def treecertify1096_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x746893ab1a650142b8a089147639b0b68a3276455832127073210, (packedPaletteRows 13 0x178807c10560412a00940419104c50262413102b84854142a0254c80)) [(0x2695427864b3937b4a08763b417461a782993b7aab10123016240, (packedPaletteRows 11 0x45201a808d40259802c88164201050b8222b2015840ac10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3786a74ab14985341072546399547a68b568aa6210623037120, color 0x9275374697a863a49416a52a5114705885a4938012623051760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28574685703a3a94bb78a964716b14809a2b3a6119623031270, color 0xa929b48736482570387645a45a756082365a956181293023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2897a293a4075987145038626b84a9851153a749b640123513720, (packedPaletteRows 10 0xf10058081c014500aa2815120a8883442161206c02)) [(0x5b3912441a076ab679807951798372854289534a6a2013a852310, (packedPaletteRows 14 0x1780098805c045d40129017410ba025d008660151208848440c0e0486c20)), (0x392a84779a076168ba2038596abb7684151389464840123613720, (packedPaletteRows 16 0x3c402e00a6808b40219102c808a221110858815c212e0885030b80a2b20098416c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79a3b0b3a6078b908195a51a9028768a792432b125213583710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68347531740865a2340a19569a429a748a268947b910126783210, (packedPaletteRows 14 0x1b10114202a023c481e21151023848541096048701438091b202d8204c02)) [(0x3278a53b539086b71486097549b06849b78459b35612127043210, (packedPaletteRows 15 0x5e200f01155002a101500aa601514068900c442a211510218483b20298214c02)), (0x264539783ab769820a364597765427a511974a38a510123014260, (packedPaletteRows 16 0x8c405e100b004d4806a102c80ae2807120484204142e0897042981223202d8216c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x42315965a708a9676019589704967a987635456312125043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7526173924b386839a046ab792a94485613349a88a10217067120, (packedPaletteRows 11 0x5e1016a0134805a102d040a6013084082824112e0849024)) [(0x356927385404842381176a529bb69a83764974a87a10215065320, (packedPaletteRows 12 0x8c401e102f0115404298024881a4057108a84204142a0483014)), (0x25ab1767848346932b076329a5b4838651445ab89510217037120, (packedPaletteRows 8 0xad0016201b040b5005a405488124041050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x97ab8387506789231b0695a5ab2a385767542b5130219623810, color 0x56924a8a762736510a78254a477864ab45673380132310b1620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36a72a5549067b95864097519547168438a731461820312432a50, (packedPaletteRows 9 0x7820ba104500aa441712028815c0c1e0491012)) [(0x36269838ab0751847b480263b92724869a21b6475451315072130, (packedPaletteRows 17 0x78800c205e0226a00d4807a025500a66009210a9014c50262409110988104112a0855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x374845a7805864a37523469919278a862a1479a210316062830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2454183695076b2438902457ab993a85b73b854a8510217a73120, (packedPaletteRows 13 0x5880ac04352012808f402b9105c482a210310238483421260893024)) [(0x27b91439ab0865273780245a469a6374983975466b10218a83120, (packedPaletteRows 11 0x162013010f4803a085cc0164417210b9010c40aa088b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa7464358a07698596035a348139874635a14785210215973120, exclude, color 0x56a87992378751094865a3414876927956a432a013215043710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x367989ab6778b048ba72945694381621b48a3a8120312024170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x039215a76b75468227450a89b56489076867b941a913231041350, (packedPaletteRows 8 0x8c011d080e8057108888114240a0285012)) [(0x39687ab50411953285ba9467465286743b247891a710321038250, (packedPaletteRows 10 0xf004f5002a0234c01a440d20248844424020a17042)), (0x2b091a459477a523650a84b94653768428397ba1a710231821350, (packedPaletteRows 11 0x1600ae840d4103a02348426280d11068284c111a060d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4638a62a39a9502b4596797b7365ba852a71356110472032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x20793265a9658741a94152a806636475989a5743a810318432710,
    color 0x93254517340571879218a9658a629584767a8943a640123083210,
    color 0x4368274a540789a72310a9685166985479a863457810213523410,
    color 0x123a85497698249106a1748545657a4396493a727a30152026310,
    color 0x2436327a46986517480795184675465172aa89538910123053240,
    color 0x892638167a05771396302568a495798412a685491940132542730,
    color 0x203642398a6577598149560259639786a7a65843a410124813720,
    color 0x967134395077a28118074a65348a5789325836498602126a53210,
    color 0xa65847987435a71345095a6342648286791263989310213026750,
    color 0x170a48276465783a795814a90692158433968542a420316532710,
    color 0x13529863850576719a401968a644978522a675438970213423510,
    color 0x38960954567067242134a958a4154386069583478a12217073610,
    color 0x592a80976073268441a62857946756890a6351490813231451320,
    color 0x184255360682a761740a2958957a1879689a764367302139a3120,
    color 0x02a67a59438733a74925486a01492587469574636310123915720,
    share 0x4506392a4778623a7b8205a9b4558ba97b9387469710234185320 (packedPaletteRows 0 0x0),
    color 0x9347789a54065697a451637854a126854316524a8a20123013970,
    color 0x372572482958346504519a6369a48697293a8647a610173012850,
    color 0x18753a94726a3725093146a89188459176498215562053a014230,
    color 0x877426554a8634a70816a495a5452678332981679610321031240,
    color 0x39a2927695778541024a51898466854a743758a65610132042310,
    color 0xa22389540767a16434890a528954a38961395a475861217073120]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2308 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2308] treecertify1096_2308 (by decide +kernel)

private def treecertify1096_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3149406879698b8645257093b15a087452673b480621213523410, (packedPaletteRows 15 0x5e082b0097420aa024c882a2095084a8223410aa0495014a6405308298216c04)) [(0x367b409a948479a24525a83b01510985a6778ab90612123513420, (packedPaletteRows 14 0xf80078808c2035401a900d4106a015cc02e440910448813b201d8416c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3256685740479a3769a0832b40359861a74659a112127035420, color 0x01368494a5462752795381ab8a6759103596458a12423013620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024a39b95689442178157806b783046596784ab25631712023410, (packedPaletteRows 7 0x54881a404710278425320298414c04)) [(0x265b83a731109a897b9b7a51407849a3239425785641285024310, (packedPaletteRows 15 0x16081aa00d4806a1035041a808d402390104410e084101456402b081d8094c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3748b528119a478a13a7b6b0a47852a52b73856012543032410, color 0x024958a7646739b870452b3816b0a96b8a4137a112324038620, color 0x074aa98519436872357a96389425a0972563856112847032410, exclude, exclude, color 0x045887a6a79417a1b028573874b06aa264b5756231315032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x481a098b962876ba723958011307b5986972364b5653512023410, (packedPaletteRows 13 0x9c004c40260122804f210a9013c240e108f030a6405304298094c02)) [(0x380b197a926ab47a2569017357b45609a943265b0612143532410, (packedPaletteRows 14 0x2380078407c0245402290114208a08450122804912078424c108a0296c04)), (0x0345a671b79a47232396087a48719a05469a4135b812523056120, (packedPaletteRows 8 0x6c011d2022809530088824411220488c80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3684b6967b82a27354a89574198a6019a7836a5012423037120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4035190975a07864732376a185578642b90b86296912341281430, (packedPaletteRows 8 0xac2045082e4057102a82254108a0617012)) [(0x4085679b96a087386418530ab259b4572a62a3693a12341215480, (packedPaletteRows 9 0xf820ba4005011e441514018284c11060613024)), (0x40357b0982a06835641b6753895264859b068972b712341912430, (packedPaletteRows 12 0x9c4056101ea011420398054501e240f104182854112a0843030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4260b7975185b571969b132a5361b0473567479012429346520, exclude, exclude, exclude, color 0x34818597b70b845a7b7615252a0486b36ba28a5012341231470, exclude, exclude, exclude, color 0x4362b898a8b7738ba7592a151a4076536741ba5021342132480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a972456974b0b41681620b857576583982b49730501312832410, (packedPaletteRows 11 0x1e802300555006a4055082a821540299103c41120897024)) [(0x91ab037657378b389a2a6594014853a2772534985641216024310, (packedPaletteRows 9 0x13880ba1014842a4057120088244212e0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x85497b24606893874012956a60871415982477b321315052830, exclude, color 0x8a4729629b397b414807b2a5931a8673b8a192a001432186340, exclude, exclude, exclude, color 0x43a89b7a3769532b709541a579a0b2124739620061254164350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x093a2a6b968b0741531b7a56568543ab0a537b644621412052310, (packedPaletteRows 12 0x3d003e0826a0174807a104d012680511402881441422084f024)) [(0x0982a76b5369b27193150826738296057436a5795641514024310, (packedPaletteRows 14 0x2f10155009a4044c0224411202a8a054482a221510448815c242e1087044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0b448b752397174895803928a04b578375a4256a12513032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4828306b9717993773695a085a098254b65274810612341512430, (packedPaletteRows 10 0x2f10158048a4055010a4215104a8223410aa048f014)) [(0x496830ba9217aba883b2570952079b54a75a94810612341512430, (packedPaletteRows 10 0x2b1011410398034881a420d20238903c40a21211014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x41833738979a9585ab721b207b5839a7b25385602151a024310, exclude, color 0x0b9643a38885b352869ba52459ba60496285167112341052430, exclude, exclude, exclude, exclude, color 0x435278a740968a57059482bb93605871a79535b121314034a20, exclude, exclude, exclude, color 0x03957654709b6156872935839b46a0628795bab241312032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0168b37a890739b624b5976153564978097542b84621432052310, (packedPaletteRows 6 0x1e840d20288a05c412a1215084)) [(0x3768140b29aa429790a258b654508a6b387936510612341531420, (packedPaletteRows 9 0x78207a083d0122805522098884c24220853014)), (0x023a4a9976b67b831356870a5b570a8928b671a9a912321051430, (packedPaletteRows 12 0x8c0125400a84054024980245012240910448815c211a0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x36594180981798603521aa2470965848a973656712543032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x257700493a0586943182947a814927680a1827464a36315652130,
    color 0x97423588560a77a951860a426a096724336274894812315036710,
    color 0x2657873a92384196109624a759a34675837849654601412052310,
    color 0x4803a986739503a176126a4589579a58320843a70621214524310,
    color 0x24a8837a36159975a267a98356980174574956313001243156420,
    color 0x03684898147564252a741906952a068936753248a913127073510,
    color 0x78953a45164927682a68790456309781538495714001234165320,
    color 0x95a87435790486274a26390a51430a94758375648a11216063720,
    color 0x0a8274a651190a3795246197584784a20985437a5631235024310,
    color 0x072565aa4673989a7329450643a409527983476a5611216024310,
    share 0x94260795837067854183a759a65a498203a658428b13217023610 (packedPaletteRows 3 0x1680270813802),
    color 0x95a77468048268933025179a54390675881739566a12321051420,
    color 0x078364566a9a819412970a85934a59076795a8435621312032410,
    color 0x6548076a4837a83159903a42567269850a1295875912413032840,
    color 0x6990834a85067571861243095a40a48272a859467531216a23810,
    color 0x2985769a376a318a34172489534508976923a8754601412052310,
    color 0x964758364508625920a87943a7540a98183714563912126017520,
    color 0x8275a7698a3179a4691824a55345978602a698574601412052310,
    color 0x4589987670126754032a5468a6a10583934916575812324039120,
    color 0x7a49a346a808926120598167605867943923854a5613152023410,
    color 0x362989376574a856a720381951450a87682a74957901342152430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2312 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2312] treecertify1096_2312 (by decide +kernel)

private def treecertify1096_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7ba5a364b80652564732754184b127468a96427a9810123013650, (packedPaletteRows 14 0x1f100f808ba105d042e8097402a980545022210709008221c04a5900ac20)) [(0x63aa4201480785341720975695a70532694b69488921138752310, (packedPaletteRows 13 0xd8806c041d0092600b220a90824422e2057042b8094320298414c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x428793317a97756531682965034652978645965120148023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3762472706495b3069b529685490786383947ab151231051420, color 0x45576a436a13846736942825091b587aa64b897210723035120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4635327865b7a98517698a75602a8b9752894b53ab10123013260, (packedPaletteRows 14 0x1380098804c20260213008d42098905c1402088301418091b20298092c02)) [(0x37252469468b7a394b78966750693a45119a4b62ba10132012370, (packedPaletteRows 14 0x2308078027a403d0816420b20288a054480208910424818132021808ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x368921ba428764a98719b5072a98b37a45b9656120164043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6408a7284a53bb2361263b879a815b3798a375647b10214564120, (packedPaletteRows 12 0x6c04360112a011480a9805c882a2815120988454408a120b050)) [(0x4685236a6513b92b4a723ba15a70ba4376537564b710421015620, (packedPaletteRows 15 0x46801310138209a103d0422601122089084480a62405108784804111e0613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0426839745691568735980489b40b89227546ab731215023710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x174291637805468a9b238a9189aa89627b39a7865640213023410, (packedPaletteRows 9 0x3808bc0135082e8049220490104112e0845012)) [(0x2b93894675056417a5a16b791833798627932b455640215023410, (packedPaletteRows 16 0x2c1045401a9017420aa0844c01e405112018844440aa1207084a82804110e0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x87254842963986295784ba4907584667b439a5b130231067320, exclude, color 0x679852a2805613a8445765494a6852276514898310317072130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3946268698087a595b2367b74740125891539b488210213753160, (packedPaletteRows 9 0x178085a08248812420512028813c212a0615024)) [(0x9a3a1b9748087258472a5b5ba82045693b7586496510217423810, (packedPaletteRows 11 0x1e802710138409c0455012a804730039010c422e0849030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4675982837865102459561907256483289746a9013213463710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45736b3285b1aa54b188a10674895365438a27b120362024610, color 0x35739678a76b82b68934560985b6177168b25a8120312025130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2874548408635a92192a57a79690357849376a48b610231571320, (packedPaletteRows 10 0x2b01074206a022c4216204d084982134091a0283012)) [(0x3a7b9ba20868952313465a465540897626a8914bb510231641830, (packedPaletteRows 11 0x3e800f0113500aa023cc01e440f21079014c5026210b084)), (0x18522b6ab98971837a9216465035497a8386a7546540231014320, (packedPaletteRows 12 0xbc200e00a6840f4103a012c8816420512078485c14020897042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x43271a82a6a3978559218a96508729546895a4736510143032410,
    color 0x21698a7a74a793624926185460384975a81549676530251014320,
    color 0x18482a5769a739513857931a3a90924a876237986340521014250,
    color 0x38094207450579a7183986689529a864016a8547a721137462530,
    color 0x42197a53588732961689435a9a634297598532176300061415204,
    color 0x745aa629a19837652135893870926a34794328765610645032410,
    color 0x41875a6a293892981474965a1a895728a616a7186300640510245,
    color 0x3a248939285077816205946aa7490384716785434561215063820,
    color 0x3998186627a437134a75894a70549378687a32945620612042310,
    color 0x239508684560792a3a7985a854769a58056783427a11213023610,
    color 0x7631946a8510278359a476a9848a5691224397a86310207524105,
    color 0x72163a388942a3876704254563895604a9467a385001152426310,
    color 0x92642a8783054a6751389a725964a576891473658710123093420,
    color 0xa99070437606524568438a7158946987065813498a12123713620,
    color 0x94463187960895a82763987158754a69223a7645a510213023410,
    color 0x82a92634615314756a194335a085439677a348659410782072810,
    color 0x438a791a8559127817496a654046a783537a56925620132024310,
    color 0xa35997a63762698172158a8a50258497665872a34810123035910,
    color 0x6a821487075a5874105a692497290583436587425093136462810,
    color 0x19087a4992327a868245094657064853a6a439875831162024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2320 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2320] treecertify1096_2320 (by decide +kernel)

private def treecertify1096_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x314506986aba829698b3570a7546037594245361ab21241023680, (packedPaletteRows 11 0x1e202702078081a402c882e2813090b8225c10920248c10)) [(0x4597069137978b43601a5b32354263790a8ab3178a21251026950, (packedPaletteRows 14 0x1310098404c082601168415402791034842a204d09098215c091a0250c80))] [color 0x3a5069458167956b4185a028b42865a9793a66a721231028340, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x037b435580a84854a9b329482614795019347b9721213027180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x085b76864397424612078ba954293805638749655631157023410, (packedPaletteRows 11 0x560222841730029105c80aa210309098285320298094c02)) [(0x034a69b857297782150986b284823609797b64525631145023410, (packedPaletteRows 14 0x2f010d5003a401d00aa600f220990134501a210309048125320298094c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x784397947865a456103a8156946725235a84750021213623410, color 0x051894a4627a649019a39642a39056983274556731157023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a16097647238543473a5102ba43056a479743688521152029610, (packedPaletteRows 9 0x13a009c404e022aa00d480aa105c420e108f042)) [(0x768a09716424837649315802b34508693479436aa821152029610, (packedPaletteRows 9 0xf8807c203e0217008b40439104480ae210b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0937694358785852609b36481634809728394a9512712076150, exclude, exclude, exclude, color 0x0288734370b7615a37684a43463b5a808a64b69512621015270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a025094977689652716380a156875a29683a495b041213823410, (packedPaletteRows 8 0x3c402d402a901342058a03c10a20485012)) [(0x93a40756392b4b424a67980587b78596b15863725621513023140, (packedPaletteRows 13 0x13a008c044e00ae84074101a0154c02a4415202088224241e108f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x23a459836607a9b613b58156b0986a59a68429b041213823410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3250ab638b047981769858959b58472048b69535621613023410, (packedPaletteRows 13 0x15a00ac4056102b01158044c011d401e8409402290134212e0a13044)) [(0x06a489535b794479170826b2a2847605997263855631513023410, (packedPaletteRows 9 0x15a00bc043540226015220a9085480a22105024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4b924785a8a26615ba9198205a6948379a65256031643023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0678b894a5083513a64579596249768a0367a5b89721413036210, (packedPaletteRows 12 0xac205d40068217300791054502e2217108288214110e0845024)) [(0x0b688644370542263a754b94a15826ba0731b528a921513036140, (packedPaletteRows 6 0x2ea00f40259103480a22811108))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4196a47870a850b2859b5703584a76284756a56321312032410, exclude, exclude, exclude, color 0x9806a25a8b2393697542ab5847658047b59387b121713634120, exclude, color 0x4970585706369147a251a9a563784032764588623141202a310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x47265489388a5410937a528933a695478273a5965601172023410,
    color 0x093847a3457a68a412690785a592948607a785935661213023410,
    color 0x07383579a487049226a398a5824a97560698a4275611163023410,
    color 0xa726395973507503618a9465489401267148726548211430632a0,
    color 0x072589a48303a818379256a95246a8750675924a5641163032410,
    color 0x7a830974962466543529470a985a0385976263585611712023140,
    color 0x83a73689570a44952019a68716790a72472865936451213023510,
    color 0x09753a49348704692658a7a86248976a06a728435611213023410,
    color 0xa03576068197865239a7144928374a65016473a80421521853620,
    color 0x0a97a962850483732a581968734785a6029584765611342032410,
    color 0x340a42798695a8921608a71564805a793a9832456071312532410,
    color 0x2a467538715963676839150493a04893a577583aa512421041260,
    color 0x8a26479543675964321509871564879a6795834aa801213023410,
    color 0x761803534547a52380a4276949587a043634a851a921126068520,
    color 0xa58624763892639a1435a81894965a80254308797a01013204612,
    color 0x4aa436873859726217a98518727596a8085964735601213023410,
    color 0x08a384559673761027648a64959a064837a682594721312932510,
    color 0x786399748a726a1028a395a250394a28639a28475641167023410,
    color 0x744a5695a8097a821093761560697458a27493655031213623410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2336 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2336] treecertify1096_2336 (by decide +kernel)

private def treecertify1096_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x59bba14294163a92426a8b3578904561789385678a10253034120, (packedPaletteRows 14 0x1b040b8083a015cc01a440f108a882544082028901276401b08198216c04)) [(0x385926ab81a673210297543a4971479ab567a46b5610253034120, (packedPaletteRows 13 0x178808a805d202284114108a0245009a4403044782104052d8408c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x53641a628123975742a367a904561789a78659b810253034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x425934a67b812a79b673a8a850b76a5427a35b295610143023410, (packedPaletteRows 11 0x260086241705088223c10ae060101456402b08258086c02)) [(0x4978063b9a6235b718450aa58703a658938465a75621274024310, (packedPaletteRows 16 0x4c40560226a0174809a100d04268043090b84234140e0843030281253202d8096c02)), (0x365247a1498b7a91739a25a9602457968982b3765610b53023410, (packedPaletteRows 13 0x7880bc10560206900930029102448122057030b812040529840ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x794465215ba93623716a8589061879453a78985120243031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2389a75b797854162798ab45603685b7469483255410132026310, (packedPaletteRows 17 0x17880aa805d200e841530069015448062215108a882544086120f042080a5320298094c02)) [(0x1394021785aba6836a410994a608942572a498755625163034210, (packedPaletteRows 14 0x1f100f4803a101d00a242171208828541122061702496405b042d8096c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2763a7569942803452a89a594587a6785463189110623015720, color 0x033a6994a1b532801797a1679b302529b54a656415264024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92734b857aba274618902ba58b9053789b6365746410621518720, (packedPaletteRows 15 0x4e802710138204a8005012a4415120488424410e204305038210c0c2a0487012)) [(0x25a5638b4a4138247a09251b86b0b4a8576365749810231b16320, (packedPaletteRows 10 0xb100f8106a802d081e8215220790854809e220f090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5684b4812a36787291a05a6b43ba7586375647b012731564320, exclude, exclude, exclude, color 0x9472784b854396859134a764036589275638b3a120351061240, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28194236579315790462587aa78b796817845a3956301a4014320, (packedPaletteRows 9 0x58802c101602064057104b8425c112e0481014)) [(0x73892745b94146b50146379aa39b687959813a6b6520521013240, (packedPaletteRows 13 0xfa007c103e021f004748089804488224205120b8821440ae0881014)), (0x187943698a6371a20a938456a39b76a812461a975620724014230, (packedPaletteRows 8 0x1c04254022805710498425c112e0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x90a863345658773892b5aa8551879021a5946b61203164a2130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x873a13b974ba197504615b6544359ba6724b57395620162024310 (packedPaletteRows 13 0x11a008c4046082301118048c015508066007220a8901410aa0601014) [reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x49368535b02b68a7a3489a898a149b5094ba656121362024130, color 0x157375a9472568181676890486753986394259b420132024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a0639483459576938274a4757581a6401463875b810219763120, (packedPaletteRows 7 0x16800b1015500aa011c420e208d030)) [(0x2b069a53a858276837294a453739146501463875a710218463120, (packedPaletteRows 12 0x2c405d402e90174107a025d00a6601312048844c409e108d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7442698b9a9a8328ba4056ab05b418698a5b656131253034120, color 0x80234925b57567328494b5945136801364875a6610217873120, color 0x7493858139608b71a645396472985326a4759ab12012a043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2691174a8789a307a8912b456b38a976439278a65640132024310, (packedPaletteRows 9 0x5820bc025d010e8043120b8825c212e0881014)) [(0x275b63a4985a6914b07523a64039164783921b6aba10532421950, (packedPaletteRows 9 0x58206a80450802808f4025980448822240d110))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0773b692439bab5237a06a855910b6742547964161342025130, color 0x84517a2597642294b63a43360594876359b717b010231861520, exclude, exclude, exclude, exclude, color 0x798195ba3961814a97b45603547ba6827ab6556240132024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x95a8092a61372498273a4506856406587a937a686411243035120,
    color 0x869a3a7a187273412795485460648739a93284a64510192026310,
    color 0x27368179a4559a01254896a496983574a38a46274710632028310,
    color 0x7629a3a5a283a5019548764565389764a96483528410142029310,
    color 0x8642a392a99594787108236a67405768439365743410251a71520,
    color 0x1569534946a367a90743a15883607584648a21697a22971081230,
    color 0x2694756a8718a12318a29757803a9486539854766540231014320,
    color 0x2678359873442a037526a99a7a1865974594a1786510213043120,
    color 0x08562a978a29434a7209516453946a078935a8467511231046320,
    color 0x27718964a19837085417624566394875a84265395a30152024310,
    color 0x863a27853467925a021458969434736958a56473a810a21014720,
    color 0x596182a976313a470437618546579546a7a85469a520123039210,
    color 0x698328937aa4a1670825167955473968a92376847610412042310,
    color 0x6719835a8579a281a74196456034a6578348a7255620132024310,
    color 0x47862833415675092547839a76591874a7251946a810392062130,
    share 0x0b4a7356653264351284a792a29465ba0a67b149b410531921630 (packedPaletteRows 0 0x0),
    color 0x476599863238a1049781a5894a52748937238a965610126034210,
    color 0x4918a3a4971a63089761a2654a379568484637255620182024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2368 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2368] treecertify1096_2368 (by decide +kernel)

private def treecertify1096_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6150956a56804378424a37b1959ba71ba6024736b421723031250, (packedPaletteRows 11 0x36100f040d808aa40445012120f08488284411220849014)) [(0x468a097b531752856431ab84097930b89a5982a65623421013240, (packedPaletteRows 8 0xac805e201aa00d480a9805442060847014)), (0x6a570461393b92734845173a0689a016a599526bb421723051270, (packedPaletteRows 8 0x6c0455082a804909048281c10920289012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x843785516054479a0261978296708a2569a849a132134026310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a50b2686910737841679a82b957518496094a3b4831623035120, (packedPaletteRows 6 0xb01154207a022c841e108d012)) [(0x34b7869a952706492507368a85210a4857998a655621143013420, (packedPaletteRows 11 0x1e201ea009402b98034882e420f10878814c10860483014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa7367042b56754a914563b3808a167b253ba885102435621740, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x094365173818453b257a8906b4767b01923a39b48912258027150, (packedPaletteRows 10 0x2f010d404aa0124880e2807108a88134211a0883042)) [(0x03a468b73298068215a978b484927b564a0b5a165912651017280, (packedPaletteRows 10 0xea00f4803a081d010e8049300691024408a0893042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x63847b498079a7636054278a2051769819387ba912213023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a91938428663ba4849605a175b3785609256a9bba12431025340, (packedPaletteRows 9 0xd820aa022d0086280f10818814424220611012)) [(0x3a879644045263b1178a059465b9b036a5257a86ba12231927340, (packedPaletteRows 11 0x6102a840b402798044881e210f10498420c14260483012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x30278a75869a683b39a0589ba6b0972865147b0112235951630, exclude, exclude, exclude, exclude, color 0x57246941678b1637a854969b38706951a358290021532812340, exclude, color 0x06579b90587422695a7411aba7b961307a62b4b321532016350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9450774b3a5a8742209648718291786905ab58436b31123019520, (packedPaletteRows 8 0xaa101504128095220a8905c40ae0857012)) [(0x9b5071754853684282761405a5960148b7a2487b7431632061350, (packedPaletteRows 13 0x138809c204e082702158089c025d202e8405402890854420a0847024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x035791a82613627968a42703a8554709816684754691243035120,
    color 0x3a6028649787aa4994351a0765310972586524987821134056230,
    color 0x3420956a0752978a716a8945a868a527940987a36514123043210,
    color 0x0576983267317a7395432a098158a8a9240674659412451012630,
    color 0x9558736368a0978a420317a5461a440a158645824221723013970,
    color 0x34510a6457a89928476758037920a189764654398721623035120,
    color 0x049a83787a765546519843024a1237048a63894a6912215023710,
    color 0x37601384457298458a07659396a5094687274961a812231521430,
    color 0x2a5077846343584697368a02a920675981446a958411523037120,
    color 0x396a2571a875498241467509a35766879a1249388401123036250,
    color 0x3a4087a634801a4976278931655956487207594a5612253023410,
    color 0x8a4372a6930651576959078aa845046a781968437421123013620,
    color 0x74a47195390a88562057381a95a68a07529365748912264024610,
    color 0x189836437a1792a5a258047364945978a1627a895601352024130,
    color 0x360638754502479590a8147389a5704698271986a812231421530,
    color 0xa435a67296325384427589a158613625890789268901147017340,
    color 0x70a269844582754110a54638a95621750a9589a78631723039240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2562 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2562] treecertify1096_2562 (by decide +kernel)

private def treecertify1096_2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x95b78642b46098637207385114b3a8071b446579a312239014620, (packedPaletteRows 10 0x1f20138809c102d2016840b40489105c809e210d044)) [(0x053946ab8463b263471739087a84780695a8b5a4ab12251021630, (packedPaletteRows 15 0x4e4026a0174805a084cc022405312018884c42262043090b84224111a0845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06a753823b196489723709b1b199b7068871b4565642243013420, (packedPaletteRows 11 0x5e021a9011402a98054882a404f14078840c11220847012)) [(0x0b63542496740a87b989b75323697b81617598625621135012430, (packedPaletteRows 12 0xac101d402a8411410ba0134882a241109048424c112a0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x276136845b08594ba49367b9484509762368b7455710213923810, (packedPaletteRows 14 0x2f01058027a4055040e804311018845424221095050a81844092a0295012)) [(0xab530867540854a71793686b12354a7608637a429714218023510, (packedPaletteRows 13 0x15840ac0416012ea017480ba085d012e804730059102c808e2105024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa72135645b0346b783957ab6a0784695292478a16510231a21430, (packedPaletteRows 11 0x56012700414049a01148826405710888484414160851030)) [(0x07a6459197b894b1267503b584b90637838b72695621142032410, (packedPaletteRows 8 0x3c0145080e804d30089101c809a240d108))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2409b61a0487591872b6577b85394098673b556341152023410, exclude, color 0x08766981451391b2908715a980b365235987656324452042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b9a117683741785680ba32a67958a06238a29675645143032410 (packedPaletteRows 10 0xb0117420ba021d00aa6013220a8901442061209024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0861a711804537bab5191539875460235b87656724632042310, exclude, color 0x254b58763496762845b791a150698796b852108130432721340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x48731a8562095a57790184a892036a485934527a6512137042310,
    color 0x3960a4180571a548821a6974659732860a238945682713a052310,
    color 0x29707426389584179356a2183658a36705948973a810241516420,
    color 0x01726495a88403974819367a93a872960472a51865a2631012430,
    color 0x8490396167a75528a1a5072a870a4389249537286531145023410,
    color 0x7693948a8965026503167841750a648922357a498a14213023510,
    color 0xa9073094406654a85a1683385268457908164a599712231521430,
    color 0x0a93815972084671639a52a75285769a03925a875641143023410,
    color 0x9a5a4066240512789573298a3894968573157364861023a174520,
    color 0x619439824a8501873535761a7962a5469a7452985602371012430,
    color 0x395430798585a72a96a7816556a81704227489130610243123450,
    color 0xa3862952670585733278647a1498057615864a199710432142530,
    color 0x15a234994783781a7968156978130a794486759a5602235014320,
    color 0x859530746413a62823a57448907946a18a2746917910235125630,
    color 0x68475163076a5261950a475497092584629478538a31123043210,
    color 0x82076746a199847a6a53011980514a86947513685632253013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2576 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2576]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2576] treecertify1096_2576 (by decide +kernel)

private def treecertify1096_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x068b53a1399873b446091a5774627508493a79b25912261421860, (packedPaletteRows 11 0x5e4003080d42089804480ae2217108b88224242a0849012)) [(0x0b9653a7381808714657893ba4927641930537423912265025180, (packedPaletteRows 12 0xac045d402e9009410ba02248426404d12068843440921209030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a327944321908567819365ab5865a2909185a745642381014230, (packedPaletteRows 10 0x2f010f41079085c420a204f09068223c0c22048f014)) [(0x0a584b6781b399452637190a1b7405ab837842656521523038410, (packedPaletteRows 12 0xaa803d202684154028980444212109705048225c108a0613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b73a64a798026417896569b85496a70a4895235621152023410, (packedPaletteRows 13 0xf9003a401d012e421520278a00c441e210f10218484421220495012)) [(0x4958046b271ba7630729483676ab9104528a4176a731532052130, (packedPaletteRows 14 0x1310098088a804d080a805130059014450222111104b84834211a088f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48a1048b7b29566a357801315057a632b27a6b845623614034210, (packedPaletteRows 7 0xd4022841140429014c48260613024)) [(0x4a508376194749302617a59b6279b40a886b4a29ba12731028430, (packedPaletteRows 7 0x1e0422804b30059013421060847030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x652348419078507956aa86075a6491941a7528a321732012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x635478ba0799561476b983b8a25984b707384562a921123034510, (packedPaletteRows 9 0xd8800c2036021b008114018882442061205024)) [(0xb4527689045ab4108693a292b86a0b19435146877931623013520, (packedPaletteRows 7 0x5e102f02178024a405448222091024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x09386475658813a950bb96a380962425a8b9656124125043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6a5241a9086587403a1659879932047a829685477431125083210,
    color 0xa4378642938305a99086275141a0671493a573646712215054320,
    color 0x034a2567648949a737958a02259a0974114873565861123013420,
    color 0x3a640655740419838796a4a97751896a01274a858621532027130,
    color 0x98806346594a7523571804a19307a4869576389a7412215023610,
    color 0x36401874594936679a3508a85805967a22579a817a12231021430,
    color 0x9a587a37051795304695a884a621089a716843724721623063150,
    color 0x93406a9751578365298516046a78023497a58427a412431021360,
    color 0x3a9872a5940597642097536aa26507a9116753486841123013420,
    color 0x648a6302a90784a93809275157014698a938a7165912243713420,
    color 0x635820a2753564a3975842784147930869643721a901192817350,
    color 0x245153746549a8729601858a9698a7534387469aa701132026310,
    color 0x67749a5806734824160789986a0234965539412a8512531021370,
    color 0x63527174864a93725a189449524789a5035829769801136062310,
    color 0x69a15a8570839715a7049887609837a5223784565642234024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2592 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2592] treecertify1096_2592 (by decide +kernel)

private def treecertify1096_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa5b8736460a2831615690b747940489517245b9a971228a015860, (packedPaletteRows 9 0x7880ac102d402e440920288811c240e1089042)) [(0xb924859417a7239163a52798a8685791460375640410283635120, (packedPaletteRows 11 0x5e202f08178206c0856022f008b480489024421a1207042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8b192a56067647987a8409522b456b81337965414903127513620 (packedPaletteRows 14 0x2310058088c015d402a9017420ba081d00a6281310898823c242a108b024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07695b48826a89241a069529345a730623769a485631158023410 (packedPaletteRows 11 0x5e202b040f4807a1025010e405114098820c242e1083030) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, color 0x90a5582240473a1397a828b971ab938437465ba102715435120, exclude, exclude, exclude, color 0x0a9718961467a69021871848396057328657456253452042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09b132378b7a4549a30b627463748a06568b59475612219043120, (packedPaletteRows 8 0x9a403500aa440d202a8900c41062051050)) [(0x4b917678706275853a0296a9808539a473a689545612216043120, (packedPaletteRows 16 0x4c2026020f0057500ba405d042e809740299101c80aa2103104188144141e0851030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x461ab9708b5391028a57168973750a64b28a76345613452042310, (packedPaletteRows 9 0x178202a015c882a2815120a8841440a61207084)) [(0x1a9097472b852184b1790a695307ba895254b8a35623154043210, (packedPaletteRows 9 0x17820aa8045040e809121099013442221207084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x39465068b89205b741678589706b53a74325865121372032910, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x26949517753378a28a25160468aa3074859475630910421381720,
    color 0x49a631a4057368952317896a8792468709178a457850231621430,
    color 0x85464739108941a7290178a95078946252a783965631253023410,
    color 0x4a834938658267796215085192605a794a7596430810213723a10,
    color 0xa360a48065967331489752475268457a0789514a9512231081630,
    color 0x0885a9479736981275068a94636a78049a9573646521132042310,
    color 0x946734a705827896a60829158395961873457463381023a154720,
    color 0x846a21354572a675387a0691978367a8472a83655601125043210,
    color 0x3a7285966379842a827a610354501a869a7984150610243135420,
    color 0x83404a5267519a786591035a37096485a38562479421132072810,
    color 0x3696a2a9478475a97821037390481796585267145810532142630,
    color 0x48a736398821651452a7699743526a9702a649785601a58024310,
    color 0x7364568793287628a53409a579a0856415628a170410432125630,
    color 0x91a782a50871690175849369530849726239476a564231a034210]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2816 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 2816] treecertify1096_2816 (by decide +kernel)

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
    color 0x4201a9898589776a35658a0139536236547a74623701241621480,
    color 0x768263049885a1275832964a9a75461a09837465a001213453120,
    color 0x836235a674750a57016893a4a9440765892598179412321016530,
    color 0x3a8025375641a49889647a037494071986567a929521312062130,
    color 0x928676528044283a53901a277a214a3796836574a701315485620,
    color 0x5689a65374493a4327137408a5854816592298767601217028930,
    color 0x967a46359710236a98032a9861545806927827a57821341015430,
    color 0x7869284a7415024a93376241685439a57683a7695901231018a20,
    color 0x98a470665a09a6532079138a789a6487395375645412512327610,
    color 0x78465072a44135293769281a98a5698734046375a901251316420,
    color 0x9a7254387805376a30a1726484906315498648394912192062570,
    color 0x5a68919463a2a3544863125995634725980825477201281031a60,
    color 0x26743823342a694819a5078298a758940364756353015a1617420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3074 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 3074] treecertify1096_3074 (by decide +kernel)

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
    color 0x7160384a9540658972a593718279a756031785966524123013420,
    color 0x2389a27467750453079a4568a965198a381a95426310312482170,
    color 0x372a150554626384698a34074879867a28a769210710a31421530,
    color 0x23735986740a178406948a524566a58378a567235910312a26140,
    color 0x348027a2a8745674918362950a954587a3157364a910236168720,
    color 0x3854a9098a726a3247248715065537819675981a0610432125340,
    color 0x81509349364056857296a8717a8a7569031786955624123013420,
    color 0x3297268a48935754485a09735718a71626a279810510463132640,
    color 0x29532476879a1968741a0265195865a794761a585603834014320,
    color 0x483246750516725a729a0468a8958679339765a19610324134520,
    color 0xa821756307621698139a08549833948a27983a466a40216423710,
    color 0x279346a5a804279580a523969780675813586a475614123013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3076 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 3076] treecertify1096_3076 (by decide +kernel)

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
    color 0x294387659a7506a54528636a90341789a8163a47a710312842150,
    color 0xa071379598021a656148795463098657a7634a258942132524310,
    color 0x07685a39943893a75407a1416374a80592a739686512512042310,
    color 0x76845202959218394a529187a673486701a673540a10435186320,
    color 0x36a097597440a84621a738691569867a073a84925621213023410,
    color 0x29aa3986757203846783691254561a897598746a0610342125430,
    color 0x89759a4432a407636a21357580631974828437193a10652162450,
    color 0x69227453976a451873085283948a351791598a765601246013420,
    color 0x35a8459678043782a7643169a0721596825867199610423135240,
    color 0x79a2654606532a8424a179a986540987383179454810321531620,
    color 0x84067743a586859102956a19a92a3804727985435631215023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3088 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 3088] treecertify1096_3088 (by decide +kernel)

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
    color 0x732a56790498921058432a5a846708a3968453179321361017620,
    color 0x6423889a5762673497150a1a970456892a5692489801213543610,
    color 0x04657907912a837463821a7585aa4738960486399812651321450,
    color 0x7251a83a3958049292a047683465947a3693a7458601218453120,
    color 0x9356a47587760a69036a812554013a57924591878912342021460,
    color 0x276926a475340a95354a1258383079a4665a31791901921486720,
    color 0xa76843252756a92358094747a1897465a35841769a01213063120,
    color 0xa64096a4805374269318757a243879a60571986a9812321031420,
    color 0x3759a47aa6894562791308193835792a4546329a2801416063510,
    color 0x32a9695a5804278349176a148a9852760765a3426201213743510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3104 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 3104] treecertify1096_3104 (by decide +kernel)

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
    color 0x039787a60286a981a726454269485a3705a463896513521041320,
    color 0x46720549083a3728359817a654a8637a940839247912651061250,
    color 0x21a5986473482497349805a6a81a269519635a876501623031240,
    color 0x93a23678a8047a686018957350584761a5641a927912342012430,
    color 0x846125a3540a7459a9341298473982a6565237982901671063740,
    color 0x3a8206560715474581936a843769a538093764825912a92082710,
    color 0x39789054624763136275a872aa854679056a41896501931821430,
    color 0x54938718696721824176a33a92564a980a4865796701257024510,
    color 0x8207949753952aa394160856408a69275653a8477a12183036210]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3200 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 3200] treecertify1096_3200 (by decide +kernel)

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
    color 0x69327874068a28594528a9177a538765910564735910324134620,
    color 0x623358940674a98172849a53952a45870a7198465410316762130,
    color 0x78543965a2934267236081795079186a5594761a6a10342125430,
    color 0x28a0576490862a71847a6545634695780a7564295813132024310,
    color 0x506233879a767542a98153694a781564075489168410342162730,
    color 0x2811a7a4595a67a86749216484759863032846755603132024310,
    color 0x7452a656862a95932064a7849074159383958471a810326134520,
    color 0x3679a8a23287397529168446583647950594687a0410142526310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3328 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 3328] treecertify1096_3328 (by decide +kernel)

private def treecertify1096_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x27354268689890948a70317a562a6570394568563745a1421013920 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6146 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 6146] treecertify1096_6146 (by decide +kernel)

private def treecertify1096_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x82462871a7465a1358931a509875469457269a67534790123034210 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6148 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 6148] treecertify1096_6148 (by decide +kernel)

private def treecertify1096_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa47a02789754693814a5089127658964a073239568a651312032410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6152 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 6152] treecertify1096_6152 (by decide +kernel)

private def treecertify1096_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x32947061a8429a859a3a58702674037598644a87956561132024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6160 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 6160] treecertify1096_6160 (by decide +kernel)

private def treecertify1096_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x245992147a8067573609a8534475a53048673876a52831a12062190 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6176 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 6176] treecertify1096_6176 (by decide +kernel)

private def treecertify1096_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1a943285a74783729219a0865564483659a77958a14650231014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6208 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 6208] treecertify1096_6208 (by decide +kernel)

private def treecertify1096_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x928340576069a746228a9147375a34765890691a8455a1321031620 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6272 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 6272] treecertify1096_6272 (by decide +kernel)

private def treecertify1096_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa81a365244579364836972801879610478a5247956a790132512430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6400 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 6400] treecertify1096_6400 (by decide +kernel)

private def treecertify1096_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6724a8a39803958364925087a7250a3975163859761561124014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6656 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 6656] treecertify1096_6656 (by decide +kernel)

private def treecertify1096_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x38a1541466077246826809a538a64320589757a9241059321731460 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_7168 : Classical.choose (branch_form_goal 0 3 [524, 704, 1096, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1096, 7168] treecertify1096_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096 : Classical.choose (branch_form_goal 0 4 [524, 704, 1096]) := by
  apply from_cover_form_goal 0 3 [524, 704, 1096] [1156, 1284, 2066, 2068, 2084, 2096, 2114, 2116, 2128, 2180, 2192, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2576, 2592, 2816, 3074, 3076, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 58, 46, 0, 82, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 704, 1096] [1156, 1284, 2066, 2068, 2084, 2096, 2114, 2116, 2128, 2180, 2192, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2576, 2592, 2816, 3074, 3076, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 1156])).mp certify1096_1156 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 1284])).mp certify1096_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2066])).mp certify1096_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2068])).mp certify1096_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2084])).mp certify1096_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2096])).mp certify1096_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2114])).mp certify1096_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2116])).mp certify1096_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2128])).mp certify1096_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2180])).mp certify1096_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2192])).mp certify1096_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2306])).mp certify1096_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2308])).mp certify1096_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2312])).mp certify1096_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2320])).mp certify1096_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2336])).mp certify1096_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2368])).mp certify1096_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2562])).mp certify1096_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2576])).mp certify1096_2576 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2592])).mp certify1096_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 2816])).mp certify1096_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 3074])).mp certify1096_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 3076])).mp certify1096_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 3088])).mp certify1096_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 3104])).mp certify1096_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 3200])).mp certify1096_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 3328])).mp certify1096_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 6146])).mp certify1096_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 6148])).mp certify1096_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 6152])).mp certify1096_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 6160])).mp certify1096_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 6176])).mp certify1096_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 6208])).mp certify1096_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 6272])).mp certify1096_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 6400])).mp certify1096_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 6656])).mp certify1096_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1096, 7168])).mp certify1096_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 704] [1096])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 1096])).mp certify1096 ht
