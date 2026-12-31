import OMAStatements.S_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128

open OMA.S_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128

namespace OMA.P_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128

private def digitExp (d : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match d with
  | 1 => some (0, 0, 0, 0)
  | 2 => some (1, 0, 0, 0)
  | 3 => some (0, 1, 0, 0)
  | 4 => some (2, 0, 0, 0)
  | 5 => some (0, 0, 1, 0)
  | 6 => some (1, 1, 0, 0)
  | 7 => some (0, 0, 0, 1)
  | 8 => some (3, 0, 0, 0)
  | 9 => some (0, 2, 0, 0)
  | _ => none

private lemma digitExp_sound {d d2 d3 d5 d7 : Nat}
    (h : digitExp d = some (d2, d3, d5, d7)) :
    1 ≤ d ∧ d ≤ 9 ∧ d = 2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7 := by
  unfold digitExp at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals first | contradiction | (rcases h with ⟨rfl, rfl, rfl, rfl⟩; decide)

private lemma digitProduct_zero : digitProduct 0 = 1 := by
  simp [digitProduct]

private lemma digitProduct_add_mul_ten {x d : Nat} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    digitProduct (d + 10 * x) = d * digitProduct x := by
  unfold digitProduct
  rw [Nat.digits_add 10 (by decide) d x (by omega) (Or.inl (by omega))]
  simp

private lemma digits_length_eq {y L : Nat} (hL : 0 < L)
    (hlo : 10 ^ (L - 1) ≤ y) (hhi : y < 10 ^ L) :
    (Nat.digits 10 y).length = L := by
  have h1 : (Nat.digits 10 y).length ≤ L :=
    (Nat.digits_length_le_iff (by decide) y).mpr hhi
  have h2 : L - 1 < (Nat.digits 10 y).length :=
    (Nat.lt_digits_length_iff (by decide) y).mpr hlo
  omega

private lemma digitProduct_shift {x y L : Nat} (hL : 0 < L)
    (hlo : 10 ^ (L - 1) ≤ y) (hhi : y < 10 ^ L) :
    digitProduct (x * 10 ^ L + y) = digitProduct x * digitProduct y := by
  have hlen : (Nat.digits 10 y).length = L := digits_length_eq hL hlo hhi
  have hcomm : x * 10 ^ L + y = y + 10 ^ (Nat.digits 10 y).length * x := by
    rw [hlen]; ring
  unfold digitProduct
  rw [hcomm, ← Nat.digits_append_digits (by decide), List.prod_append, mul_comm]

private def checkSmall : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | 0, x, a2, a3, a5, a7 => if x == 0 then some (a2, a3, a5, a7) else none
  | len + 1, x, a2, a3, a5, a7 =>
    match digitExp (x % 10) with
    | none => none
    | some (d2, d3, d5, d7) =>
      checkSmall len (x / 10) (a2 + d2) (a3 + d3) (a5 + d5) (a7 + d7)

private lemma checkSmall_sound :
    ∀ (len x a2 a3 a5 a7 r2 r3 r5 r7 : Nat),
      checkSmall len x a2 a3 a5 a7 = some (r2, r3, r5, r7) →
      x < 10 ^ len ∧
      (0 < len → 10 ^ (len - 1) ≤ x) ∧
      digitProduct x * 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 =
        2 ^ r2 * 3 ^ r3 * 5 ^ r5 * 7 ^ r7
  | 0, x, a2, a3, a5, a7, r2, r3, r5, r7, h => by
    simp only [checkSmall, beq_iff_eq] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      subst hx
      refine ⟨by norm_num, fun h0 => by omega, ?_⟩
      simp [digitProduct_zero]
  | len + 1, x, a2, a3, a5, a7, r2, r3, r5, r7, h => by
    simp only [checkSmall] at h
    cases hde : digitExp (x % 10) with
    | none => rw [hde] at h; cases h
    | some dd =>
      rcases dd with ⟨d2, d3, d5, d7⟩
      rw [hde] at h
      obtain ⟨hd1, hd9, hdeq⟩ := digitExp_sound hde
      obtain ⟨hhi, hlo, hprod⟩ := checkSmall_sound len (x / 10) (a2 + d2) (a3 + d3) (a5 + d5) (a7 + d7) r2 r3 r5 r7 h
      have hx_eq : x = x % 10 + 10 * (x / 10) := (Nat.mod_add_div x 10).symm
      refine ⟨?_, ?_, ?_⟩
      · have : x < 10 + 10 * (10 ^ len - 1) := by
          have hpos : 1 ≤ 10 ^ len := Nat.one_le_pow len 10 (by decide)
          omega
        calc x < 10 + 10 * (10 ^ len - 1) := this
          _ = 10 ^ (len + 1) := by
            have hpos : 1 ≤ 10 ^ len := Nat.one_le_pow len 10 (by decide)
            rw [pow_succ']
            omega
      · intro _
        cases len with
        | zero =>
          simp only [Nat.add_sub_cancel, pow_zero]
          omega
        | succ len' =>
          have hlo' : 10 ^ len' ≤ x / 10 := hlo (Nat.succ_pos _)
          simp only [Nat.add_sub_cancel]
          rw [pow_succ']
          omega
      · have hdp : digitProduct x = (x % 10) * digitProduct (x / 10) := by
          conv_lhs => rw [hx_eq]
          exact digitProduct_add_mul_ten hd1 hd9
        rw [hdp, hdeq]
        calc (2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7) * digitProduct (x / 10) *
              2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7
            = digitProduct (x / 10) * 2 ^ (a2 + d2) * 3 ^ (a3 + d3) *
                5 ^ (a5 + d5) * 7 ^ (a7 + d7) := by
              simp only [pow_add]; ring
          _ = 2 ^ r2 * 3 ^ r3 * 5 ^ r5 * 7 ^ r7 := hprod

private def chunkLen : Nat := 179
private def chunkBase : Nat := 10 ^ 179

private def checkChunks : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | 0, x, a2, a3, a5, a7 => if x == 0 then some (a2, a3, a5, a7) else none
  | b + 1, x, a2, a3, a5, a7 =>
    match checkSmall chunkLen (x % chunkBase) a2 a3 a5 a7 with
    | none => none
    | some (b2, b3, b5, b7) => checkChunks b (x / chunkBase) b2 b3 b5 b7

private lemma checkChunks_sound :
    ∀ (b x a2 a3 a5 a7 r2 r3 r5 r7 : Nat),
      checkChunks b x a2 a3 a5 a7 = some (r2, r3, r5, r7) →
      x < 10 ^ (b * chunkLen) ∧
      (0 < b → 10 ^ (b * chunkLen - 1) ≤ x) ∧
      digitProduct x * 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 =
        2 ^ r2 * 3 ^ r3 * 5 ^ r5 * 7 ^ r7
  | 0, x, a2, a3, a5, a7, r2, r3, r5, r7, h => by
    simp only [checkChunks, beq_iff_eq] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      subst hx
      refine ⟨by norm_num, fun h0 => by omega, ?_⟩
      simp [digitProduct_zero]
  | b + 1, x, a2, a3, a5, a7, r2, r3, r5, r7, h => by
    simp only [checkChunks] at h
    cases hsm : checkSmall chunkLen (x % chunkBase) a2 a3 a5 a7 with
    | none => rw [hsm] at h; cases h
    | some bb =>
      rcases bb with ⟨b2, b3, b5, b7⟩
      rw [hsm] at h
      obtain ⟨hlo_hi, hlo_lo, hlo_prod⟩ := checkSmall_sound chunkLen (x % chunkBase) a2 a3 a5 a7 b2 b3 b5 b7 hsm
      obtain ⟨hhi_hi, hhi_lo, hhi_prod⟩ := checkChunks_sound b (x / chunkBase) b2 b3 b5 b7 r2 r3 r5 r7 h
      have hcl : 0 < chunkLen := by decide
      have hlo_lo' : 10 ^ (chunkLen - 1) ≤ x % chunkBase := hlo_lo hcl
      have hx_eq : x = (x / chunkBase) * 10 ^ chunkLen + x % chunkBase := by
        have := Nat.div_add_mod x chunkBase
        simpa [chunkBase, chunkLen, mul_comm] using this.symm
      refine ⟨?_, ?_, ?_⟩
      · have h1 : (x / chunkBase) + 1 ≤ 10 ^ (b * chunkLen) := hhi_hi
        have h2 : x < ((x / chunkBase) + 1) * 10 ^ chunkLen := by
          calc x = (x / chunkBase) * 10 ^ chunkLen + x % chunkBase := hx_eq
            _ < (x / chunkBase) * 10 ^ chunkLen + 10 ^ chunkLen := Nat.add_lt_add_left hlo_hi _
            _ = ((x / chunkBase) + 1) * 10 ^ chunkLen := by rw [add_mul, one_mul]
        calc x < ((x / chunkBase) + 1) * 10 ^ chunkLen := h2
          _ ≤ 10 ^ (b * chunkLen) * 10 ^ chunkLen := Nat.mul_le_mul_right _ h1
          _ = 10 ^ ((b + 1) * chunkLen) := by
            rw [← pow_add, add_mul, one_mul]
      · intro _
        cases b with
        | zero =>
          simp only [zero_add, one_mul]
          omega
        | succ b' =>
          have hhi_lo' : 10 ^ ((b' + 1) * chunkLen - 1) ≤ x / chunkBase := hhi_lo (Nat.succ_pos _)
          have hsub : (b' + 1) * chunkLen - 1 + chunkLen = (b' + 1 + 1) * chunkLen - 1 := by
            have h1 : 1 ≤ (b' + 1) * chunkLen := by
              have : 1 ≤ chunkLen := by decide
              exact le_trans this (Nat.le_mul_of_pos_left chunkLen (Nat.succ_pos b'))
            have h2 : (b' + 1 + 1) * chunkLen = (b' + 1) * chunkLen + chunkLen := by
              rw [add_mul, one_mul]
            omega
          calc 10 ^ ((b' + 1 + 1) * chunkLen - 1)
              = 10 ^ ((b' + 1) * chunkLen - 1) * 10 ^ chunkLen := by rw [← pow_add, hsub]
            _ ≤ (x / chunkBase) * 10 ^ chunkLen := Nat.mul_le_mul_right _ hhi_lo'
            _ ≤ (x / chunkBase) * 10 ^ chunkLen + x % chunkBase := Nat.le_add_right _ _
            _ = x := hx_eq.symm
      · have hdp : digitProduct x = digitProduct (x / chunkBase) * digitProduct (x % chunkBase) := by
          conv_lhs => rw [hx_eq]
          exact digitProduct_shift hcl hlo_lo' hlo_hi
        rw [hdp]
        calc digitProduct (x / chunkBase) * digitProduct (x % chunkBase) *
              2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7
            = digitProduct (x / chunkBase) *
              (digitProduct (x % chunkBase) * 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7) := by ring
          _ = digitProduct (x / chunkBase) * (2 ^ b2 * 3 ^ b3 * 5 ^ b5 * 7 ^ b7) := by rw [hlo_prod]
          _ = digitProduct (x / chunkBase) * 2 ^ b2 * 3 ^ b3 * 5 ^ b5 * 7 ^ b7 := by ring
          _ = 2 ^ r2 * 3 ^ r3 * 5 ^ r5 * 7 ^ r7 := hhi_prod

private def repDigit (d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => repDigit d k * 10 + d

private lemma repDigit_spec (d : Nat) (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    ∀ k : Nat,
      repDigit d k < 10 ^ k ∧
      (0 < k → 10 ^ (k - 1) ≤ repDigit d k) ∧
      digitProduct (repDigit d k) = d ^ k
  | 0 => ⟨by simp [repDigit], fun h => by omega, by simp [repDigit, digitProduct_zero]⟩
  | k + 1 => by
    obtain ⟨hhi, hlo, hdp⟩ := repDigit_spec d hd1 hd9 k
    refine ⟨?_, ?_, ?_⟩
    · simp only [repDigit]
      have : repDigit d k + 1 ≤ 10 ^ k := hhi
      calc repDigit d k * 10 + d < repDigit d k * 10 + 10 := by omega
        _ = (repDigit d k + 1) * 10 := by ring
        _ ≤ 10 ^ k * 10 := Nat.mul_le_mul_right 10 this
        _ = 10 ^ (k + 1) := by rw [pow_succ]
    · intro _
      simp only [repDigit, Nat.add_sub_cancel]
      cases k with
      | zero => simp [repDigit]; omega
      | succ k' =>
        have hlo' : 10 ^ k' ≤ repDigit d (k' + 1) := hlo (Nat.succ_pos _)
        calc 10 ^ (k' + 1) = 10 ^ k' * 10 := by rw [pow_succ]
          _ ≤ repDigit d (k' + 1) * 10 := Nat.mul_le_mul_right 10 hlo'
          _ ≤ repDigit d (k' + 1) * 10 + d := Nat.le_add_right _ _
    · simp only [repDigit]
      rw [show repDigit d k * 10 + d = d + 10 * repDigit d k by ring]
      rw [digitProduct_add_mul_ten hd1 hd9, hdp, pow_succ']

private def qVal : Nat := 3 ^ 8000 * 5 * 7 ^ 4800

private def mVal : Nat := 7859988696817164992675875341427544476968878888384485974268352979222474691445151414185227116639498568614672988612277571263296224786838192464791767868121111868138712288554852359895573593349122893959286982599283411585524799951876866668799351733629967142113877166124466479751212776863241245749684787665985266144941838459323959568892442196846242718562324693844769954448695252438717812745272428937918477952598113599612622491822817543192178244514986791735128195782522312597894472871719681745923374314953331127172116435471867799372416232451128542612377165433987936324713362458117946535876881187953599679441339196442699138429527969121493451837633124487147918218224992782663781224217117444942946228118733848898549522494843556696519162428635588842354988779833792234553953183928451189561944639674172813879849313194296268613318979545651185955865221573795712766329793996575911117768158976685885286832944259997287312114984231875199478854952355795519511386619471163578224891844593659975611811835799416236345582321614423211157134122159436587196369917281556981112587531847392528675785922381384567165368265398996188574147249374138137522342372572178134949166699335464448912225979788354486987348336515344483678513482615711541563755418658539715578663324911112121228533145231115379739413498545927291397433383384386531993743743682711654162187564712711483798767435848853995677826592255582666271398596213339998845972983311352127887653599337988688652992156794144183313596622192521518718149277536478396159513329366117113997884771112864269522439987319717397963671537453632951819425181397896243956821892155595369138886147824117481344515152273851635229965116916954518357559483572891416672641151472595792385439874473866257885279277528139287435326464118974919915928138773716896775233481144769313713986426791243137347344424144516536257913789966792624761168554628252659567966851376353597754785113674865195871234482577362257913723519392958367175325114383688249554228273741834797367512195783531164671162516741116538635512548878376316794746147826153853559127256848166912431728396614861585991136548931545236354839324648231476554857983354761481244387369511841135839125349244968951111234231825893445377183784342117552239897275752551599359871815252333587968385753711938125481698489367827118394697866575144965274674545652886173998232511712694535379816266911998737519956596761935628719446755924325633369686577452499983452124841131276311991278189973391393347566411895154221149265462934937191832583414118259857245584353391888533161473837711838525874752791533576718866116519338227778744571977453958577467455949967177378619413652977525187961365493815214788652214998371651716153847263455711151413572634545854357354851251748566124797541313669331931997117882621538444765593823815691174841686453299935376911679819191134427365144638894773333435988193928536839796661391249453185357488835997598977528163964588631323992139856665894419168422172835375395834499859868316895169399885753949715874995448573321967155387116464321616129582122559693999515363168197575139684138762195487925717815678769327275892435137681437371127865562747923548475628512862886392465686458278736897889531349936636892885953791579414314669638267594318149135473145857363499228535667691952997938293931549133978228115859111818738114637838123664124657499821397533931244582413937619465898328825724681217261341423383628892132233731221511389161137932294918521387566149152846864772232399538991813741463463988847414675737675152279969517521369581853151642235155718369182145229671999832715585259363252157552879164441888695851975611297831668683181153895759921372779486317576148894979157173569784995534858587221131979161864573125615955956989918941999139911596651124379945369543573399551846415738314191899862686314375539784859265962414986576915574494668234489893393977422685981384331197945589953428329852581169475765797698537731143672546622988477753389373356375474995212257351962574785678246759811369683356732769543339327536685598784451159148873548869138842573858352911777919847657924446597954316179911565893896867861138612641512339112639531955987981459338253738126917238231463749141147221512715871941696797556434133182622738132149219379697425924685157259922978876417255837266878387574248259556583936391911145483558849487146348526667922247615812794781982325474282248138199425223354731116595573111927552723123518146832326134415671134139446225471429392864846579876139888493122642534799137667993157892171112155361184863665177468494642739863684145569674527366695839374796479411924112787939449998523982648316698281462317195615823149318497252211149661222613552674169591131364513199583935395715989143918476318441179246137962516223115748329935396548385557153547173162442797918758884679666736598843729454536622983722715977377688734738394565383182245113646512193925212541982899848554315416166536447112693295641424917347873657882765913899441496122461175841399232415212425441492348532995739781285148994774185365198466177112959991146591594681843548231823894645931856253891598163399994434124376127941679692834883357391999691254186276531356763518871782559586238151477392754924691112759679153284976755751133659478337732119193512871549214844311274137879542169899337226127121978511552761513876131873145566929626119187229613565272712162669711593593642191744721558392225359983436628276627632189919575588637535438525477195576315872126799971111366878534184483215783265986958293448985759395985634148154747789945363439281598994175115148318527389192166134562879422525648612699393632354457136577732733664851493794275755741433863271699957914667377375647278354924453621942234118659496532485625232627712453584749226988792685549173599543854448969829719514777892553128483797539596315655576653815135886596792537413123244846839157232375651785149523544639153252452799681662723111245565516395828112895491415776928683937847426536257116157294986885157182966166654974127846972331881887787171634177978871597313534261417238811245631448496392931671218546112534948414192419714726867651199982392967979748575711124543443596418632331491993463587626989731133566239113278416116513972556233273121168595464882259764249874323777811821147225685899224315653725766167597956966512564216676799886181981263626586298828994155697778258241554665524154568478139631116396828392362961591997531421815556531628761859411328338828457611622111584156349723546711832564348645923358758772119653722261181696947529148521365515413139925611235226236865787629113518413424617836587566871829583217483746646154169514431551382778392374211145646286426465526939737734874842583596242586853156597967744731147833965866239444823497137891586999399658259249256399581954294369878461999455439916983441459571414256275496836649754232861163968761599642197111453126844329659822195861864388362864425248374374153479337337468959217469999984451595338627536272652699466137883725435718999296992154696465779129372287778116586899845456664781758726684419778368741717917688961212958511579839727611957585153473847643363547452792574786199156941825348788751613235321496877992695867488444729598631298492861656484361149997727881139862564335396512799598157562771519538774847167526382399872248848421654616693534515479897926853895552162222155336521662753915231253649153459471298966542514726911256675586719736664789935577275784987192357144148624153962127122224349886365899224976831284129333788332258864134768588825111478722999578142149575617995669928897926517712573123332985313939368258272123889567728644446131627963996697137957925769779357947719669875231169977666674799436864771844645738731968875925338475271269319716757231479566465985634382981189689925391998281242921979861145754746929248298116557424183938289563211754866895783871123386716634434523744756259913252499242625897779631426819999347329184346925838556487943449571497976195198537116556982495675673723873639719372353331852785633192599882898717968385884434842164822727156324484847774455112998596119994847651851394442996281839111554

private def checkAll8 : Bool :=
  (List.range 8).all fun i =>
    checkChunks 44 (mVal + i * qVal) 0 0 0 0 == some (5797, 3587, 929, 833)

private lemma checkAll8_true : checkAll8 = true := by
  decide +kernel

private lemma mVal_add_spec (i : Nat) (hi : i < 8) :
    mVal + i * qVal < 10 ^ 7876 ∧
    10 ^ 7875 ≤ mVal + i * qVal ∧
    digitProduct (mVal + i * qVal) = 2 ^ 5797 * 3 ^ 3587 * 5 ^ 929 * 7 ^ 833 := by
  have hall := List.all_eq_true.mp checkAll8_true i (List.mem_range.mpr hi)
  have hchk : checkChunks 44 (mVal + i * qVal) 0 0 0 0 = some (5797, 3587, 929, 833) :=
    beq_iff_eq.mp hall
  obtain ⟨hhi, hlo, hdp⟩ := checkChunks_sound 44 (mVal + i * qVal) 0 0 0 0 5797 3587 929 833 hchk
  have hlo' : 10 ^ 7875 ≤ mVal + i * qVal := hlo (by decide)
  refine ⟨hhi, hlo', ?_⟩
  simpa using hdp

private def aVal : Nat :=
  ((repDigit 9 2206 * 10 + 3) * 10 ^ 4869 + repDigit 5 4869) * 10 ^ 3967 + repDigit 7 3967

private lemma aVal_dp : digitProduct aVal = 3 ^ 4413 * 5 ^ 4869 * 7 ^ 3967 := by
  obtain ⟨_, _, h9⟩ := repDigit_spec 9 (by decide) (by decide) 2206
  obtain ⟨h5_hi, h5_lo, h5_dp⟩ := repDigit_spec 5 (by decide) (by decide) 4869
  obtain ⟨h7_hi, h7_lo, h7_dp⟩ := repDigit_spec 7 (by decide) (by decide) 3967
  unfold aVal
  rw [digitProduct_shift (by decide) (h7_lo (by decide)) h7_hi]
  rw [digitProduct_shift (by decide) (h5_lo (by decide)) h5_hi]
  rw [show repDigit 9 2206 * 10 + 3 = 3 + 10 * repDigit 9 2206 by ring]
  rw [digitProduct_add_mul_ten (by decide) (by decide)]
  rw [h9, h5_dp, h7_dp]
  have h93 : (9 : Nat) ^ 2206 = 3 ^ 4412 := by
    rw [show (9 : Nat) = 3 ^ 2 by norm_num, ← pow_mul]
  rw [h93]
  have h3p : (3 : Nat) * 3 ^ 4412 = 3 ^ 4413 := by rw [← pow_succ']
  rw [h3p]

private def cVal : Nat := repDigit 1 5797

private def pVal : Nat := 10 ^ 5797 * qVal

private def nVal : Nat := (aVal * 10 ^ 7876 + mVal) * 10 ^ 5797 + cVal

private lemma mul_rearr1 (a b c d e f g : Nat) :
    a * b * c * (d * e * f * g) = d * (a * e) * (b * f) * (c * g) := by ring

private lemma mul_rearr2 (a b c d e : Nat) :
    a * b * (c * d) * e = a * c * (b * d * e) := by ring

private lemma main_proof :
    0 < nVal ∧ 0 < pVal ∧ ∀ i : Fin 8, digitProduct (nVal + (i : Nat) * pVal) = pVal := by
  obtain ⟨hc_hi, hc_lo, hc_dp⟩ := repDigit_spec 1 (by decide) (by decide) 5797
  have hc_hi' : cVal < 10 ^ 5797 := hc_hi
  have hc_lo' : 10 ^ (5797 - 1) ≤ cVal := hc_lo (by decide)
  have hc_dp' : digitProduct cVal = 1 ^ 5797 := hc_dp
  have hc_pos : 0 < cVal := lt_of_lt_of_le (by positivity) hc_lo'
  refine ⟨by unfold nVal; omega, by unfold pVal qVal; positivity, ?_⟩
  intro i
  obtain ⟨hm_hi, hm_lo, hm_dp⟩ := mVal_add_spec i.val i.isLt
  have hrew : nVal + (i : Nat) * pVal =
      (aVal * 10 ^ 7876 + (mVal + (i : Nat) * qVal)) * 10 ^ 5797 + cVal := by
    unfold nVal pVal
    rw [add_right_comm, mul_comm (10 ^ 5797) qVal, ← mul_assoc, ← add_mul, add_assoc]
  rw [hrew]
  rw [digitProduct_shift (L := 5797) (by decide) hc_lo' hc_hi']
  rw [digitProduct_shift (L := 7876) (by decide) hm_lo hm_hi]
  rw [aVal_dp, hm_dp, hc_dp']
  unfold pVal qVal
  have h10 : (10 : Nat) ^ 5797 = 2 ^ 5797 * 5 ^ 5797 := by
    rw [show (10 : Nat) = 2 * 5 by norm_num, mul_pow]
  rw [h10]
  have h3 : (3 : Nat) ^ 4413 * 3 ^ 3587 = 3 ^ 8000 := by rw [← pow_add]
  have h5 : (5 : Nat) ^ 4869 * 5 ^ 929 = 5 ^ 5797 * 5 := by rw [← pow_add, ← pow_succ]
  have h7 : (7 : Nat) ^ 3967 * 7 ^ 833 = 7 ^ 4800 := by rw [← pow_add]
  rw [one_pow, mul_one]
  calc 3 ^ 4413 * 5 ^ 4869 * 7 ^ 3967 * (2 ^ 5797 * 3 ^ 3587 * 5 ^ 929 * 7 ^ 833)
      = 2 ^ 5797 * (3 ^ 4413 * 3 ^ 3587) * (5 ^ 4869 * 5 ^ 929) * (7 ^ 3967 * 7 ^ 833) :=
        mul_rearr1 _ _ _ _ _ _ _
    _ = 2 ^ 5797 * 3 ^ 8000 * (5 ^ 5797 * 5) * 7 ^ 4800 := by rw [h3, h5, h7]
    _ = 2 ^ 5797 * 5 ^ 5797 * (3 ^ 8000 * 5 * 7 ^ 4800) :=
        mul_rearr2 _ _ _ _ _

end OMA.P_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128

theorem OMA.solution : type_of% @OMA.S_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128.main := by
  exact ⟨OMA.P_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128.nVal,
    OMA.P_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128.pVal,
    OMA.P_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128.main_proof⟩
