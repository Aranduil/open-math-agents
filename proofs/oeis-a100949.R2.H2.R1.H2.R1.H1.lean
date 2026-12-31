import OMAReductions.R_oeis_a100949_R2_H2_R1_H2_R1

-- Step oeis-a100949.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a100949.R2.H2.R1.H2.R1
-- Credit: @huurou

open OMA.S_oeis_a100949

private def P109 : ℕ :=
  279734996817854936178276161872067809674997230

private lemma dvd_P109 : ∀ d : Fin 113, d.val.Prime → d.val ∣ P109 := by
  decide

private lemma prime_of_gcd_P109 {r : ℕ} (hlo : 109 < r) (hhi : r < 12769)
    (hgcd : Nat.gcd r P109 = 1) : r.Prime := by
  by_contra hnp
  have hne1 : r ≠ 1 := by omega
  have hp : r.minFac.Prime := Nat.minFac_prime hne1
  have hdvd_r : r.minFac ∣ r := Nat.minFac_dvd r
  have hsq : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : r.minFac < 113 := by nlinarith
  have hdvd_P : r.minFac ∣ P109 := dvd_P109 ⟨r.minFac, hlt⟩ hp
  have hdvd_1 : r.minFac ∣ 1 := by
    rw [← hgcd]
    exact Nat.dvd_gcd hdvd_r hdvd_P
  exact hp.ne_one (Nat.dvd_one.mp hdvd_1)

private lemma isSemiprime_mul {q r : ℕ} (hq : q.Prime) (hr : r.Prime) :
    IsSemiprime (q * r) := by
  unfold IsSemiprime
  rw [ArithmeticFunction.cardFactors_mul hq.ne_zero hr.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hq,
      ArithmeticFunction.cardFactors_apply_prime hr]

private def smallPrime : ℕ → ℕ
  | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 11 | 5 => 13 | 6 => 17 | 7 => 19
  | 8 => 23 | 9 => 29 | 10 => 31 | 11 => 37 | 12 => 41 | 13 => 43 | 14 => 47 | 15 => 53
  | 16 => 59 | 17 => 61 | 18 => 67 | 19 => 71 | 20 => 73 | 21 => 79 | 22 => 83 | 23 => 89
  | 24 => 97 | 25 => 101 | 26 => 103 | 27 => 107 | 28 => 109 | 29 => 113 | 30 => 127 | 31 => 131
  | 32 => 137 | 33 => 139 | 34 => 149 | _ => 151

private lemma smallPrime_prime_fin : ∀ k : Fin 35, (smallPrime k.val).Prime := by
  decide

private lemma smallPrime_prime (i : ℕ) : (smallPrime i).Prime := by
  rcases Nat.lt_or_ge i 35 with hi | hi
  · exact smallPrime_prime_fin ⟨i, hi⟩
  · have h : smallPrime i = 151 := by
      unfold smallPrime
      split <;> omega
    rw [h]
    decide

private def checkOne (n code : ℕ) : Bool :=
  let p := smallPrime (code % 32)
  let q := smallPrime (code / 32)
  let m := n - p
  let r := m / q
  Nat.blt p n && Nat.beq (m % q) 0 &&
    Nat.blt 109 r && Nat.blt r 12769 && Nat.beq (Nat.gcd r P109) 1

private lemma checkOne_sound {n code : ℕ} (h : checkOne n code = true) :
    0 < a n := by
  unfold checkOne at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨hlt, hmod⟩, hrlo⟩, hrhi⟩, hgcd⟩
  set p := smallPrime (code % 32)
  set q := smallPrime (code / 32)
  set r := (n - p) / q
  have hp : p.Prime := smallPrime_prime _
  have hq : q.Prime := smallPrime_prime _
  have hr : r.Prime := prime_of_gcd_P109 hrlo hrhi hgcd
  have hqr : q * r = n - p := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  have hsemi : IsSemiprime (n - p) := by
    rw [← hqr]
    exact isSemiprime_mul hq hr
  exact OMA.R_oeis_a100949_R2.z p ⟨hp, hsemi, hlt⟩

private def checkChunk (base : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, pack =>
    checkOne base (pack % 2048) && checkChunk (base + 2) k (pack / 2048)

private lemma checkChunk_sound :
    ∀ (k base pack : ℕ), checkChunk base k pack = true →
      ∀ i < k, 0 < a (base + 2 * i)
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, base, pack, h, 0, _ => by
    simp only [checkChunk, Bool.and_eq_true] at h
    simpa using checkOne_sound h.1
  | k + 1, base, pack, h, i + 1, hi => by
    simp only [checkChunk, Bool.and_eq_true] at h
    have ih := checkChunk_sound k (base + 2) (pack / 2048) h.2 i (Nat.lt_of_succ_lt_succ hi)
    have heq : base + 2 + 2 * i = base + 2 * (i + 1) := by omega
    rwa [heq] at ih

private lemma from_chunk {base k pack : ℕ} (offset : ℕ)
    (hcheck : checkChunk base k pack = true)
    (hbase : base = 12302 + 2 * offset)
    {i : ℕ} (hlo : offset ≤ i) (hhi : i < offset + k) :
    0 < a (12302 + 2 * i) := by
  have heq : 12302 + 2 * i = base + 2 * (i - offset) := by omega
  rw [heq]
  exact checkChunk_sound k base pack hcheck (i - offset) (by omega)

private lemma dispatch_split {m lo hi i : ℕ} (hlo : lo ≤ i) (hhi : i < hi)
    (h1 : ∀ j, lo ≤ j → j < m → 0 < a (12302 + 2 * j))
    (h2 : ∀ j, m ≤ j → j < hi → 0 < a (12302 + 2 * j)) :
    0 < a (12302 + 2 * i) :=
  if h : i < m then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

private theorem chunk_0 : checkChunk 12302 100 0xce198000650c8094318620c208810823044084b08241863086082100019d01a0240240c81101000184141430005044288404820c00081042391528e31c4384002a1044084000240002885082108208810ae458ab8d712e1584b04209c238230441882102788f08260001101204308410410b8660ac1000303604c05c08620c2284a114104811000022 = true := rfl
private theorem chunk_1 : checkChunk 12502 100 0x841041082304408400081284504309e400078cf11e1106208408220001041102104e70c001c104831011822000305408a3144284000460ca190220630c418420821000684001841d660cc1181206408808a418c28c000a11ca30c610c11c4384908eb0000a163ac604cb1400024000b09608211c818c000611c210c210410001883092405448c91121 = true := rfl
private theorem chunk_2 : checkChunk 12702 100 0x1041102110828c510a1102a8950a23444884608211c438532a6404898c0026104248414963000584c1982302c8d913210c808c110210c20881090110e915220854869092088200038c710e1082084510a1000788f0ba2742304318620c20840004130460421842000098e19c238248c0012104208c1102100010c000414c698930b0100028850843 = true := rfl
private theorem chunk_3 : checkChunk 12902 100 0xc24100002204240420b42682090618c218208430a812c6588b088200050ca114104408420867000b1032ac3584b0431061246488909c104208c11021290614c2146306608c0883104204a08e5046088000e21c2114220a5086108208a200010c21041206408808c5000198618c200090d212410c2598159652c80a8b19622c211c2302708a11000043 = true := rfl
private theorem chunk_4 : checkChunk 13102 100 0x8410581b0260210820961148410518a20004041082304408570b2a246488908a31442842284464a10c00041644c84110210c418542084506a0800081384704d19a2342904002a25420841382614e094120a5046088108a214210820865000809008620003146206418630800061000408808e21c220c00081044084508630c41842184200009800062 = true := rfl
private theorem chunk_5 : checkChunk 13302 100 0x84105a0b0404ac0d81301044084150e30003842184200068cd11a110620840822042108208215c4b84000411462885092128450505043000104528a440e28c000a100019101a024021841088108230c000c1000688d0821242098a194228210c000410421883088300020410827486909208241ca08c11021000384000413ca18c31061000784e0843 = true := rfl
private theorem chunk_6 : checkChunk 13502 100 0x4caa81282415208c1102100029d52aa414aa8d512a1000284708620001040002304408400061042404509a3344684f20883c6788f0945288210a1942282204002214da10c210416c6d89b096400058c0016104860cc118104210820a62000088000410440846092324448440821084104310615822100002200020430a03404804510a120640880843 = true := rfl
private theorem chunk_7 : checkChunk 13702 100 0x48c001210861082082859009c132c604a09162023044085608850c618830882102885c1381646c899084100041052903204404000a130238800061042298b19622c2090000a2142084610c120809481902202088109c1086108000c5188094618c218208810a0108220c00081000508a08494d20a40026808e119330450009902184208298410827 = true := rfl
private theorem chunk_8 : checkChunk 13902 100 0x8410460a82502194000250c618800022042208408c465230c610c110a21000083104204718e21c2c84000662ca59032163000584308216c2104220c8086108208650003103186200030410a6108218c000615c6b8970821442314001022023086084100018411021082a04001e1048390000220423841214300050400023044084308a51480b4518a2 = true := rfl
private theorem chunk_9 : checkChunk 14102 100 0x5050ca114108610820b83704e04108620c238870881184304509e20001040010624a49082123000484809a234260cc118108a80d01201000105108a214218c0006110208432103204404308210822844108104858cb1161042504208215502a8002a648ea9552245546a8950a4200028c510a14c248c911210c418470882000d041090440680900901 = true := rfl
private theorem chunk_10 : checkChunk 14302 100 0x46088001a108610800061286508a0982000484728e404c38c710e1000c09808210c8090318620c208400041386708e08a50000a0000a21421200002408c08c11021046088108412c2391420e30003854082110218c00061044084f11e1042b04a1942000e84108a469428c510a110620840b46310d15a2186686d0800083104204c0842082a8c002a1 = true := rfl
private theorem chunk_11 : checkChunk 14502 100 0x104309622c2384f19e23c2288508c318430411021000d8c0036160ac1016b03604c042284400010c21041044084138630c4184e19c2000088000e10c230c610c11442844092400048c9112108208430a21188190618c21821840010f08e1184484508822021842082a1c4288450a20c41081504a04518a214210c2104120220840ae1000308609a4 = true := rfl
private theorem chunk_12 : checkChunk 14702 100 0x3c6788f0905208d9881902202091b1b626c2084232e3000b8561ac258210410942282108208262c6588b08480000881082708a1100004308410411021402e8dd13a104408411822042184808420000a4318620c211422125086108209222420881082a20a410e610320440413188000090c3023044084e3183304604121c33847041086644688800043 = true := rfl
private theorem chunk_13 : checkChunk 14902 100 0x104002a2542310330c30003041206300018410823044084c304300010591b22642604000251062084082200008c11021584b048110104830c000c1042684208620c278400041146288508614c69893082100020c0008104828c510a1000184718e20009152238648690920828706e09c09a5348090d19a234208400024000308608210c4184001c1 = true := rfl
private theorem chunk_14 : checkChunk 15102 100 0x608c086c0540a40004c0501a4000260d00941206604608810b240c618830b21544a842082100009182023044085808a3144284a0a45488114002424821080010110a210140831042042184208268c001a1000491029232444840020120640880822000e04b38e3000384b20a82c6588b08630c4184120a30002840004124648890883104204a1942 = true := rfl
private theorem chunk_15 : checkChunk 15302 100 0x18a18c31061184305d1ba2000404a2027286508a08240ce08c110210c8114000620c210800022042688d08a3000284320c40c6188308c1084104718e21c2a0c002815c6b8800041106208408e71cc0a4000e405038c000e114e094120a5000088108a2142d0da1341000904110210001042502504889c11822042890132234448842184208208411822 = true := rfl
private theorem chunk_16 : checkChunk 15502 100 0x1020881092224210820822000889108620c23ac328641d418c31061000208408e6192394000271c63887082400008c110211843045224414628850a41086108208e31c4384210412820855496500009cb196200040c81101044085512a1386708e0b4268218c3106108260cc11810422a4f19e23c281502025406808000220002885096300058410881 = true := rfl
private theorem chunk_17 : checkChunk 15702 100 0x408808210d018c3106140a810322030008043092300048591b22642b080002408610820821384704000414c220840824146288508210841040030118e318a48c500009c618c2182090d2023044084d0941148240518a214220c000810c6188000e3000385552a900042d5408854ea98002a554821151aa2542204718e21c208480ba100060430821 = true := rfl
private theorem chunk_18 : checkChunk 15902 100 0x14e114220a5086108208a2142184000890501a0138260cc094120640460881086110210820a21042684b3966000594b22c42c6588002c1000105208620c228c510a10440846082940680900883000204518a2142190118220421844188210210c21041306608c09616c4d8470843084105712e118208400026106208408630c41841084208228c000a1 = true := rfl
private theorem chunk_19 : checkChunk 16102 100 0x34210400081086108208e1504a04c09e33c47842184208298d312610421041102170858c00161702084508260000941214604608800308286508a08e31c4384618c2000c041088604c2144202400020840821000d0c0034104818c31061000d89b092224250521241082084283c5000ba5e1bc278240c811014c6988000455c6b897084200030c610c1 = true := rfl
private theorem chunk_20 : checkChunk 16302 100 0x841044188210278c001e131a694d2387000688d0b23000c84003810c261811822042310c198200030400023044084308831042041222500008810a2244270ce11c11c6388709632c45843106111420c000810c6188308a31442844204410620800041584b04110214048040006404818c000610424841102100009041882102084e0901348110d19a2 = true := rfl
private theorem chunk_21 : checkChunk 16502 100 0x40219811822042290318620c228552023044085508611c438423843000104223c6086108208630c4185e08a400028c510a110620800043084104b08c2182194518a214218830841000704f0a040000880020104ca0c0028108610820821244484108484ca990232630009848190200010511221048b1400022042b09608c4046088108c108208490861 = true := rfl
private theorem chunk_22 : checkChunk 16702 100 0x4420a40006638e194001c50c6188309c238208810b2108228800101000104708c318430400082102e88001eb48e918f524548812921a42482114221e5086108209e23c2d84210410c2d09a08a3144285808e200008800141302294520851462885088200018472823044084710e1000104909a334468400061202085408411843041102100009901a02 = true := rfl
private theorem chunk_23 : checkChunk 16902 100 0x2081908190220218400081044084001a300068411021082e84310612c221c00022042210228830002042104124a491441230004841328550809141a82502084822e3000b84808a31442844382504821411822042208408214c2090318620c2084a084104230860842082088108a104c19c000240ca08c11021000184108a2142588b0a254481a511a22 = true := rfl
private theorem chunk_24 : checkChunk 17102 100 0x40a81000203404804208820005848190220218830941444884c08a400028c000a1382084001a1106208408e21c20881082304408460a4100018830821688495a1b4268248800187000b98c29845c860cc11815c228850be508610820be2000090618c2182084408a100088910964046088109610c2e1800385708991c1b827029848402304408433105 = true := rfl
private theorem chunk_25 : checkChunk 17302 100 0x8410400025048c981182200009d91b220000907202304408400043084104a0a83504a05b1b626c20840002624648890886000088109041062080010178a08c11021784f04000890504a0138260000941212400008810921102c0d81301000308608450000881084208218c31061000104628c408c30c000c10ca10c210410c41847084208281d03046 = true := rfl
private theorem chunk_26 : checkChunk 17502 100 0x10450821204404420c81062080018300060421842082304000e4786f09e08e10c4184208210005040004154e915222a548690920aa254220c000810440840012104211941a8250268cd11a10820841282410a08c11021104204000c2182c080004104208c110213c4785721c45c6b89709c10423043186200008810ac25824102310300040414043 = true := rfl
private theorem chunk_27 : checkChunk 17702 100 0x10248890943284505b38e300038511a22442d89b08c1000788f0821000104518a214218c00061188210618c2182205323444c698930b41042708e088210238c710e10c210c210410880942184200008810901242188000a1042e041818530821cc1982302211d2083104205d08430841040016405058c0016100018830ae35c4b8410842082508a0881 = true := rfl
private theorem chunk_28 : checkChunk 17902 100 0xa8d512a104408400323000c84668c31843042184208219432029000188308c608c3146204418630860841042910122430009040016134221000083104204e19c2000604000e21c2124150290900b42384604e1142202508610820822042490518a2142485f13e10440840004b000a895084708c1a80004408e10c210410882182184208218c00061 = true := rfl
private theorem chunk_29 : checkChunk 18102 100 0x84104409c464870ce11c164219c1182200008c110210001853302d4ca990002634c4984120870460881088404c20c4108108a08c11021000105f1be27c2e0c00381042508a08a408828c510a108231400187186308609632c4584c1181044085208410c418412065046088108620c2120000220428182284440810c00041402084710e134468480aa4 = true := rfl
private theorem chunk_30 : checkChunk 18302 100 0x3c211411822042108208c3000304002042ca80d012012c458412043084104000e21c2d15a2026000d09a08630c418410ba430ee8dd13a1000a90c1982302a84000230440840002204278421842082504720461c63880002408610820821000204210414068090086100008c1102110240c811010caa0d41281000184509270000909282304408400121 = true := rfl
private theorem chunk_31 : checkChunk 18502 100 0x104418821020840026500038870a6200020c41081082084e11c120640880821182484003410c210c0004104250450883104204001a10c618830961042404120630c418410841044084908a5000308608a214291ca194228238c000e1000904628a3000284610c1082694d2065346688d08620c2c05b302304408562363000d856084208228c510a1 = true := rfl
private theorem chunk_32 : checkChunk 18702 100 0x42104308a214240c81101542688003a3000e84120a3000284003827023086086138470420ac200010c000412c208470a41000184a1942282088108a10c2084000831042041206600008810ae40c6188002e180808c1102180248c91121502310138c3000304120640460880006130289054a2344488581b02602794f20a43c6788f08a140480431862 = true := rfl
private theorem chunk_33 : checkChunk 18902 100 0x446888000c111208c110210460880010410a40c8110100020411021348a9cd19a234300e01401000a84318620c2088109e12064080004308410411021584b04a11410ca1906206300018460821082604000620c288d1122104228420a4248209000082102084308e30003849192224208800081202f0c003c100009c1318604a090c2023044084c0822 = true := rfl
private theorem chunk_34 : checkChunk 19102 100 0xc8d9132104820c00081042284b08630c41842184208208400043000104508e31c4384000614c210c0004138a710161c300070441882102a1d4302850aa1013283000a04618c2182084a0861788499e1bc278238c000e124208420b656c8211b1b626c2204c118104851c1182204251052943284504510a1044084308412444858084208218400261 = true := rfl
private theorem chunk_35 : checkChunk 19302 100 0xc89908a3144284000250487a8000220427a0149e70000a0f29e404c78cf11e1086108208210001840002704c1241282414e08c11021148090518a2142084208e31c4384350450002ac21842082199b3065000d90318620c2d84718e21c22880002200058440821448b0d612c144228c510a18486a211c2200010c2104160a68cd11a1604c0481902 = true := rfl
private theorem chunk_36 : checkChunk 19502 100 0x386708e0822042210148831042040034268298d3126100008c11021000104109a1086108208a104260540922000904710e10c618800101084104408630c4184000c218210c210411c63887082108218c0006118a310000c31843041102100010c21041746e89d08810c8110318620001040020240218c310617c4f8490b83704e0593b2606ec9592029 = true := rfl
private theorem chunk_37 : checkChunk 19702 100 0xd1d02a0468a80d01201000d04141432845043286404818c00061000b9081902202b8400044586b09608410c4185509a33446841088424a20c00081244484120a3000284109c450a70ce11c1504a05f08c43c830c000c13c241400028206408808e604a0907202304408400043084104308217020982284404810c000410004041102104e71400025 = true := rfl
private theorem chunk_38 : checkChunk 19902 100 0x84105309e33c4784d19a23423080002200008c1102108228c510a12822084082624a490121232444841084104c18c310612c808c11021000104002c408610820ac10c4184130e904a0907402304408411822042610718e21c26043202304408430a634c498421842000f0de13c1286508000e110809c41882102090d2023044084d08c114428430b22 = true := rfl
private theorem chunk_39 : checkChunk 20102 100 0x48d0da134104210820821000184000a420a28c510a1000404e19c238210422144086108209412c4585d2ba4056e8dd13a1506a08000240c808c110210c2b8c002e104408400223444884508c400030c000c105040c811011ca390120e31c4384000620c2214420a5106208408a20001040018104408413826000094120450460881084208208591321 = true := rfl
private theorem chunk_40 : checkChunk 20302 100 0x682104001410c20840002204221101a0240220410b0108260cc1181084105d0b66290d94001466c6d89b0867286508a08a31442840006118300a00822042ba48190220210c2104104cb9572024000b8970821046088108a108610820861000710131c3000704940230440841182200019891922242214000620c2208000e31c438480aa3544a84001e1 = true := rfl
private theorem chunk_41 : checkChunk 20502 100 0x42104618c2183004000860ca1904206300018440842000a0c002811c638870b610422042084400010c2104138261062183000604609e23c2088109622c208400081000688d0a03404804108a4106208408a100018830821482f84919222428891084110e2181488500029c00082102290000a3144284110215080a000282502d181282400008c11021 = true := rfl
private theorem chunk_42 : checkChunk 20702 100 0x186308608a10861082082104608810906306608c09430005048092400048c00121044084710e104290920ac258258501201386708e0b8114628850a6408c98d312610c6188000411843042184208218400081542390220e31c4384208a214209033823044084322e50c618830ae2000088108e21c309c11822043091e3c23001085e2064786f09e0861 = true := rfl
private theorem chunk_43 : checkChunk 20902 100 0x841042212408610820921042d84308a21423842302504811000022000104b08a3144284410813c2085c086a1863086086800019c330460ca190220630c418420821000090000620c2086109411080944188210208800241142394721051c63887090200008810827346688d082418a08c110211843040002514628800022000204120c6000088108a4 = true := rfl
private theorem chunk_44 : checkChunk 21102 100 0x84105b0a22442184518a2142b90002e35c4b842184208220400061242788002a110891041882102904108c2182390230e300038413043084104003c27820842085100052503a060008150214640680900824000508a0821444884318620c210c21041144284218420821948190220218800022042584121a5046088001a2342710231c338470423843 = true := rfl
private theorem chunk_45 : checkChunk 21302 100 0x5011422026086108209c338470400382702188309a5000208409a2000088108e15c21080018110420432923244484310612865080004300010551aa254230c610c104ca1542024506a09408210460880004620a410001032044042082130210c210417c2588b08630c4184718e21c2b0c002c10440840002664ac9012323000c841084208211000043 = true := rfl
private theorem chunk_46 : checkChunk 21502 100 0x14210400381044084209c73c6788f08a3000284e11c1048814000220428090090404a40c8110104408421041042c04d08630c4184108a17561ac15baa7521a414ba80d0e9c0006674ae90323a3744e84308210000983402504819811822000410318620c24049112114628800024446889108218100be03c0605d0160202c80700a009ca0000a423846 = true := rfl
private theorem chunk_47 : checkChunk 21702 100 0x8c11021344685512a17c6f8800045000388708420820984188210219011822042185638650c8b14318620c2b0960c2384508462843000104610c17429940008b4c69893084508841421842082408001210007184188210218c00061382084630450883102184208230410944686d0800141042590131630005840002304408460883000204518a2 = true := rfl
private theorem chunk_48 : checkChunk 21902 100 0x1c2290000a314428531a624c2494920a624648890826146288508c5046088000c218208420885108c20418821020b182b0414ec0d81301148810518a214280400023044084118220422084084200050ca114110af0c003c1104204110210c418400041242708e08c1000588b088704a0904282304408441081042404618c200038c710e104c88d11221 = true := rfl
private theorem chunk_49 : checkChunk 22102 100 0x114a1942282108208670cc0a83286409818c31061746e8800043084104110211c2594819022025880004100099062a63000984610c1142c09809e33c478420c42882a84428840ca20c41081000184c08214821ac000620c258c0016118a310338c3184304320890c61880004b00021863885108314418821023080004100008c1102108229c718e2 = true := rfl
private theorem chunk_50 : checkChunk 22302 100 0x42b09609a2342e840002720a41000103204404110210821841096118239c128241ca08c110211c438442023044084409810003043092224210541281086108209a114428512a2400088d112210482941182204228850821408a9501a02402a895082200019972ae4000b8c002e10c240880c01584b0422883000204000413c21883082424648890821 = true := rfl
private theorem chunk_51 : checkChunk 22502 100 0x106208408242c808c110212c2088108e47ca38c710e17c4f8611c22000090540230440841182200009c518a200009023023044084000430841041102120218c310616028080004108808c11021082205212416c211400022042108208c3184304000e21c208431061000110a1942282104518a2142c8d91321000184e19c200098d3126104910c00441 = true := rfl
private theorem chunk_52 : checkChunk 22702 100 0xc220c000813830100040380500571ae200028c510a104408424a8550812141a8250278c001e1306608c08412c6588b0923244484000e10c61883082204210820c628c2184001022022885082600009412064046088108610440840008310420430a2244208810842082111e2043000105e082104a50ca1141044085430a314428443a83000a0400027 = true := rfl
private theorem chunk_53 : checkChunk 22902 100 0x1883088210260cc1181386708e0822042094120e8046088108271ca390000e31c4384110212880a00014228211c1282408a08c11021084105c302304408400383704e05e2ac3000b05e13c108220c00081000121a1b426822140004410620840841404804f082120c0980010404840c00101042c841204404608810841102508a09632c458431862 = true := rfl
private theorem chunk_54 : checkChunk 23102 100 0x28e114221450861082094228208810823044084f11e10006843082114210521a424821082088100030470862000284420230440844084308410610903204404228440ca10c2104100018421842000c04108a10481a40002204209c1306604a0900002304408430aa1506a09408c218289d91b2264238c710e1444884919222420881086108228800022 = true := rfl
private theorem chunk_55 : checkChunk 23302 100 0x58809161ac2582084001013c4784609440460881094124648800043084104e08217c2414418821024080008700018830a0340480441081146288509815c4b843186200010c0004188238870a43484905a08210000902202304408420a21000390b28e3000384b116118630860985308120c1982302b0d612c10c618830841000190828630c418481101 = true := rfl
private theorem chunk_56 : checkChunk 23502 100 0x10c6304288449820c4108108e118000450886182184200080c0020130290c00241042108209c2000088108230440841282400008c11021084104000610861082082200018830943284505a1341052214420280002084088804a0900002304408400083000205938a314428592027646c89908630c418411021342484210410c220c410811c438530ac5 = true := rfl
private theorem chunk_57 : checkChunk 23702 100 0x20218c310610424a0161270000a40012405048c91121000d89b0865046088000620c2084003a1284504149290560a09402704c4981282400008c1102124228c000a1044084f0841000584120c31843041088405020c0008120a41012103204404108410ce199140650c8898318620c238c000e144218c00061042588b0902202f8631461044086008a1 = true := rfl
private theorem chunk_58 : checkChunk 23902 100 0x1142204908610800187000118c298400060cc1181082915220244869092082184508491922242190118220421841102114c128000a425628c000a108610820b43684d042104124a49012923244484110211081140008210210820941000690618c218268421842082b8800161000104e2a634c4984e11c11c210c0004120e4181410500009881902 = true := rfl
private theorem chunk_59 : checkChunk 24102 100 0x30860b626c310400061044084408a3144284308211c4384108c1782a89508240c808c110210c21b40008210218c31061000788f0a22000090001a234208463063000184518a2000304838250484141182204240880a842c8a0d412812c2084210410ca191928630001840032120a80d01201204404122e35c4b841084f0941242718d09013023846 = true := rfl
private theorem chunk_60 : checkChunk 24302 100 0xc6188308e13847041102100031c001a418a68cd11a1184305109622c21140010220210820822042188309e23c2204510a12944200010720c2988290414840c00101142508a084500059021842082584718e21c23181182204209c618c218210c2104104408450b01104205909240460881092158a28c000a1000b04c1982000e0dc138108208470b65 = true := rfl
private theorem chunk_61 : checkChunk 24502 50 0x2104148690920901386708e086200008810aa254261052183000604509a20000982184208278cf11e1000120718e21c300c0040104810c21041042f0412363000d84000e4 = true := rfl

theorem OMA.solution : OMA.R_oeis_a100949_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi he
  obtain ⟨j, rfl⟩ := he
  have hsub : j + j = 12302 + 2 * (j - 6151) := by omega
  rw [hsub]
  generalize hi : j - 6151 = i
  have hhi0 : i < 6150 := by omega
  clear hlo hhi hsub hi j
  have hlo : 0 ≤ i := Nat.zero_le i
  have hhi : i < 6150 := hhi0
  exact
    dispatch_split (m := 3100) hlo hhi
      (fun i hlo hhi =>
        dispatch_split (m := 1500) hlo hhi
          (fun i hlo hhi =>
            dispatch_split (m := 700) hlo hhi
              (fun i hlo hhi =>
                dispatch_split (m := 300) hlo hhi
                  (fun i hlo hhi =>
                    dispatch_split (m := 100) hlo hhi
                      (fun i hlo hhi =>
                        from_chunk 0 chunk_0 rfl hlo hhi
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 200) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 100 chunk_1 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 200 chunk_2 rfl hlo hhi
                          )
                      )
                  )
                  (fun i hlo hhi =>
                    dispatch_split (m := 500) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 400) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 300 chunk_3 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 400 chunk_4 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 600) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 500 chunk_5 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 600 chunk_6 rfl hlo hhi
                          )
                      )
                  )
              )
              (fun i hlo hhi =>
                dispatch_split (m := 1100) hlo hhi
                  (fun i hlo hhi =>
                    dispatch_split (m := 900) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 800) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 700 chunk_7 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 800 chunk_8 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 1000) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 900 chunk_9 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 1000 chunk_10 rfl hlo hhi
                          )
                      )
                  )
                  (fun i hlo hhi =>
                    dispatch_split (m := 1300) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 1200) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 1100 chunk_11 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 1200 chunk_12 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 1400) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 1300 chunk_13 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 1400 chunk_14 rfl hlo hhi
                          )
                      )
                  )
              )
          )
          (fun i hlo hhi =>
            dispatch_split (m := 2300) hlo hhi
              (fun i hlo hhi =>
                dispatch_split (m := 1900) hlo hhi
                  (fun i hlo hhi =>
                    dispatch_split (m := 1700) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 1600) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 1500 chunk_15 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 1600 chunk_16 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 1800) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 1700 chunk_17 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 1800 chunk_18 rfl hlo hhi
                          )
                      )
                  )
                  (fun i hlo hhi =>
                    dispatch_split (m := 2100) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 2000) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 1900 chunk_19 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 2000 chunk_20 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 2200) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 2100 chunk_21 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 2200 chunk_22 rfl hlo hhi
                          )
                      )
                  )
              )
              (fun i hlo hhi =>
                dispatch_split (m := 2700) hlo hhi
                  (fun i hlo hhi =>
                    dispatch_split (m := 2500) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 2400) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 2300 chunk_23 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 2400 chunk_24 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 2600) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 2500 chunk_25 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 2600 chunk_26 rfl hlo hhi
                          )
                      )
                  )
                  (fun i hlo hhi =>
                    dispatch_split (m := 2900) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 2800) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 2700 chunk_27 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 2800 chunk_28 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 3000) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 2900 chunk_29 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 3000 chunk_30 rfl hlo hhi
                          )
                      )
                  )
              )
          )
      )
      (fun i hlo hhi =>
        dispatch_split (m := 4600) hlo hhi
          (fun i hlo hhi =>
            dispatch_split (m := 3800) hlo hhi
              (fun i hlo hhi =>
                dispatch_split (m := 3400) hlo hhi
                  (fun i hlo hhi =>
                    dispatch_split (m := 3200) hlo hhi
                      (fun i hlo hhi =>
                        from_chunk 3100 chunk_31 rfl hlo hhi
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 3300) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 3200 chunk_32 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 3300 chunk_33 rfl hlo hhi
                          )
                      )
                  )
                  (fun i hlo hhi =>
                    dispatch_split (m := 3600) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 3500) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 3400 chunk_34 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 3500 chunk_35 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 3700) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 3600 chunk_36 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 3700 chunk_37 rfl hlo hhi
                          )
                      )
                  )
              )
              (fun i hlo hhi =>
                dispatch_split (m := 4200) hlo hhi
                  (fun i hlo hhi =>
                    dispatch_split (m := 4000) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 3900) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 3800 chunk_38 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 3900 chunk_39 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 4100) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 4000 chunk_40 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 4100 chunk_41 rfl hlo hhi
                          )
                      )
                  )
                  (fun i hlo hhi =>
                    dispatch_split (m := 4400) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 4300) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 4200 chunk_42 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 4300 chunk_43 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 4500) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 4400 chunk_44 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 4500 chunk_45 rfl hlo hhi
                          )
                      )
                  )
              )
          )
          (fun i hlo hhi =>
            dispatch_split (m := 5400) hlo hhi
              (fun i hlo hhi =>
                dispatch_split (m := 5000) hlo hhi
                  (fun i hlo hhi =>
                    dispatch_split (m := 4800) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 4700) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 4600 chunk_46 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 4700 chunk_47 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 4900) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 4800 chunk_48 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 4900 chunk_49 rfl hlo hhi
                          )
                      )
                  )
                  (fun i hlo hhi =>
                    dispatch_split (m := 5200) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 5100) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 5000 chunk_50 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 5100 chunk_51 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 5300) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 5200 chunk_52 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 5300 chunk_53 rfl hlo hhi
                          )
                      )
                  )
              )
              (fun i hlo hhi =>
                dispatch_split (m := 5800) hlo hhi
                  (fun i hlo hhi =>
                    dispatch_split (m := 5600) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 5500) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 5400 chunk_54 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 5500 chunk_55 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 5700) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 5600 chunk_56 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 5700 chunk_57 rfl hlo hhi
                          )
                      )
                  )
                  (fun i hlo hhi =>
                    dispatch_split (m := 6000) hlo hhi
                      (fun i hlo hhi =>
                        dispatch_split (m := 5900) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 5800 chunk_58 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 5900 chunk_59 rfl hlo hhi
                          )
                      )
                      (fun i hlo hhi =>
                        dispatch_split (m := 6100) hlo hhi
                          (fun i hlo hhi =>
                            from_chunk 6000 chunk_60 rfl hlo hhi
                          )
                          (fun i hlo hhi =>
                            from_chunk 6100 chunk_61 rfl hlo hhi
                          )
                      )
                  )
              )
          )
      )
