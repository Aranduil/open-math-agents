import OMAReductions.R_oeis_a365400_R1_H2_R1

-- Reduction oeis-a365400.R1.H2.R1.H2.R1 of step oeis-a365400.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
An upper bound via composite chains.

* The prefix through 365 can be replaced, for every possible totient
  ceiling at once, by a composite prefix losing at most three elements.
* Remove the last selected prime above 365 and charge its composite
  suffix against the primes skipped by that suffix.
* Split such a suffix at the first x with 2 phi(x) ≤ x. A 145-term
  seed extended by twice and four times primes can be inserted there.
  Only odd composite chains with 2 phi(y) > y require local estimates.
* For these chains, short intervals reduce to counting semiprimes.
  On long intervals use smaller chains on both sides of each cut.

The two finite certificates below use packed natural numbers. The entry
at index i in a table with b bits per entry is (table / 2^(b*i)) % 2^b.
All required entries and inequalities are checked in the kernel.
-/

namespace OMA.R_oeis_a365400_R1_H2_R1_H2_R1

open OMA.S_oeis_a365400
open Finset

/-- Global bound for chains of composites (1 is also excluded).
The constant 61 is attained at 31951 in a sieve calculation. -/
def H1 : Prop :=
  ∀ n : ℕ, 365 ≤ n → ∀ s : Finset ℕ,
    (∀ x ∈ s, 1 < x ∧ x ≤ n ∧ ¬ x.Prime) →
    MonotoneOn Nat.totient (s : Set ℕ) →
    s.card ≤ Nat.primeCounting n + 61

/-- On a short interval count just products of two primes, with the
larger factor at most x+1-p. This has no chain or totient condition. -/
def H2 : Prop :=
  ∀ p n : ℕ, 365 < p → p < n → (n + 1 - p)^3 ≤ p^2 →
    Nat.primeCounting p +
      ((Ioc p n).filter fun x =>
        (x / x.minFac).Prime ∧ p + x / x.minFac ≤ x + 1).card ≤ Nat.primeCounting n

/-- Long intervals of odd composites above the half-height line.
Only chains passing the two rank tests can be minimal obstructions. -/
def H3 : Prop :=
  ∀ p n : ℕ, 365 < p → p < n → p^2 < (n + 1 - p)^3 →
    ∀ s : Finset ℕ, n ∈ s → (∃ a ∈ s, a.totient + 1 = p) →
    (∀ x ∈ s, p < x ∧ x ≤ n ∧ ¬ x.Prime ∧ p ≤ x.totient + 1 ∧
      Odd x ∧ x < 2 * x.totient) →
    MonotoneOn Nat.totient (s : Set ℕ) →
    (∀ x ∈ s, x < n →
      Nat.primeCounting p + (s.filter (· ≤ x)).card ≤ Nat.primeCounting x) →
    (∀ x ∈ s, (s.filter (· < x)).Nonempty →
      Nat.primeCounting (x.totient + 1) <
        Nat.primeCounting p + (s.filter (· < x)).card) →
    Nat.primeCounting p + s.card ≤ Nat.primeCounting n

/-- Odd composites above the half-height line, this time bounded by
their totients. The right side counts two families of available terms. -/
def H4 : Prop :=
  ∀ p v : ℕ, 365 < p → p ≤ v + 1 → ∀ s : Finset ℕ,
    (∀ x ∈ s, p < x ∧ ¬ x.Prime ∧ Odd x ∧ x < 2 * x.totient ∧
      p ≤ x.totient + 1 ∧ x.totient ≤ v) →
    MonotoneOn Nat.totient (s : Set ℕ) →
    Nat.primeCounting p + s.card + 30 ≤
      Nat.primeCounting (v - 1) + Nat.primeCounting ((v - 1) / 2)

lemma factor_table {N : ℕ} {F : ℕ → ℕ} (h₁ : F 1 = 1)
    (ht : ∀ x ∈ List.range (N+1), 1 < x →
      let p := x.minFac
      let q := x / p
      F x = (if p ∣ q then p else p - 1) * F q) :
    ∀ x : ℕ, 0 < x → x ≤ N → F x = x.totient := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx hb
    by_cases he : x = 1
    · simp [he, h₁]
    have hp := Nat.minFac_prime he
    have hd := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    have hq := ih (x / x.minFac) (Nat.div_lt_self hx hp.one_lt)
      (by apply Nat.pos_of_ne_zero; intro hh
          rw [hh, mul_zero] at hd
          omega)
      (by have := Nat.div_le_self x x.minFac; omega)
    have hh := ht x (List.mem_range.mpr (by omega)) (by omega)
    dsimp only at hh
    rw [hh, hq]
    conv => rhs; rw [← hd]
    by_cases hc : x.minFac ∣ x / x.minFac
    · rw [if_pos hc, Nat.totient_mul_of_prime_of_dvd hp hc]
    · rw [if_neg hc, Nat.totient_mul_of_prime_of_not_dvd hp hc]

/-- C gives lengths of composite chains, B gives the previous endpoint, and
zero encodes the empty chain. -/
lemma build_chain {N : ℕ} {F C B : ℕ → ℕ} (hf : ∀ x, 0 < x → x ≤ N → F x = x.totient)
    (hl : ∀ x ∈ List.range (N+1), 0 < C x →
      1 < x ∧ x.minFac < x ∧ B x < x ∧ F (B x) ≤ F x ∧ C x ≤ C (B x) + 1)
    (x : ℕ) (hx : x ≤ N) :
    ∃ t : Finset ℕ, C x ≤ t.card ∧ MonotoneOn Nat.totient (t : Set ℕ) ∧
      ∀ z ∈ t, 1 < z ∧ z ≤ x ∧ ¬ z.Prime ∧ z.totient ≤ F x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : 0 < C x
    · obtain ⟨hx1, hnp, hb, hb', hlen⟩ := hl x (List.mem_range.mpr (by omega)) h
      obtain ⟨t, ht, hm, hs⟩ := ih (B x) hb (by omega)
      have hnot : x ∉ t := fun hxt => (not_le.mpr hb) (hs x hxt).2.1
      have he := hf x (by omega) hx
      refine ⟨insert x t, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hnot]
        omega
      · intro i hi j hj hij
        rcases mem_insert.mp hi with hi' | hi'
        · subst i
          rcases mem_insert.mp hj with hj' | hj'
          · subst j; exact le_rfl
          · exact False.elim ((not_le.mpr hb) (hij.trans (hs j hj').2.1))
        · rcases mem_insert.mp hj with hj' | hj'
          · subst j; exact (hs i hi').2.2.2.trans (hb'.trans he.le)
          · exact hm hi' hj' hij
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact ⟨hx1, le_rfl, fun hp => (ne_of_lt hnp) hp.minFac_eq, he.ge⟩
        · obtain ⟨hz1, hz2, hz3, hz4⟩ := hs z hz
          exact ⟨hz1, hz2.trans hb.le, hz3, hz4.trans hb'⟩
    · exact ⟨∅, by omega, by simp [MonotoneOn], by simp⟩

/-- R strictly increases along every chain. W gives the endpoint of
a compatible composite chain for each possible end of the prefix. -/
lemma cert_lemma (F R C B W : ℕ → ℕ) (h₁ : F 1 = 1)
    (ht : ∀ x ∈ List.range 366, 1 < x →
      let p := x.minFac
      let q := x / p
      F x = (if p ∣ q then p else p - 1) * F q)
    (hu : ∀ x ∈ List.range 366, 0 < x → 0 < R x ∧
      ∀ y ∈ List.range x, 0 < y → F y ≤ F x → R y < R x)
    (hl : ∀ x ∈ List.range 366, 0 < C x →
      1 < x ∧ x.minFac < x ∧ B x < x ∧ F (B x) ≤ F x ∧ C x ≤ C (B x) + 1)
    (hw : ∀ x ∈ List.range 366, 0 < x →
      W x ≤ 365 ∧ F (W x) ≤ F x ∧ R x ≤ C (W x) + 3)
    (s : Finset ℕ) (hs : ∀ z ∈ s, 1 ≤ z ∧ z ≤ 365)
    (hm : MonotoneOn Nat.totient (s : Set ℕ)) :
    ∃ t : Finset ℕ, s.card ≤ t.card + 3 ∧ MonotoneOn Nat.totient (t : Set ℕ) ∧
      (∀ z ∈ t, 1 < z ∧ z ≤ 365 ∧ ¬ z.Prime) ∧
      ∀ b : ℕ, (∀ z ∈ s, z.totient ≤ b) → ∀ z ∈ t, z.totient ≤ b := by
  have hf := factor_table (N := 365) h₁ ht
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅, by simp, by simp [MonotoneOn], by simp, by simp⟩
  let x := s.max' hn
  have hx : x ∈ s := s.max'_mem hn
  have hF : ∀ z ∈ s, F z = z.totient :=
    fun z hz => hf z (hs z hz).1 (hs z hz).2
  have hR : ∀ z ∈ s, 0 < R z ∧ ∀ y ∈ s, y < z → R y < R z := by
    intro z hz
    obtain ⟨hz₀, hz₁⟩ := hs z hz
    obtain ⟨hr, hr'⟩ := hu z (List.mem_range.mpr (by omega)) hz₀
    refine ⟨hr, fun y hy hyz => hr' y (List.mem_range.mpr hyz) (hs y hy).1 ?_⟩
    rw [hF y hy, hF z hz]
    exact hm hy hz hyz.le
  have hcard : s.card ≤ R x := by
    have hsub : Set.MapsTo R (s : Set ℕ) ↑(Icc 1 (R x)) := by
      intro z hz
      refine mem_Icc.mpr ⟨(hR z hz).1, ?_⟩
      rcases (show z ≤ x from le_max' s z hz).eq_or_lt with he | hl
      · exact le_of_eq (congrArg R he)
      · exact ((hR x hx).2 z hz hl).le
    have hinj : Set.InjOn R (s : Set ℕ) := by
      intro a ha b hb he
      rcases lt_trichotomy a b with h | h | h
      · exact False.elim (((hR b hb).2 a ha h).ne he)
      · exact h
      · exact False.elim (((hR a ha).2 b hb h).ne he.symm)
    simpa [Nat.card_Icc] using card_le_card_of_injOn R hsub hinj
  obtain ⟨hx₀, hx₁⟩ := hs x hx
  obtain ⟨hw₁, hw₂, hw₃⟩ := hw x (List.mem_range.mpr (by omega)) hx₀
  obtain ⟨t, ht, ht', hprop⟩ := build_chain hf hl (W x) hw₁
  refine ⟨t, by omega, ht', ?_, ?_⟩
  · intro z hz
    obtain ⟨h₁', h₂', h₃', _⟩ := hprop z hz
    exact ⟨h₁', h₂'.trans hw₁, h₃'⟩
  · intro b hb z hz
    exact (hprop z hz).2.2.2.trans (hw₂.trans ((hF x hx).le.trans (hb x hx)))

/- At 365 the 90 unrestricted levels match the 87 composite levels
after dropping three, even when a ceiling is imposed on the final totient.
F lists totients, R and C are full and composite ranks, B points to
composite predecessors, and W selects a replacement endpoint. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
lemma replace_prefix (s : Finset ℕ) (hs : ∀ z ∈ s, 1 ≤ z ∧ z ≤ 365)
    (hm : MonotoneOn Nat.totient (s : Set ℕ)) :
    ∃ t : Finset ℕ, s.card ≤ t.card + 3 ∧ MonotoneOn Nat.totient (t : Set ℕ) ∧
      (∀ z ∈ t, 1 < z ∧ z ≤ 365 ∧ ¬ z.Prime) ∧
      ∀ b : ℕ, (∀ z ∈ s, z.totient ≤ b) → ∀ z ∈ t, z.totient ≤ b := by
  let F : ℕ → ℕ := fun i =>
    22047198843589724016479837424652687805382870304392157358269966139038784327707221870701512142697129037548628943514672279263247259687816293342713384118326506470255089022761119500032893410449869976148568509839336275667426012249214300112318785499205863030738981177621669065221445194765076694877723905472384380447390670909182234199945012653811500114186725833547460315498387448607306178943053923453691029030365998998595817140009035523604434389600350110202883656458255496260455643263769065489588214630254983115822291020635044803649067971080222928016713229606091460168849606751310563670140989524602820777350199398099009848824657465951996847765026630228157841085505706513735766891175137560703615821827675729264672108591338517587737329713468970147883459049370085669694676443134131996099536869992218106112671594710445837695072335486008212970623516207803962136938254541565684682940310153398343609594760829481874578555662624887913498959859779253425169840204305395667054491822306042215603189550056168751616 / 2 ^ (9 * i) % 512
  let R : ℕ → ℕ := fun i =>
    1227088077054552922630328219278808491662290329000468460491669126394146382334173844210775498574896800883493031980551901390107229296451394133035048128898735797101191017378796473490882714006196155138818377974233116939895045917678859944038815904214970160336295278396472300777131856022512985420315894724831644541593891065741803349305826011840027468469257731598336117716101342972391111130885759443832448311421009525628118027026489332325648077944766182323842524016362051331665216869177357343971950359731424192977364872220093416163966592722663297538061697908380807074615830870344011791594878426450990599750539073757214385695646179293841746505555150271643679576175158848769372687511288173835861761713738626705711201775958921699432818662674005245978012249739363410558127113477587072 / 2 ^ (7 * i) % 128
  let C : ℕ → ℕ := fun i =>
    1186146324902323483048913775872324240829294267514341712705074016321109862852292163811231061679332344380528315216634944313364100272317354509010494176133831663703700380695241411181105892565868500480011057684390208383131021536468520373023861905163651056154219866558285952727758650029082540521737092115204773324426042857479660349675269289900900779327100572165666235152302798074391947712501685390905008410470005758172282359811771753226963813921069869576993395623794678311757669366801048048588289933334452926562314799856164672650082297946232556523694211113094577701892869213949948334650727931718141063902415168564539353653299776120286551784408761385591025853741786934952898639188932280963585610487868661198370328627121683110905848231946680322024794473892002107376089314724151296 / 2 ^ (7 * i) % 128
  let B : ℕ → ℕ := fun i =>
    27808622669057030418441304716824884807335676364493081317864229882777469885586606566615486221713405847513194753964453890192290554967247893738917202576561164711986597153068017695010460807213754981766642905829347770463558281335656426718421494426039009252064678847134393518866122576936667520659311016976796881634131507203091766454101839155180353118232470919099613217146858894481927550799849875163276299989525335512322534685412303365234415563760302891296054076459351606334374027289538345364106852659513456909261712237328599831929689324153333251599346608878106022737437767995499013353204393705669412910235621629450877776137212334326201779658254568951395730904015472947538228698500716488722094589972586952228121061826111640294926580864169612899780364337279232634959408968928113414286739957050099967192806169397361876595761181173557011527403133651350230484548837465293835946054209374945559361254963323083950361959229255611900443666835395435258940721245930359610650285402832607826382913411032692031488 / 2 ^ (9 * i) % 512
  let W : ℕ → ℕ := fun i =>
    27968897864039838246420073880205032449846723067976748581731597102325404071548441630241234516482774826440723992103331773287470881847691976929030466389148394278069831662953290258362275007171709992233551724515777485599510060123024361482829392882808912671119842402091548215349300690590085373184100102269791690783122666638482159875325440428511851304903420074350931055599819440208708411284009837357305943762495095817419245916533097587762443692453946089466145136337096789981686185739532297334785415793662402270273978404932515091598734053776865490867213375451766712020277773758119225417814438328092840514385725918623734878777260840354345380263747172028768682124798485135299048114739293814972301717116934155875070216026670082540746225676715944293268671378817696835525858061625300773777146687114090050564460133174929502014221478625786411411814473670958582093966609857372294017321964291559117218041140315076140413513243325904704370269768739579333103177884713658010860087638413899628113127165103959965696 / 2 ^ (9 * i) % 512
  refine cert_lemma F R C B W ?_ ?_ ?_ ?_ ?_ s hs hm
  · rfl
  · unfold F
    decide +kernel
  · unfold F R
    decide +kernel
  · unfold F C B
    decide +kernel
  · unfold F R C W
    decide +kernel

/- A composite chain of length 145 ending at 724 with final totient 360.
Here C and B need entries only on this one chain. -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
lemma seed_chain :
    ∃ t : Finset ℕ, Nat.primeCounting 364 + Nat.primeCounting (364 / 2) + 31 ≤ t.card ∧
      MonotoneOn Nat.totient (t : Set ℕ) ∧
      ∀ z ∈ t, 1 < z ∧ z ≤ 2 * 364 ∧ ¬ z.Prime ∧ z.totient < 364 := by
  let F : ℕ → ℕ := fun i =>
    10328484958989103736417804430508527270360047253829235496844145764239605111213979255914204934947714937401661560584110722448219271612740260861573342894648390345338373595803456107104861599950891451328433614985861711967457228507355445856032334367356021296147612510323487917729745424746149245046313230583574961810120310892368678050049454137357026948607207732585730260162295123741631080195842751376423781159053983262617137733620904096588221780026777301604965942662614603933173673504418680054122405973474701113103292397451547616117890063663887547924935456194506395672433557546961788733772356105209740739709357587298459437380747048541395465791569754267556354181186494106842614036295667389828202575561185689159382126860309123907248217975337672021138792933113238794500580595998168559385127638354571296011355474486472243749076848320301741429089822824251286409131616037149842091896658688061841710676566135103114609950752301153238813725689492288337906782613784382102436369480091649100709851666301002533654455171252279898792746625247246856247392392487917822562575005527548987117103116018038986034221103545246929174834547814213126214326218153191489634111531615056442173222099546660140518546656986460790901970148008327281578065303072553704136916022905336686477964764424878853300674091357970319344302649668039738027349400754842374368432753528150033357637882956258888929589288081498879182929236348092621218049700808622084955040631849217320773418150294759656104157800882990721154952915143665776158924751161805480272399737329703500470095326213938564251677210966991824125691102182068803434886623012938700711020387991279432148394662606802197630179889331356088963196875897337395472843369502669513766662867339894349537879546904646146816707097570497827027488871107552274107187132796811561851416932740020478438305359878605314779295033494147216574753132592592178214197000892084447893434076319408531638098759426587109167162229767291162614381750355094028508142984982132463770250426427958387175927954110732538121834280141658187279521384963580401530271175367864266134879987047211620382906203296568837245241016231916339999611216919689539784553659528297592781596963280081291017967993109528916936507145877036005852160 / 2 ^ (10 * i) % 1024
  let C : ℕ → ℕ := fun i =>
    533461261976383343806564327250926877457846481836561142146002287348951362236255962262689103069833127250657304157795458440626492402627330175957835370972563227280740920829228397075467783355608607891271150619714923994441787679773203928023731226555003281409049748100263189044561473187816799421820433211852827801321258346934885005232442499920314090180595668615664728056199781365061049020364312613950576169269704813718027678983763426588634225793329534350636998636743927804550882322509702249887499398942310374227710156147795272814044687334602710750094797696114542231252279572108742349859667211363545256877533971121348603545058121846379622003844388979346376683926517924494358092125240386071960681018318363563775886316194945254836852046749794848527942034666723582435763742438109549930142258399626397496626677525505287303902782767732607842447710639981884486146541907635061083707711151871051630863591099093623667257832677511727725481754740354852975825229504562541180262115336400355890946646574029908077935200572652451832573177896877821281098180137616717131835465874295232669874472872207829114417271012967127182280929783053364645704128125263146663051713103473633577085210622809987710781576764018193274666200637297823747216761994895025660903915104890779288123916507200152602556636878321000474778325415203748317477682407249751926177664093883826234049490528397565384543147751649003609406974322530754408262935528613630601486350269372796838923307715668074683446350608328208669518610209173682916697665458273790038951469734961914593358442568210344005717468834304082855455086606578246835388340902809824346275538752725376771382264088696241957346320333499860327309809352015052269318042429599686248703367707369939476654700066838796440642577992274865834077653270160998400 / 2 ^ (8 * i) % 256
  let B : ℕ → ℕ := fun i =>
    20572783296403162861334003430706128429038143300555567599331903906659649609361681539903406008787674848251554396846027861454781208227083398372459916464832147748083368109315661579199778990533954466480633824550019594386340539951607735486842173966109143522834993319839376001009260974224776877277777417077738243563868433903730363438418563306728744099740491867658408404752669903331172745999302803537489670184304593480976909489018160702164797039016097666405378933139106194599343295003813083405523073938651726735966664993701336869399911335609434463989814847651351362799285876986157444797382260832175820258039891791852338283888117933996679586507904468153867864444283832094351918739364435866445126402651825850469343475876474277885555944768806716706075467526010556452148703234762157757691770136857224644632009069688620616120800533189548741573389223318570801454342167342608919952695355576534382154421224544167074854375158034381246728422395057194769380245351391376773901231441466122334624941727566643821086001465258380243602830469610319857069963937757401445315685328033821447311974890945241951421485663621745829409835759788182671853519759177413566775016479219160349494795299752852689369209505306644406934199846197220711338602413695719533711652826969949169249914158162306118935709324253558848097514342042957340085804985988524475507598337434672884602291114905222589474866659986069812028472608924518514357942359031931574041824226553623209969706362062744705089426652982265373008891072345773979893617050344905460741241542112358037335188900126094023025201878134591190626377277263592055538040721091410996838648571879727054187842992569639917179710395296639165073229940340335020730671578332522028113999606844540118053344026059910525566315626576021084991192325721572577884439197595655647388328108755276068076368500665101095635617121645931898087596868324596996173175127979428361488148329922882374168620104617412167118708923340123967689847560418002764135450774342733520953796911385839017539887177172675490081851172543005723894854046478836048080845442380211141634314347826534648900712208630988795704247730162039337904878099523500773221229486120696542896950260420745084179378025001901523092379695091539234521088 / 2 ^ (10 * i) % 1024
  have hf := factor_table (N := 724) (F := F) (by rfl) (by unfold F; decide +kernel)
  obtain ⟨t, ht, hm, hs⟩ := build_chain (B := B) (C := C) hf
    (by unfold F C B; decide +kernel) 724 (by decide)
  have h₁ : Nat.primeCounting 364 = 72 := by decide +kernel
  have hhalf : Nat.primeCounting (364 / 2) = 42 := by decide +kernel
  have h₂ : C 724 = 145 := by unfold C; decide +kernel
  have h₃ : F 724 = 360 := by unfold F; decide +kernel
  refine ⟨t, by omega, hm, ?_⟩
  intro z hz
  obtain ⟨ha, hb, hc, hd⟩ := hs z hz
  exact ⟨ha, by omega, hc, by omega⟩

lemma pi_step (m : ℕ) : Nat.primeCounting (m + 1) =
    Nat.primeCounting m + if (m + 1).Prime then 1 else 0 := by
  exact Nat.count_succ _ _

/-- A new element is needed exactly when the half index is prime or
twice a prime. The new totient is m or m-1, respectively. -/
lemma double_step (m : ℕ) (hm : 364 ≤ m) :
    (Nat.primeCounting (m+1) + Nat.primeCounting ((m+1)/2) =
       Nat.primeCounting m + Nat.primeCounting (m/2)) ∨
    (Nat.primeCounting (m+1) + Nat.primeCounting ((m+1)/2) =
       Nat.primeCounting m + Nat.primeCounting (m/2) + 1 ∧
       m - 1 ≤ (2 * (m+1)).totient ∧ (2 * (m+1)).totient ≤ m) := by
  rw [pi_step m]
  by_cases he : (m+1)/2 = m/2
  · have ho : Odd (m+1) := ⟨m/2, by omega⟩
    rw [he]
    by_cases hp : (m+1).Prime
    · rw [if_pos hp, Nat.totient_two_mul_of_odd ho, Nat.totient_prime hp]
      omega
    · rw [if_neg hp]
      omega
  · let q := m/2 + 1
    have hq : m+1 = 2*q := by dsimp [q]; omega
    have hq1 : 1 < q := by omega
    have hnp : ¬ (m+1).Prime := by
      rw [hq]
      exact Nat.not_prime_mul (by decide) hq1.ne'
    rw [if_neg hnp, show (m+1)/2 = m/2 + 1 by omega, pi_step (m/2)]
    by_cases hp : (m/2 + 1).Prime
    · rw [if_pos hp]
      have hnd : ¬ q ∣ 4 := by
        intro hd
        have := Nat.le_of_dvd (by decide : 0 < 4) hd
        omega
      have hf : (2 * (m+1)).totient = (q-1) * 2 := by
        rw [show 2 * (m+1) = q * 4 by omega,
          Nat.totient_mul_of_prime_of_not_dvd (show q.Prime from hp) hnd]
        rw [show Nat.totient 4 = 2 by decide +kernel]
      omega
    · rw [if_neg hp]
      omega

/-- Start with the 145-element seed. Extend to 2m using both twice
each prime above 364 and four times each prime above 182. -/
lemma doubled_chain (m : ℕ) (hm : 364 ≤ m) :
    ∃ t : Finset ℕ, Nat.primeCounting m + Nat.primeCounting (m / 2) + 31 ≤ t.card ∧
      MonotoneOn Nat.totient (t : Set ℕ) ∧
      ∀ z ∈ t, 1 < z ∧ z ≤ 2 * m ∧ ¬ z.Prime ∧ z.totient < m := by
  induction m, hm using Nat.le_induction with
  | base => exact seed_chain
  | succ m hm ih =>
    obtain ⟨t, ht, hd, hs⟩ := ih
    rcases double_step m hm with hpi | ⟨hpi, hf₀, hf₁⟩
    · rw [hpi]
      refine ⟨t, ht, hd, ?_⟩
      intro z hz
      obtain ⟨ha, hb, hc, he⟩ := hs z hz
      exact ⟨ha, by omega, hc, by omega⟩
    · let w := 2 * (m+1)
      have hnp : ¬ w.Prime := Nat.not_prime_mul (by decide) (by omega)
      have hf : m - 1 ≤ w.totient := hf₀
      have hf' : w.totient ≤ m := hf₁
      have hg : 2 * m < w := by dsimp [w]; omega
      have hw : w ∉ t := fun h => (not_le.mpr hg) (hs w h).2.1
      refine ⟨insert w t, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hw]
        omega
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with hx' | hx'
        · subst x
          rcases mem_insert.mp hy with hy' | hy'
          · subst y; exact le_rfl
          · exact False.elim ((not_le.mpr hg) (hxy.trans (hs y hy').2.1))
        · rcases mem_insert.mp hy with hy' | hy'
          · subst y
            have := (hs x hx').2.2.2
            omega
          · exact hd hx' hy' hxy
      · intro z hz
        rcases mem_insert.mp hz with hz' | hz'
        · subst z; exact ⟨by omega, le_rfl, hnp, by omega⟩
        · obtain ⟨ha, hb, hc, he⟩ := hs z hz'
          exact ⟨ha, by omega, hc, by omega⟩

/-- For a suffix beginning at x with 2 phi(x) ≤ x, the doubled chain
up to 2(phi(x)-1) is disjoint from it and can be placed before it.
Apply the global composite bound to this concatenation. -/
lemma low_cost (h₁ : H1) {n x : ℕ} {s : Finset ℕ}
    (hx : x ∈ s) (hf : 365 ≤ x.totient) (hl : 2 * x.totient ≤ x)
    (hs : ∀ y ∈ s, 1 < y ∧ y ≤ n ∧ ¬ y.Prime)
    (hm : MonotoneOn Nat.totient (s : Set ℕ)) :
    Nat.primeCounting (x.totient - 1) + Nat.primeCounting ((x.totient - 1) / 2) +
      (s.filter fun z => ¬ z < x).card ≤ Nat.primeCounting n + 30 := by
  let m := x.totient - 1
  have he : m + 1 = x.totient := Nat.sub_add_cancel (by omega)
  have hxn := (hs x hx).2.1
  obtain ⟨t, hc, ht, ht'⟩ := doubled_chain m (by omega)
  let v := s.filter (fun z => ¬ z < x)
  have hv : ∀ z ∈ v, z ∈ s ∧ x ≤ z := by
    intro z hz
    exact ⟨(mem_filter.mp hz).1, le_of_not_gt (mem_filter.mp hz).2⟩
  have hdis : Disjoint t v := by
    apply disjoint_left.mpr
    intro z hz hz'
    have := (ht' z hz).2.1
    have := (hv z hz').2
    omega
  have hu : (t ∪ v).card ≤ Nat.primeCounting n + 61 := by
    apply h₁ n (by omega)
    · intro z hz
      rcases mem_union.mp hz with hz' | hz'
      · obtain ⟨ha, hb, hnp', _⟩ := ht' z hz'
        exact ⟨ha, by omega, hnp'⟩
      · exact hs z (hv z hz').1
    · intro i hi j hj hij
      rcases mem_union.mp hi with hi' | hi' <;> rcases mem_union.mp hj with hj' | hj'
      · exact ht hi' hj' hij
      · obtain ⟨hjs, hxj⟩ := hv j hj'
        have hφ := (ht' i hi').2.2.2
        have hφ' := hm hx hjs hxj
        omega
      · have hi' := (hv i hi').2
        have hj' := (ht' j hj').2.1
        omega
      · exact hm (hv i hi').1 (hv j hj').1 hij
  rw [card_union_of_disjoint hdis] at hu
  change Nat.primeCounting m + Nat.primeCounting (m / 2) + v.card ≤ _
  omega

/-- Removing the multiples of the least prime divisor loses at least the cofactor. -/
lemma cofactor_loss {x : ℕ} (hx : 1 < x) :
    x.totient + x / x.minFac ≤ x := by
  let r := x.minFac
  let q := x / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrq : r * q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have ha : Set.MapsTo (fun i => r * i) (↑(range q) : Set ℕ)
      ↑((range x).filter fun i => ¬x.Coprime i) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · have hit := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hr.pos
      exact hit.trans_eq hrq
    · intro hc
      have hh := (hc.coprime_dvd_left (show r ∣ x from Nat.minFac_dvd x)).coprime_dvd_right
        (show r ∣ r * i from dvd_mul_right _ _)
      exact hr.ne_one (by simpa using hh)
  have hb : Set.InjOn (fun i => r * i) (↑(range q) : Set ℕ) := by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hr.pos he
  have h := card_le_card_of_injOn _ ha hb
  rw [card_range] at h
  rw [Nat.totient_eq_card_coprime]
  have hc := card_filter_add_card_filter_not (s := range x) (fun i => x.Coprime i)
  rw [card_range] at hc
  exact (Nat.add_le_add_left h _).trans hc.le

lemma cofactor_gt_one {x : ℕ} (hx : 1 < x) (hn : ¬ x.Prime) :
    1 < x / x.minFac := by
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  by_contra! hb
  rcases Nat.eq_zero_or_pos (x / x.minFac) with hz | hz
  · rw [hz, mul_zero] at he
    omega
  · rw [le_antisymm hb hz, mul_one] at he
    exact hn (he ▸ hp)

/-- On the short interval the cofactor is prime too. Otherwise minFac(x)^2
is at most the cofactor, so x^2 is at most its cube. -/
lemma short_factor {p n x : ℕ} (hpx : p < x) (hxn : x ≤ n)
    (hxx : 1 < x) (hnp : ¬x.Prime) (hf : p ≤ x.totient + 1)
    (hshort : (n + 1 - p)^3 ≤ p^2) :
    (x / x.minFac).Prime ∧ p + x / x.minFac ≤ x + 1 := by
  let r := x.minFac
  let q := x / r
  have hrq : r * q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hl : p + q ≤ x + 1 := by
    have : x.totient + q ≤ x := cofactor_loss hxx
    omega
  refine ⟨?_, hl⟩
  change q.Prime
  by_contra hq
  have hq1 : 1 < q := cofactor_gt_one hxx hnp
  have hd : q ∣ x := ⟨r, hrq.symm.trans (Nat.mul_comm r q)⟩
  have hr : r ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans hd)
  have hr2 : r^2 ≤ q :=
    (Nat.pow_le_pow_left hr 2).trans (Nat.minFac_sq_le_self (by omega) hq)
  have hlt : p^2 < x^2 := by nlinarith
  apply hlt.not_ge
  calc
    x^2 = r^2 * q^2 := by rw [← mul_pow, hrq]
    _ ≤ q * q^2 := Nat.mul_le_mul_right _ hr2
    _ = q^3 := by ring
    _ ≤ (n + 1 - p)^3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ p^2 := hshort

lemma floor_lt {x : ℕ} (hx : 1 < x) (hn : ¬x.Prime) :
    x.totient + 1 < x := by
  have hl := cofactor_loss hx
  have hq := cofactor_gt_one hx hn
  omega

lemma odd_of_high {x : ℕ} (hx : 1 < x) (hh : x < 2 * x.totient) : Odd x := by
  have hnd : ¬ 2 ∣ x := by
    intro hd
    have h := cofactor_loss hx
    rw [(Nat.minFac_eq_two_iff x).mpr hd] at h
    omega
  exact ⟨x / 2, by omega⟩

/-- Normalize the interval to its maximum and its first totient plus one.
A violation with no smaller witness has to obey both rank restrictions in H3. -/
lemma high_tail (h₂ : H2) (h₃ : H3) (s : Finset ℕ) :
    ∀ p n : ℕ, 365 < p → p ≤ n →
    (∀ x ∈ s, p < x ∧ x ≤ n ∧ ¬ x.Prime ∧ p ≤ x.totient + 1) →
    (∀ x ∈ s, x < 2 * x.totient) →
    MonotoneOn Nat.totient (s : Set ℕ) →
    Nat.primeCounting p + s.card ≤ Nat.primeCounting n := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro b m hb hbm hs hhi hm
    rcases s.eq_empty_or_nonempty with he | hne
    · simpa [he] using Nat.monotone_primeCounting hbm
    let n := s.max' hne
    let a := s.min' hne
    let p := a.totient + 1
    have hn : n ∈ s := s.max'_mem hne
    have ha : a ∈ s := s.min'_mem hne
    have hbp : b ≤ p := (hs a ha).2.2.2
    have hp := hb.trans_le hbp
    have hnorm : ∀ x ∈ s, p < x ∧ x ≤ n ∧ ¬x.Prime ∧ p ≤ x.totient + 1 := by
      intro x hx
      obtain ⟨hx₁, _, hnp, _⟩ := hs x hx
      have hf : p ≤ x.totient + 1 :=
        Nat.add_le_add_right (hm ha hx (s.min'_le x hx)) 1
      exact ⟨hf.trans_lt (floor_lt (by omega) hnp), s.le_max' x hx, hnp, hf⟩
    have hpn := (hnorm n hn).1
    suffices h : Nat.primeCounting p + s.card ≤ Nat.primeCounting n from
      (Nat.add_le_add_right (Nat.monotone_primeCounting hbp) _).trans
        (h.trans (Nat.monotone_primeCounting (hs n hn).2.1))
    rcases le_or_gt ((n + 1 - p)^3) (p^2) with hshort | hlong
    · have ht : s ⊆ (Ioc p n).filter (fun x =>
          (x / x.minFac).Prime ∧ p + x / x.minFac ≤ x + 1) := by
        intro x hx
        obtain ⟨hpx, hxn, hnp, hf⟩ := hnorm x hx
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpx, hxn⟩,
          short_factor hpx hxn (by omega) hnp hf hshort⟩
      exact (Nat.add_le_add_left (card_le_card ht) _).trans (h₂ p n hp hpn hshort)
    by_contra! hbad
    apply hbad.not_ge
    refine h₃ p n hp hpn hlong s hn ⟨a, ha, rfl⟩ ?_ hm ?_ ?_
    · intro x hx
      obtain ⟨hpx, hxn, hnp, hf⟩ := hnorm x hx
      exact ⟨hpx, hxn, hnp, hf, odd_of_high (by omega) (hhi x hx), hhi x hx⟩
    · intro x hx hxn
      have hlt : s.filter (· ≤ x) ⊂ s := filter_ssubset.mpr ⟨n, hn, not_le.mpr hxn⟩
      apply ih _ hlt p x hp (hnorm x hx).1.le
      · intro y hy
        obtain ⟨hys, hyx⟩ := mem_filter.mp hy
        obtain ⟨hpy, _, hnp, hf⟩ := hnorm y hys
        exact ⟨hpy, hyx, hnp, hf⟩
      · exact fun y hy => hhi y (mem_filter.mp hy).1
      · exact hm.mono (show ↑(s.filter (· ≤ x)) ⊆ (s : Set ℕ) from
          fun _ hy => (mem_filter.mp hy).1)
    · intro x hx hpre
      obtain ⟨z, hz⟩ := hpre
      obtain ⟨hzs, hzx⟩ := mem_filter.mp hz
      have hlt : s.filter (fun y => ¬ y < x) ⊂ s :=
        filter_ssubset.mpr ⟨z, hzs, not_not.mpr hzx⟩
      obtain ⟨hpx, hxn, hnp, hf⟩ := hnorm x hx
      have hfx : x.totient + 1 < x := floor_lt (by omega) hnp
      have ht := ih _ hlt (x.totient + 1) n (hp.trans_le hf)
        (hfx.le.trans hxn) (by
          intro y hy
          obtain ⟨hys, hyx⟩ := mem_filter.mp hy
          have hxy := le_of_not_gt hyx
          obtain ⟨_, hyn, hnp', _⟩ := hnorm y hys
          exact ⟨hfx.trans_le hxy, hyn, hnp', Nat.add_le_add_right (hm hx hys hxy) 1⟩)
        (fun y hy => hhi y (mem_filter.mp hy).1)
        (hm.mono (fun _ hy => (mem_filter.mp hy).1))
      have hc := card_filter_add_card_filter_not (s := s) (fun y => y < x)
      omega

/-- Split at the first term whose totient is at most half the index.
If there is such a term, the cost of the high prefix fits entirely in
the length of the chain placed before the low suffix, less 61. -/
lemma tail_bound (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) (s : Finset ℕ)
    (p n : ℕ) (hp : 365 < p) (hpn : p ≤ n)
    (hs : ∀ x ∈ s, p < x ∧ x ≤ n ∧ ¬ x.Prime ∧ p ≤ x.totient + 1)
    (hm : MonotoneOn Nat.totient (s : Set ℕ)) :
    Nat.primeCounting p + s.card ≤ Nat.primeCounting n := by
  let low := s.filter (fun x => 2 * x.totient ≤ x)
  by_cases hl : low.Nonempty
  · let x := low.min' hl
    have hmem : x ∈ low := low.min'_mem hl
    obtain ⟨hx, hxlow⟩ := mem_filter.mp hmem
    have hf := (hs x hx).2.2.2
    have hcost := low_cost (n := n) h₁ hx (by omega) hxlow (by
      intro y hy
      obtain ⟨hpy, hyn, hnp, _⟩ := hs y hy
      exact ⟨by omega, hyn, hnp⟩) hm
    have hpre := h₄ p x.totient hp hf (s.filter (· < x)) (by
      intro y hy
      obtain ⟨hys, hyx⟩ := mem_filter.mp hy
      obtain ⟨hpy, _, hnp, hyf⟩ := hs y hys
      have hh : y < 2 * y.totient := by
        by_contra! h
        have hy' : y ∈ low := mem_filter.mpr ⟨hys, h⟩
        exact (not_le.mpr hyx) (low.min'_le y hy')
      exact ⟨hpy, hnp, odd_of_high (by omega) hh, hh, hyf, hm hys hx hyx.le⟩)
      (hm.mono (fun _ hy => (mem_filter.mp hy).1))
    have hc := card_filter_add_card_filter_not (s := s) (fun y => y < x)
    omega
  · apply high_tail h₂ h₃ s p n hp hpn hs _ hm
    intro x hx
    by_contra! h
    exact hl ⟨x, mem_filter.mpr ⟨hx, h⟩⟩

/-- With no selected prime past 365, replace just the short prefix. -/
lemma no_late_prime (h₁ : H1) (n : ℕ) (hn : 365 ≤ n) (s : Finset ℕ)
    (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ n)
    (hm : MonotoneOn Nat.totient (s : Set ℕ))
    (hnp : ∀ x ∈ s, 365 < x → ¬x.Prime) :
    s.card ≤ Nat.primeCounting n + 64 := by
  let u := s.filter (· ≤ 365)
  let v := s.filter (fun x => ¬ x ≤ 365)
  have hu : ∀ x ∈ u, 1 ≤ x ∧ x ≤ 365 := by
    intro x hx
    exact ⟨(hs x (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hv : ∀ x ∈ v, x ∈ s ∧ 365 < x := by
    intro x hx
    exact ⟨(mem_filter.mp hx).1, lt_of_not_ge (mem_filter.mp hx).2⟩
  obtain ⟨t, hsize, ht, ht', hcap⟩ := replace_prefix u hu
    (hm.mono (fun _ hx => (mem_filter.mp hx).1))
  have hdis : Disjoint t v := by
    apply disjoint_left.mpr
    exact fun x hx hx' => (not_lt.mpr (ht' x hx).2.1) (hv x hx').2
  have hbound : (t ∪ v).card ≤ Nat.primeCounting n + 61 := by
    apply h₁ n hn
    · intro x hx
      rcases mem_union.mp hx with hx' | hx'
      · obtain ⟨hx₁, hx₂, hx₃⟩ := ht' x hx'
        exact ⟨hx₁, hx₂.trans hn, hx₃⟩
      · obtain ⟨hxs, hxg⟩ := hv x hx'
        exact ⟨by omega, (hs x hxs).2, hnp x hxs hxg⟩
    · intro x hx y hy hxy
      rcases mem_union.mp hx with hx' | hx' <;> rcases mem_union.mp hy with hy' | hy'
      · exact ht hx' hy' hxy
      · obtain ⟨hys, hyg⟩ := hv y hy'
        apply hcap y.totient _ x hx'
        intro z hz
        exact hm (mem_filter.mp hz).1 hys ((hu z hz).2.trans hyg.le)
      · exact False.elim ((not_le.mpr (hv x hx').2) (hxy.trans (ht' y hy').2.1))
      · exact hm (hv x hx').1 (hv y hy').1 hxy
  rw [card_union_of_disjoint hdis] at hbound
  have hcard : u.card + v.card = s.card := card_filter_add_card_filter_not (· ≤ 365)
  omega

lemma count_at_prime {p : ℕ} (hp : p.Prime) :
    Nat.primeCounting p = Nat.primeCounting (p - 1) + 1 := by
  have h := hp.pos
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.sub_add_cancel h, Nat.count_succ, if_pos hp]

/-- Charge the final run to the primes after the last chosen large prime.
Removing that prime makes the induction strict even if the run is empty. -/
lemma all_chains (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) (s : Finset ℕ) :
    ∀ n : ℕ, 365 ≤ n → (∀ x ∈ s, 1 ≤ x ∧ x ≤ n) →
      MonotoneOn Nat.totient (s : Set ℕ) → s.card ≤ Nat.primeCounting n + 64 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro n hn hs hm
    let primes := s.filter (fun x => 365 < x ∧ x.Prime)
    by_cases hpr : primes.Nonempty
    · let p := primes.max' hpr
      have hmem : p ∈ primes := primes.max'_mem hpr
      obtain ⟨hps, hb, hp⟩ := mem_filter.mp hmem
      have hpn := (hs p hps).2
      let u := s.filter (· < p)
      let v := s.filter (fun x => ¬ x < p)
      have hu : u ⊂ s := filter_ssubset.mpr ⟨p, hps, lt_irrefl p⟩
      have hfront : u.card ≤ Nat.primeCounting (p - 1) + 64 := by
        apply ih u hu (p-1) (by omega)
        · intro x hx
          obtain ⟨hxs, hxp⟩ := mem_filter.mp hx
          exact ⟨(hs x hxs).1, by omega⟩
        · exact hm.mono (fun _ hx => (mem_filter.mp hx).1)
      have htail : Nat.primeCounting p + (v.erase p).card ≤ Nat.primeCounting n := by
        apply tail_bound h₁ h₂ h₃ h₄ _ p n hb hpn
        · intro x hx
          obtain ⟨hne, hxv⟩ := mem_erase.mp hx
          obtain ⟨hxs, hxp⟩ := mem_filter.mp hxv
          have hpx : p < x := by omega
          refine ⟨hpx, (hs x hxs).2, ?_, ?_⟩
          · intro hprime
            have hxp' : x ∈ primes := mem_filter.mpr ⟨hxs, hb.trans hpx, hprime⟩
            exact (not_le.mpr hpx) (primes.le_max' x hxp')
          · have hf := hm hps hxs hpx.le
            rw [Nat.totient_prime hp] at hf
            omega
        · exact hm.mono (fun _ hx => (mem_filter.mp (mem_erase.mp hx).2).1)
      have hv : p ∈ v := mem_filter.mpr ⟨hps, lt_irrefl p⟩
      have hv' := card_erase_add_one hv
      have hc : u.card + v.card = s.card := card_filter_add_card_filter_not (· < p)
      have he := count_at_prime hp
      omega
    · apply no_late_prime h₁ n hn s hs hm
      intro x hx hx' hp
      exact hpr ⟨x, mem_filter.mpr ⟨hx, hx', hp⟩⟩

lemma bound_of_sets {n b : ℕ}
    (h : ∀ s : Finset ℕ, s ⊆ range n → phiNondec s → s.card ≤ b) :
    phiLNDS n ≤ b := by
  classical
  unfold phiLNDS
  apply Finset.max'_le
  intro m hm
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hs
  exact h s (mem_powerset.mp hs) hd

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a365400_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n hn
  apply bound_of_sets
  intro s hs hd
  let f : ℕ → ℕ := fun i => i + 1
  have hinj : Function.Injective f := fun _ _ h => Nat.succ.inj h
  rw [← card_image_of_injective s hinj]
  apply all_chains h₁ h₂ h₃ h₄ _ n (by omega)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hs hi)
    dsimp [f]
    omega
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    rcases hxy.eq_or_lt with h | h
    · rw [h]
    · exact hd i j hi hj (Nat.lt_of_succ_lt_succ h)

end OMA.R_oeis_a365400_R1_H2_R1_H2_R1
