import OMAReductions.R_oeis_a072540_c2_R1

-- Step oeis-a072540-c2.R1.H2
-- Credit: @charlesbreeze
-- Credit: GPT-6 (prefix certificate and proof)
-- Credit: @Zihanbubu (phase reduction and prefix specification)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413233
-- Credit: Jud McCranie (A072540), Left to Solve (corrected statement)
-- Source: https://oeis.org/A072540
-- Source: https://oeis.org/A002858

namespace OMA.UlamPrefix
open OMA.S_oeis_a072540_c2

/- Each bit of sums marks a sum of two distinct indices, and each bit of
   repeated marks a sum with at least two representations. On adjoining y,
   shifting the old values by y gives the new sums, each with multiplicity one. -/
private structure State where
  values : ℕ
  sums : ℕ
  repeated : ℕ
  last : ℕ
  ok : Bool

private def uniqueSums (s : State) := s.sums ^^^ s.repeated

private def gapOK (g : ℕ) : Bool :=
  decide (g ≠ 23 ∧ g ≠ 26 ∧ g ≠ 28 ∧ g ≠ 31 ∧ g ≠ 33)

private def validStep (s : State) (y : ℕ) : Bool :=
  let g := y - s.last
  decide (s.last < y) && gapOK g &&
    decide (((uniqueSums s >>> (s.last + 1)) % (1 <<< g)) = 1 <<< (g - 1))

private def advance (s : State) (n y : ℕ) : State :=
  let add := s.values <<< y
  ⟨s.values ||| (1 <<< y), s.sums ||| add,
    s.repeated ||| (s.sums &&& add), y,
    (decide (n < 2) || validStep s y) && s.ok⟩

private def scan (v : ℕ → ℕ) : ℕ → State
  | 0 => ⟨0, 0, 0, 0, true⟩
  | n+1 => advance (scan v n) n (v n)

private theorem values_iff (v : ℕ → ℕ) (n x : ℕ) :
    (scan v n).values.testBit x = true ↔ ∃ i < n, v i = x := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    simp only [scan, advance, Nat.testBit_or, Bool.or_eq_true, ih,
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr (congrArg v h.symm)

private theorem shifted (v : ℕ → ℕ) (n x : ℕ) :
    ((scan v n).values <<< v n).testBit x = true ↔ ∃ i < n, v i + v n = x := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, values_iff]
  constructor
  · rintro ⟨le, i, hi, eq⟩
    exact ⟨i, hi, by omega⟩
  · rintro ⟨i, hi, eq⟩
    exact ⟨by omega, i, hi, by omega⟩

private def pairs (v : ℕ → ℕ) (n x : ℕ) :=
  ((Finset.range n).product (Finset.range n)).filter fun ij =>
    ij.1 < ij.2 ∧ v ij.1 + v ij.2 = x

private theorem mem_pairs {v : ℕ → ℕ} {n x i j : ℕ} :
    (i, j) ∈ pairs v n x ↔ i < j ∧ j < n ∧ v i + v j = x := by
  simp [pairs]
  omega

private theorem new_pair {v : ℕ → ℕ} {n : ℕ}
    (inc : ∀ i j, i < j → j < n → v i < v j) (x : ℕ) :
    representations v (n+1) x = representations v n x +
      (((scan v n).values <<< v n).testBit x).toNat := by
  change (pairs v (n+1) x).card = (pairs v n x).card + _
  cases eq : ((scan v n).values <<< v n).testBit x with
  | false =>
    have same : pairs v (n+1) x = pairs v n x := by
      ext ⟨i,j⟩
      rw [mem_pairs, mem_pairs]
      by_cases e : j = n
      · subst j
        have no : ¬ (i < n ∧ v i + v n = x) := fun h =>
          Bool.false_ne_true (eq.symm.trans ((shifted v n x).mpr ⟨i,h⟩))
        omega
      · omega
    rw [same]
    rfl
  | true =>
    obtain ⟨k, hk, h⟩ := (shifted v n x).mp eq
    have same : pairs v (n+1) x = insert (k,n) (pairs v n x) := by
      ext ⟨i,j⟩
      rw [mem_pairs, Finset.mem_insert, mem_pairs, Prod.mk.injEq]
      by_cases e : j = n
      · subst j
        have eqi : i < n → v i + v n = x → i = k := by
          intro hi hx
          rcases lt_trichotomy i k with lt | he | gt
          · have := inc i k lt hk
            omega
          · exact he
          · have := inc k i gt hi
            omega
        constructor
        · intro he
          exact Or.inl ⟨eqi he.1 he.2.2, rfl⟩
        · rintro (⟨rfl, _⟩ | hbad)
          · exact ⟨hk, by omega, h⟩
          · exact (lt_irrefl n hbad.2.1).elim
      · omega
    have miss : (k, n) ∉ pairs v n x := by simp [mem_pairs]
    rw [same, Finset.card_insert_of_notMem miss]
    rfl

private theorem masks {v : ℕ → ℕ} (x n : ℕ)
    (inc : ∀ i j, i < j → j < n → v i < v j) :
    ((scan v n).sums.testBit x = true ↔ 0 < representations v n x) ∧
    ((scan v n).repeated.testBit x = true ↔ 1 < representations v n x) := by
  induction n with
  | zero => simp [scan, representations]
  | succ n ih =>
    have prev : ∀ i j, i < j → j < n → v i < v j := fun i j lt hj =>
      inc i j lt (Nat.lt_succ_of_lt hj)
    obtain ⟨a, b⟩ := ih prev
    rw [new_pair prev]
    simp only [scan, advance, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
      Bool.and_eq_true, a, b]
    cases ((scan v n).values <<< v n).testBit x <;> simp
    omega

private theorem unique_iff {v : ℕ → ℕ} {n : ℕ}
    (inc : ∀ i j, i < j → j < n → v i < v j) (x : ℕ) :
    (uniqueSums (scan v n)).testBit x = true ↔ representations v n x = 1 := by
  obtain ⟨h, k⟩ := masks x n inc
  rw [uniqueSums, Nat.testBit_xor]
  cases a : (scan v n).sums.testBit x <;> cases b : (scan v n).repeated.testBit x <;>
    simp [a, b] at h k ⊢ <;> omega

private theorem steps {v : ℕ → ℕ} {N : ℕ} (ok : (scan v N).ok = true)
    (j : ℕ) (lo : 2 ≤ j) (hi : j < N) :
    v (j-1) < v j ∧ gapOK (v j - v (j-1)) = true ∧
    ∀ x, v (j-1) < x → x ≤ v j →
      ((uniqueSums (scan v j)).testBit x = true ↔ x = v j) := by
  have prev (n : ℕ) (h : (scan v (n+1)).ok = true) : (scan v n).ok = true := by
    simp only [scan, advance, Bool.and_eq_true] at h
    exact h.2
  have allOk (m k : ℕ) (hm : m ≤ k) : (scan v k).ok = true → (scan v m).ok = true := by
    induction k, hm using Nat.le_induction with
    | base => exact id
    | succ k _ ih => exact fun h => ih (prev k h)
  have step : validStep (scan v j) (v j) = true := by
    have cur := allOk (j+1) N hi ok
    simp only [scan, advance, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at cur
    exact cur.1.resolve_left (Nat.not_lt.mpr lo)
  have last : (scan v j).last = v (j-1) := by
    cases j with
    | zero => omega
    | succ i => rfl
  simp only [validStep, last, Bool.and_eq_true, decide_eq_true_eq] at step
  refine ⟨step.1.1, step.1.2, ?_⟩
  intro x hx le
  have test := congrArg (fun a : ℕ => a.testBit (x - (v (j-1) + 1))) step.2
  have hlt : x - (v (j-1) + 1) < v j - v (j-1) := by omega
  have heq : v (j-1) + 1 + (x - (v (j-1) + 1)) = x := by omega
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_two_pow, heq, decide_eq_true hlt, Bool.true_and] at test
  rw [test, decide_eq_true_eq]
  omega

private theorem sound {v : ℕ → ℕ} {M : ℕ}
    (hi : M ≤ 32769) (top : 32768 < v M)
    (a : v 0 = 1) (b : v 1 = 2) (ok : (scan v (M+1)).ok = true) :
    OMA.R_oeis_a072540_c2_R1.H2 := by
  have succ (i : ℕ) (hi : i < M) : v i < v (i+1) := by
    by_cases he : i = 0
    · simp [he, a, b]
    exact (steps ok (i+1) (by omega) (by omega)).1
  have inc (i j : ℕ) (lt : i < j) : j ≤ M → v i < v j := by
    induction j, lt using Nat.le_induction with
    | base => exact succ i
    | succ k _ ih => exact fun hj => (ih (by omega)).trans (succ k hj)
  refine ⟨v, M, hi, top, a, b, ?_, ?_⟩
  · intro j hj
    obtain ⟨jl, ju⟩ := Finset.mem_Icc.mp hj
    obtain ⟨lt, _, mask⟩ := steps ok j jl (by omega)
    have pinc : ∀ i k, i < k → k < j → v i < v k :=
      fun i k h hk => inc i k h (by omega)
    refine ⟨lt, (unique_iff pinc (v j)).mp ((mask _ lt le_rfl).mpr rfl), ?_⟩
    intro x hx h
    obtain ⟨lower, upper⟩ := Finset.mem_Ioo.mp hx
    exact upper.ne ((mask x lower upper.le).mp ((unique_iff pinc x).mpr h))
  · intro j hj
    have lt := Finset.mem_range.mp hj
    by_cases he : j = 0
    · simp [he, b, a, conjecturedGaps]
    have h := (steps ok (j+1) (by omega) (by omega)).2.1
    simpa [gapOK, conjecturedGaps] using h

/- 16 bits per term in increasing order from the low end. -/
private def data : ℕ := 0x80317ff17fef7fec7fdb7fd97fd67fc57fc37faf7fad7f837f817f7e7f727f707f467f447f307f2e7f1a7f187f047f027eff7eee7eec7ed87ed67ec27ec07ea77e9b7e997e7b7e6a7e687e597e577e3e7e3c7e397e017dff7deb7de97dbf7dbd7dba7da97da77d937d917d7d7d7b7d627d567d547d3b7d397d367d147d127cfe7cfc7cf97cf77ce87ce67cb27ca17c9f7c9c7c8b7c897c867c7a7c787c5f7c4e7c4c7c337c1d7c0c7c0a7bfb7bf97bf17bdb7bcf7bcd7baf7b9e7b9c7b997b837b727b707b467b447b417b1f7b1d7b097b077af37af17ad87ac77ac57ab17aaf7aac7a9b7a997a967a8a7a887a5e7a5c7a437a2d7a1c7a1a7a0179d579c479c2799879967993798779857971796f7956792a791979177903790178f278f078e878dc78da78d778d578bc78a6789a7898787f787d787a7853783d782c782a782778167814781177ef77ed77d977d777d477d277c377c177bc778d7781777f777a7750774e774b773f773d76f876e776e576e276d176cc76bb76b9768d768a767e767c766d766b763776357621761f7610760e760b75f575f375f075e475e275b875b675b375a775a5758c758a757475657563754a7548754575397537753475237521750d750b74f774f574dc74cb74c974b574b374b0749a74897478747674737471745d745b7458744c744a74457442742574237420741e740a740873d97397738673847381736b732e73297318731673137302730072fd72db72d972c572c372af72ad72947288728672837281726d726b72687252723f7230722e72157213721071ff71dd71db71bd71a771917180717e717b716a7168716571597157713e713c7128712670fc70fa70f770eb70e970ba70a970a7707d707b707870677065705670547040703e703b70397020700a6fe36fe16fde6fa66fa46f906f8e6f7a6f786f5f6f536f516f4e6f4c6f336f1d6f116f0f6ef66ef46ef16eca6ea36ea16e886e726e666e646e616e5f6e4b6e496e466e306e0e6e0c6e096e076dee6dd86db16daf6dac6da06d9e6d746d726d596d436d326d306d176d066d046cf56cf36ceb6cda6cd86cbf6ca96c9d6c9b6c986c826c806c7d6c2f6c2d6c196c176c036c016bf26bf06be86bd76bd56bbc6ba96b956b906b846b826b676b646b536b476b456b276b166b146aea6ae86ae56ac36ac16aa86a926a6b6a696a666a446a426a3f6a3d6a296a2769f869e769e569d169cf69bb69b669a5698f698d698a697e697c6979695269506941693f693c693a69266924690b68ff68fd68e468e268df68ce68bd68bb6891688f688c686a6868684f684d68236821680d680b680867f767f567f267ba67b867a467a267786776677367626760674c674a6720671e670a6708670566f466f266ef66cd66cb66a1669f66866670665f665d66496647664466336631662e662266206607660565db65d965c565c365c065af65ad65aa6583655c655a6546654465416530652e652b651f651d6504650264d864d664c264c064bd64a764966494646a64686465642d642b64176415640163ff63e663da63d863ba63a963a763986396637d637b6378636c636a63516340633e632a63286325630f62fe62fc62ed62eb62d262d062cd62956293627f627d6264625362516238622762256211620f620c61fb61f961f661d461d261b961b761a861a661a361a1617c617a61756172613a61386113611160f860f660f360d160cf60a0609e60796077607460726059604360376035601c601a60175ff05fdf5fdd5fae5f9d5f9b5f8c5f8a5f715f6f5f6c5f5b5f595f2f5f2d5f195f175f145f035f015efe5ec65ec45eb05eae5e845e825e7f5e1b5e195dd95dd75dad5dab5d975d955d925d905d815d7f5d7c5d7a5d6b5d695d4e5d4b5d3f5d3d5d295d275d245d135d115d0e5cc05cbe5c945c925c7e5c7c5c795c635c525c505c265c245c215bff5bfd5ba75ba55b915b8f5b655b635b605b395b375b285b265b235b215b0d5b0b5af25ae65ae45acb5ac95ac65aba5ab85a9f5a785a765a625a605a5d5a4c5a4a5a475a3b5a395a0f5a0d59f459f259de59dc59cd59cb59b259b059ad59a1599f5986595f595d595a59495947593359315922592059075905590258f658f458db58d958c558c3589758945883586d584658445841581a58185804580257f357f157ee57ec57d857d357c757c557aa57a75780576f576d576a5759575757545748574657325730572d572b571c571a5717571556e956e656da56d856bf56a956875685567d566c566a563b5614561255fe55fc55f955e855e655e355d25590557f557d556e556c55695567554e55225511550f550c54fb54f954f654ea54e854cf54cd54b954b7548d548b5488547c547a5450544e543a543854245422540953f853f653dd53d153cf53b653b453b153a553a3538a53635361535e534d534b5321531f530652f052e452e252c952c752c4529d528c528a527652745271525b524a524852395237522d52195217520d520b5208520651eb51e851d751cb51c951b051ae51ab51735171514751455131512f512a5114510050e550d250c350c150be50ad50ab50a650a3503f50295013500250004fe74fdb4fd94fd14fc54fc34faf4fad4fa54f994f974f634f4d4f3c4f3a4f374f264f244f214f0e4efa4ef84ee94ee74ed34ed14ecc4ec94ebd4ebb4eb84eac4eaa4e544e524e0d4df74de14dcb4db54d9f4d8e4d8c4d784d764d734d624d604d5d4d364d254d234d204d0a4cf94cf74cf24ce34ce14cdc4cc84cbc4cba4cb04cad4ca64ca44c9c4c904c8e4c864c5a4c474c384c364c1d4c1b4c184c074be54be34bc54baf4b994b884b864b834b724b704b6d4b354b334af34af14ad84ac24ab14aaf4a9b4a994a964a804a744a724a6f4a6d4a5e4a5c4a594a574a3e4a124a0149ff49fc49eb49e949e6496c496a495649544940493e492548fe48fc48f948ed48eb48d048c148bf48bc48ba48954893488e488b487f487d48694867485348514838480c480047fe47fb47f947e547cd47ca47a3478d4781477f477747664764474b47244722471f4713471146e746e546e246a546a3467e467c465e464d464b464846324621461f45f545f345f045e445e245ce45cc45b145a245a0459d459b45764574456f456c4560455e454f454d4519450344f244f044ed44d744c644c444b544b3449a4498449544894487446e445d445b44424431442f44164405440343ef43ed43ea43d443c343c143b243b04397439543924381435a43584355431d431b42f142ef42db42d942af42ad426d426b4241423f422b4229422642154213421041d341d141bd41bb41ac41aa4191418f418c416a41684165416341544152413e413c41374121411e410d410b410840e140d540d340cb40b5409f4093409140784076407340674065404c403640254023400f400d400a3ff43fe33fe13fd23fd03fb23fa13f9f3f753f733f703f5d3f4e3f4c3f493f473f1b3f183efb3ef93edb3ec53eaf3e9e3e9c3e993e833e723e703e5c3e5a3e413e303e1a3e183e153e093e073dee3dd83dcc3dca3dac3d963d803d743d723d593d573d543d483d463d2d3d1c3d1a3d063d043d013cf03cee3ceb3c983c963c823c803c6c3c6a3c513c403c2a3c283c253c193c173c143bfe3bed3beb3bdc3bda3bc13bbf3bbc3bb03bae3b953b933b7f3b6e3b6c3b4e3b3b3b383b273b253b223b113b0f3af93aea3ae83acf3acd3aca3ab93aa83aa63a923a8d3a613a4e3a4b3a3a3a383a353a2e3a2c3a0e39f839f639e239e039d139cf39cc39b639b439b139aa39a8398f398d3963396139483932390638fa38f838f538f338df38dd38c438b838b6389d389b3898388c388a387638743871385b384a3848381e381c3819380d380b37f737f537f237f037e137df37dc37da37cb37c937ae37ab378437733771376e37583731372f371b3719371637053703370036f436f236de36dc36c336973686368436813670366e366b365f365d36333631362c3618361635ec35e735d635d435c035be35aa35a535993597357e357c3579356d356b3557355535523541353c352b35293504350234fd34fa34ee34ec34dd34db34c234c034a734a53491348f3480347e3465346334603459345734393412341033f733e133d033ba33b833b5338e337d337b336c336a33673365334c3320330f330d330a32f932f732f432e832e632a1328b327532643262325f324e324c324932383236320c320a31f631f431f131e031de31db31cf31cd31b431a331a1318831723161315f3150314e3146313a31383135313331243122311a30ee30d830c230b630b430b1309b30993096304d304b30323030300630042ff02fee2feb2fda2fd82fd52f9d2f9b2f822f712f6f2f562f2a2f1e2f1c2f192f172f032f012ee82edc2eda2ec12ebf2ebc2eb02eae2e952e6e2e6c2e692e052e032e002dfe2def2ded2dd92dd72dc32dc12da82d812d7f2d6b2d692d662d552d532d502d442d422cec2cea2cc02cbe2caa2ca82c7e2c7c2c682c662c522c502c372c262c242c1f2c102c0e2c0b2c092bfa2bf82bf52be42be22bdd2bda2bd32bd12bbd2bbb2ba02b8c2b8a2b652b632b5e2b5b2b4f2b4d2b082af72af52af22ae12adf2adc2ab32a9f2a9d2a782a762a712a6e2a622a602a512a4f2a362a342a1b2a0529f429f229de29dc29d929c829c629c329b729b529a1299f296e29582949294729332931292c2929291d291b29182907290528db28d928af28ad2899289728942881287e286d28412830282e282b281f281d280928072804280227ee27ec27bd279627942780277e277b276a276827652712270126ff26fc26eb26e926e626d526d326bf26bd268e267d267b266c266a2651264f264c2625260f25fe25fc25f925e825e625e325c125bf25ab25a92595259325692567255325512527252524e524e324b924b724a324a1248d248b2461245f245c242e24242422241823ec23e923e223e023db23cc23ca23b123af23ac23a0239e2385236f235e235c2343233723352317230b23092306230422f522f322ee22d522ac22a92298228c228a2271226f226c2245224322342232222f222d220121fe21dc21da21bf21ab21a9217d217a2169215d215b215321422140213d212721142105210320ea20e820e520d420b220b02092207c2066205520532050203f203d203a202e202c200220001fe71fe51fd11fcf1fc01fbe1fa51fa31fa01f8d1f7e1f7c1f791f771f521f501f4b1f481f2b1f291f101f0e1efa1ef81ece1ecc1ec91e8c1e8a1e761e651e631e601e5e1e4a1e481e451e391e371e321e2f1e0d1e0b1dc61db51db31db01d9f1d9d1d9a1d871d731d711d621d601d4c1d4a1d421d361d341d311d2f1d251d231d0a1d081d031d001cc81cc61c9c1c9a1c861c841c811c701c6e1c6b1c5a1c331c311c1d1c1b1c181c021bf61bf41bc01baa1b991b971b941b831b811b7e1b461b441b1a1b181b131b041b021aff1afd1aee1aec1ae91ad81ad61ad11ace1ab11aaf1a961a941a801a7e1a541a521a4f1a431a4119fc19eb19e919ba19a919a719981996197d197b19781951194f193b19391925192319141912190a18f918f718de18d218d018b718b518b218a618a4188b18641862185f18221820180c180a17f617e017de17db17b417a317a1179e178d178b1788173a1738170e170c170716f816f616f316f116e216e016dd16c516c216b616b416a516a3168a16881685163716351621161f15f015df15dd15ae159d159b158c158a1571156f156c1508150614ed14d714c614c414b014ae14ab149a14981495148414821458145614421440143d142c142a142713fe13e813d913d713c313c113bc13b913ad13ab13a8139c139a13861384136b1369133f133d13291327132413131311130e12c012be12941292127e127c12791263123c123a1226122412211210120e120b11fa11f811e411e211b811b611b311a711a51176116511631139113711341128112611121110110d110b10f710f510e610e410c910c610a410a210891073105b10471045103b1039103610341019101610050fd90fc80fc60fb20f9a0f970f860f7a0f780f700f5a0f4e0f4c0f2e0f220f200ef10ee00ede0eb40eb20eaf0e9e0e9c0e8d0e8b0e720e700e6b0e570e550e410e300e2e0e290e260e1a0e180e150e090e070ddd0ddb0dd80dc70dc50da70d9b0d990d940d910d800d7e0d7b0d590d570d430d410d3e0d2d0d2b0d280ce90cda0cd80cbf0cbd0ca70ca40c930c910c8e0c870c850c510c3b0c250c230c140c120c0d0bfe0bfc0bf90be30be10bde0bd70bd50bab0ba90b690b670b640b530b510b110b0f0b000afe0afb0af90ae50ae30aca0abe0abc0aa30aa10a880a720a660a640a5a0a4b0a490a460a440a3a0a380a350a1d0a180a150a0e0a0c09f809f609dd09d109cf09b609b409b109a0099e098f098d09740972095909430932091c091a091708f008ce08cc08c908c70882086c0856084508430840082f082d082a0808080607f207f007dc07da07c107b007ae079a07980795077f076e076c07420740073d072c072a07160714070006fe06ea06e506d406bc06b906ad06ab0692067c0670066e066b0669065006440642063a0611060e0602060005fb05ec05ea05e505d405d105c005be05b905b6059905970594057e057c056d056b05610550054b053c053a05370521051f051c051004e904e404ce04b804a704a20491048f048c048504830465044f044d04390437041c040d040b04080406040103ff03fc03fa03df03da03d703b5039f0389037d037b03620360035d0351034f03340320031e030f030d02ef02e302de02dc02d202d002b702b202b002ad02a1029c0286027302700264025f025d025a02490238023602220220020c020a01f601f101e501e301c801c301b901b201af01ad019e019c0199019201900186017e0172016b01660164015501530144013f013c0135011a01110104010200fd00f300f100ee00ec00dd00db00d100ce00c500bd00b600b400b100af009b00940091008a0083007e0072006a00660063006100570052004d00480045003e003900350030002f00260024001c001a00120010000d000b000800060004000300020001
private def seq (j : ℕ) := (data >>> (16*j)) % 65536
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
private theorem certificate : (scan seq 2562).ok = true := by decide +kernel

end OMA.UlamPrefix

open OMA.UlamPrefix

theorem OMA.solution : OMA.R_oeis_a072540_c2_R1.H2 := by
  exact sound (v := seq) (M := 2561) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) certificate
