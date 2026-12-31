import OMAReductions.R_oeis_a113191_R1_H4_R1_H1_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A113191

/-!
# Cubic Lucas differences across opposite parities

At each period we lift the surviving pairs of residues and check local cubes.
For each new modulus p, a mask has bit i set if i is a cube modulo p.
The kernel verifies the period on two consecutive Lucas values and checks
coverage of the cubes of all residues. Primality is unnecessary.
The final lists at 3600, 7920 and 15120 combine into just sixteen possible
ordered pairs modulo 415800. In particular 8 ≤ n ≤ 415795 is impossible
for every opposite-parity m, with no conditions on the cube base.
-/

namespace LucasCubes
open OMA.S_oeis_a113191 (lucas)
open Nat (fib)

/-- Binary doubling. The pair is (F(n), F(n+1)−F(n)). -/
private def pair : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,1)
  | s+1, n =>
    let (x,y) := pair s (n/2)
    let z := x*(x+2*y)
    let w := x*x+y*y
    if n%2=0 then (z,w) else (z+w,z)

private theorem pair_ok (s n : ℕ) (hn : n<2^s) :
    (pair s n).1 = fib n ∧ (pair s n).1 + (pair s n).2 = fib (n+1) := by
  induction s generalizing n with
  | zero =>
    have : n=0 := by simpa using hn
    subst n
    simp [pair]
  | succ s ih =>
    rw [pow_succ] at hn
    have h := ih (n/2) (by omega)
    rw [pair]
    generalize hm : n/2 = k at h ⊢
    generalize hp : pair s k = v at h ⊢
    obtain ⟨x,y⟩ := v
    dsimp only at h ⊢
    by_cases e : n%2=0
    · simp only [if_pos e]
      rw [show n=2*k by omega,Nat.fib_two_mul,Nat.fib_two_mul_add_one,
        ← h.1,← h.2,show 2*(x+y)-x=x+2*y by omega]
      constructor <;> ring
    · simp only [if_neg e]
      rw [show n=2*k+1 by omega,Nat.fib_add_two,Nat.fib_two_mul,
        Nat.fib_two_mul_add_one,← h.1,← h.2,show 2*(x+y)-x=x+2*y by omega]
      constructor <;> ring

private def L (n : ℕ) : ℕ :=
  let z := pair 14 n
  z.1+2*z.2

private theorem L_ok (n : ℕ) (hn : n<2^14) : L n = lucas n := by
  have eq (k : ℕ) : lucas k + fib k = 2*fib (k+1) := by
    induction k using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more j ih jh =>
      rw [show lucas (j+2) = lucas j + lucas (j+1) from rfl,
        Nat.fib_add_two, show j+2+1=j+1+2 by omega, Nat.fib_add_two]
      omega
  have := eq n
  obtain ⟨h,g⟩ := pair_ok 14 n hn
  unfold L
  dsimp only
  omega

private def valid (T : ℕ) (z : ℕ × ℕ) : Bool :=
  decide (2 < z.1 ∧ L T%z.1=2 ∧ L (T+1)%z.1=1) &&
    Nat.allLTTR z.1 fun b _ => z.2.testBit (b^3 % z.1)

private theorem reduce (p T : ℕ) (ht : 0<T) (bound : T+1<2^14) (hp : 2<p)
    (h0 : L T%p=2) (h1 : L (T+1)%p=1) (u : ℕ) :
    L (u%T) ≡ lucas u [MOD p] := by
  rw [L_ok T (by omega)] at h0
  rw [L_ok (T+1) bound] at h1
  have step (i : ℕ) : lucas (T+i) ≡ lucas i [MOD p] := by
    induction i using Nat.twoStepInduction with
    | zero =>
      change lucas T%p = 2%p
      rwa [Nat.mod_eq_of_lt hp]
    | one =>
      change lucas (T+1)%p = 1%p
      rwa [Nat.mod_eq_of_lt (by omega : 1<p)]
    | more i hi hj =>
      rw [← Nat.add_assoc]
      exact hi.add hj
  have many (i : ℕ) : lucas (u%T) ≡ lucas (u%T+T*i) [MOD p] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc, Nat.add_comm _ T]
      exact ih.trans (step _).symm
  rw [L_ok _ ((Nat.mod_lt u ht).trans (by omega))]
  simpa only [Nat.mod_add_div] using many (u/T)

private def passes (n m : ℕ) (z : ℕ × ℕ) : Bool :=
  z.2.testBit ((L m%z.1+z.1-L n%z.1)%z.1)

private theorem passes_of_solution (n m a T : ℕ) (e : lucas m=lucas n+a^3)
    (ht : 0<T) (bound : T+1<2^14) (z : ℕ × ℕ) (ok : valid T z = true) :
    passes (n%T) (m%T) z = true := by
  obtain ⟨p,mask⟩ := z
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hp,h0,h1⟩ := of_decide_eq_true left
  have red := reduce p T ht bound hp h0 h1
  have h' : (L (m%T)%p+p-L (n%T)%p)%p = a^3%p := by
    apply Nat.ModEq.add_right_cancel ((Nat.mod_modEq _ _).trans (red n))
    rw [Nat.sub_add_cancel (by have := Nat.mod_lt (L (n%T)) (by omega : 0<p); omega)]
    have v := red m
    rw [e, Nat.add_comm] at v
    exact (show L (m%T)%p+p ≡ L (m%T) [MOD p] by
      rw [Nat.ModEq,Nat.add_mod_right,Nat.mod_mod]).trans v
  have ok' := Nat.allLTTR_eq_true.mp right (a%p) (Nat.mod_lt _ (by omega : 0<p))
  change mask.testBit ((L (m%T)%p+p-L (n%T)%p)%p) = true
  rw [h',Nat.pow_mod]
  exact ok'

private theorem lift_pair (n m a d f : ℕ) (eq : lucas m=lucas n+a^3)
    (pos : 0<d*f) (bound : d*f+1<2^14) (S R M : List (ℕ × ℕ))
    (mem : (n%d,m%d) ∈ S) (good : M.all (valid (d*f)) = true)
    (cert : (S.all fun z => Nat.allLTTR f fun i _ => Nat.allLTTR f fun j _ =>
        let u := z.1+d*i
        let v := z.2+d*j
        if M.all (passes u v) then decide ((u,v) ∈ R) else true) = true) :
    (n%(d*f),m%(d*f)) ∈ R := by
  have hf : 0 < f := Nat.pos_of_mul_pos_left pos
  have h := List.all_eq_true.mp cert _ mem
  have k := Nat.allLTTR_eq_true.mp h (n/d%f) (Nat.mod_lt _ hf)
  have l := Nat.allLTTR_eq_true.mp k (m/d%f) (Nat.mod_lt _ hf)
  dsimp only at l
  rw [← Nat.mod_mul,←Nat.mod_mul] at l
  have hy : M.all (passes (n%(d*f)) (m%(d*f))) = true :=
    List.all_eq_true.mpr fun z hz =>
      passes_of_solution n m a (d*f) eq pos bound _ (List.all_eq_true.mp good z hz)
  rw [if_pos hy] at l
  exact of_decide_eq_true l

private def C2 : List (ℕ × ℕ) := [(0,1),(1,0)]

private def C24 : List (ℕ × ℕ) :=
  [(0,1),(0,5),(0,7),(0,11),(1,0),(1,6),(1,18),
    (2,3),(2,5),(2,9),(3,2),(3,22),(4,23),(5,0),
    (5,2),(5,22),(6,1),(6,11),(6,13),(6,23),(7,0),
    (8,11),(9,2),(9,22),(10,15),(10,17),(10,21),(11,0),
    (11,6),(11,8),(11,16),(11,18),(12,13),(12,17),(12,19),
    (12,23),(13,6),(13,12),(13,18),(14,15),(14,17),(14,21),
    (15,10),(15,14),(16,11),(17,10),(17,12),(17,14),(18,1),
    (18,11),(18,13),(18,23),(19,12),(20,23),(21,10),(21,14),
    (22,3),(22,5),(22,9),(23,4),(23,6),(23,12),(23,18),
    (23,20)]

private def M24 : List (ℕ × ℕ) :=
  [(8,0xab),
   (9,0x103)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem lift24 (n m a : ℕ) (eq : lucas m=lucas n+a^3)
    (old : (n%2,m%2) ∈ C2) : (n%24,m%24) ∈ C24 := by
  refine lift_pair n m a 2 12 eq (by decide) (by decide) C2 C24 M24 old ?_ ?_
  · decide +kernel
  · decide +kernel

private def C120 : List (ℕ × ℕ) :=
  [(0,1),(0,7),(0,83),(1,0),(1,30),(1,90),(2,3),
    (2,5),(3,2),(3,118),(4,119),(5,2),(5,118),(6,23),
    (6,49),(7,0),(9,22),(9,98),(11,18),(11,102),(18,11),
    (22,9),(23,6),(23,60),(23,114),(24,53),(30,1),(30,61),
    (36,113),(38,69),(42,71),(49,6),(49,114),(53,24),(53,96),
    (54,83),(54,109),(56,59),(58,63),(58,65),(59,56),(59,64),
    (60,23),(60,61),(60,67),(61,30),(61,60),(61,90),(62,63),
    (62,65),(63,58),(63,62),(64,59),(65,58),(65,62),(66,83),
    (66,109),(67,60),(69,38),(69,82),(71,42),(71,78),(78,71),
    (82,69),(83,0),(83,54),(83,66),(84,113),(90,1),(90,61),
    (96,53),(98,9),(102,11),(109,54),(109,66),(113,36),(113,84),
    (114,23),(114,49),(116,119),(118,3),(118,5),(119,4),(119,116)]

private def M120 : List (ℕ × ℕ) :=
  [(31,0x68818117),
   (61,0x1434026619900b0b),
   (2521,0x1126081f41e84052664000be388810915f5a3414c641111084e86ca1603592a000414481833f62247e06634315809620000100431801c3a348638200a5c80ca0a10809302510833088009003019c16041508d31806032d82a421a134700f1b83226de2940a9263401590a2951e010500053a4251d090a980186145c385748aa18a667429692791e00620b2046a46900c28ebc16890800d909ee080261314a32190041de426c004245a0f5c50c0258958813411801e27925a50b999461544ba870e8a18600654242e29097280028201e2a51426a00b192540a51ed9130763c038b216109506d30180632c42a081a0e60300240044330422903240421414c04e940107184b170e00630802000011a406a30b1981f8911bf306048a08001526b01a14d85c842222098ca0b16bea24204471f400099928085e0be041923)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem lift120 (n m a : ℕ) (eq : lucas m=lucas n+a^3)
    (old : (n%24,m%24) ∈ C24) : (n%120,m%120) ∈ C120 := by
  refine lift_pair n m a 24 5 eq (by decide) (by decide) C24 C120 M120 old ?_ ?_
  · decide +kernel
  · decide +kernel

private def C240 : List (ℕ × ℕ) :=
  [(0,1),(0,7),(1,0),(2,3),(2,5),(3,2),(3,238),
    (4,119),(4,239),(5,2),(5,238),(7,0),(36,113),(54,109),
    (54,229),(66,109),(66,229),(84,233),(109,54),(109,66),(109,174),
    (109,186),(113,36),(113,204),(116,119),(116,239),(118,123),(118,125),
    (119,4),(119,116),(119,124),(119,236),(120,121),(120,127),(121,120),
    (122,123),(122,125),(123,118),(123,122),(124,119),(124,239),(125,118),
    (125,122),(127,120),(156,233),(174,109),(174,229),(186,109),(186,229),
    (204,113),(229,54),(229,66),(229,174),(229,186),(233,84),(233,156),
    (236,119),(236,239),(238,3),(238,5),(239,4),(239,116),(239,124),
    (239,236)]

private def M240 : List (ℕ × ℕ) :=
  [(2161,0x10a890850355e216f046260456d52001032245414908ec40121052268c69838018d286cc3b2452320024c8f018256ea93084969c258c9100082f59a0ae51a83260e00005ca10082dc0c5d869239e818caa0f8c61680106100480ca35144091f31160c221f540e02dc030402853208ad2a09cc84000008c9c401a00908866021240881ac9a062da016d18164d6044092101984424016008e4c40000084ce4152d4413285008300ed01c0abe110c1a233e2408a2b14c04802182005a18c7c154c605e712586e8c0ed040214e80001c19305629d4166bd0400224c690e5a4843255da90603c4c900131289370cd852c60070658c59128212008dc424a0a8913020012ada88191883da11eab028424543),
   (241,0x11a0115e923660112012414509d84703886e428a0920122019b125ea20163)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem lift240 (n m a : ℕ) (eq : lucas m=lucas n+a^3)
    (old : (n%120,m%120) ∈ C120) : (n%240,m%240) ∈ C240 := by
  refine lift_pair n m a 120 2 eq (by decide) (by decide) C120 C240 M240 old ?_ ?_
  · decide +kernel
  · decide +kernel

private def C720 : List (ℕ × ℕ) :=
  [(0,1),(0,7),(0,241),(1,0),(2,3),(2,5),(3,2),
    (3,718),(4,359),(4,719),(5,2),(5,718),(7,0),(241,0),
    (356,359),(356,719),(358,363),(358,365),(359,4),(359,356),(359,364),
    (359,716),(360,361),(360,367),(360,601),(361,360),(362,363),(362,365),
    (363,358),(363,362),(364,359),(364,719),(365,358),(365,362),(367,360),
    (601,360),(716,359),(716,719),(718,3),(718,5),(719,4),(719,356),
    (719,364),(719,716)]

private def M720 : List (ℕ × ℕ) :=
  [(19,0x41983),
   (181,0x11e0049dc628b42426480880440499090b4518ee4801e3),
   (541,0x10e0520512caba20204008194098c46b1823030128079403489d50a4137b5853403a1700b286b7b20942ae44b00a7805203031063588c640a6040081011754d2281281c3),
   (8641,0x11e4041c8728b56d2a010021400009175d5509e38ac346930878fd218080710255170736a9f01800b84c36420b10a504f06214e100264220a218f8260031808d3004a104e000d40c0c50401104e2904c911e5010571704c0f85002990c36842812821a88800c0e808c00c013125e1090d64fe14544a6d600483f00a567e94824c0a4ad68d0700930423598a114348802994a7000093ea3a72018029863b6680c85d665102385a662541096117a705b2144de00eb789921d3c535d400a7200118818c7a4084004cb8a9a8a044145878f1a57223e05ea007d4e20b005a92e82294024301010c83220448151b0c42404ea629a205420c78d0074a00194668898c60442d9320503010c0026a00e2a8351280074b0320a428ca81a064966869853a0ca0c53188156a3278656341005081884642e93401938880520445c3044840b1007921210a095406e101803a65951a4a50306044ec601010a3000402982086d7d045047008f9e00142406c41830c0160902254c2240069129952101a230a42e060acf4140640d34f642c0e0e5239510498c1e088701bd16a7ea65d014200a402118200020e0b844a1161158262f9501034480e8c14248c009c218d1c8b0c5d330020514680a200c1918c2139001ac86c2d303977420590804169484a3a68040251898182028900418ba93a01cd07a8a1100c900c890092304c0888e96081315a8c6b6ac00082114a9a469c5020024c6708e4864400012c4381d01f1022011023e02e0708d2000089849c4398c9001028e589654a2104000d5b58c56a32041a5c4440c831240244c024c022145782ce01725746080245010606462900805971484a5a080426810bba7032d0d84d60027210c6260c0114058a28100332e8c344e2c610e400c490a0c5c048b0202a7d1906a21a21488741c1000106210094010a02e995f95a2f6038441e0c64822a7129c1c0d09bcb2c0980a0bcd4181d09431160212a65225800910ca910241a00c30608d8090a001e7c403882882fad84106500800314202018dc881830294962a6997006021d80aa414212127802340848830e88812804472600b25d0988460428020b1a9879315aa046328c14c172865859a49816054c509413034b800522b0551c0159000c2030281326d08818c644598a60014b802c78c10a81165195c80908c362a048811304c202030900a5105d256803411caf8015e81f113a963c7868a08814565474c800840978c6046200139400aeb28f2e12647b5c01ec8a1368397a21a420a9199687102299ae84c059b718650060139715f24000394a650044b0a21466b1083240382c5ad4940c904a5f9a9403f04801ad948a8a1fc9ac2421e923200c00c405c0c004456105205085b0c26500287c0c83a3a82029e224c8251c82200828c0c0ac001c82148032c4063001907c6114110990021ca1183c8294234109b0c87400603e55b383a2a90238040612fc7843258b0d471e42aaeba240000a10020152dab45384e0809e3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem lift720 (n m a : ℕ) (eq : lucas m=lucas n+a^3)
    (old : (n%240,m%240) ∈ C240) : (n%720,m%720) ∈ C720 := by
  refine lift_pair n m a 240 3 eq (by decide) (by decide) C240 C720 M720 old ?_ ?_
  · decide +kernel
  · decide +kernel

private def C3600 : List (ℕ × ℕ) :=
  [(0,1),(0,7),(1,0),(2,3),(2,5),(3,2),(3,3598),
    (4,3599),(5,2),(5,3598),(7,0),(1796,1799),(1798,1803),(1798,1805),
    (1799,1796),(1799,1804),(1800,1801),(1800,1807),(1801,1800),(1802,1803),(1802,1805),
    (1803,1798),(1803,1802),(1804,1799),(1805,1798),(1805,1802),(1807,1800),(3596,3599),
    (3598,3),(3598,5),(3599,4),(3599,3596)]

private def M3600 : List (ℕ × ℕ) :=
  [(151,0x50c018bc00482458dac35b1a2412003d18030b),
   (601,0x1a21200c60010684e004451815b340c7b0040481859c4b14598b696c8442d1ae2d4144814083040a048a0ad1d62d0884da5b4668a348e686048080378c0b36a06288801c85820018c012117),
   (1201,0x106b4c440002516caa8827d526b540299d9420f3121103619c118420128858c00040c203070c0353429481d464d514a0102413d1802819e46211acba00d921923094781120803b820b02a448950341077004122078a43126126c0174d621189e6050062f20902014a2ac98ae04a50b2b00c383010c08000c684520108620e61b0221233c10a6e6500ab592af904554da29000088cb583),
   (1801,0x1a206145a11880db34594f0604438b693c848b5cc2a841a001c0903a162ca3482ac200c20268ca8684322655900e2000010a91030d416e3508b026d625388205222294710006d0741061b202927340b600c02c7420e59c8a080042f42441101010184622180901784698944db6b028d903026c5035b6c8a465887a0240611188602020220890bd08004144e69c10b8d00c01b40b392501361820b82d800238a5111281047291ad903442b1da0ac3022542000011c026a9913085854c59010c010d504b14d1a170240e001608550ceb4484f25b47088183ca68b36c0462168a18117)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem lift3600 (n m a : ℕ) (eq : lucas m=lucas n+a^3)
    (old : (n%720,m%720) ∈ C720) : (n%3600,m%3600) ∈ C3600 := by
  refine lift_pair n m a 720 5 eq (by decide) (by decide) C720 C3600 M3600 old ?_ ?_
  · decide +kernel
  · decide +kernel

private def C7920 : List (ℕ × ℕ) :=
  [(0,1),(0,7),(1,0),(2,3),(2,5),(3,2),(3,7918),
    (4,7919),(5,2),(5,7918),(7,0),(3956,3959),(3958,3963),(3958,3965),
    (3959,3956),(3959,3964),(3960,3961),(3960,3967),(3961,3960),(3962,3963),(3962,3965),
    (3963,3958),(3963,3962),(3964,3959),(3965,3958),(3965,3962),(3967,3960),(7916,7919),
    (7918,3),(7918,5),(7919,4),(7919,7916)]

private def M7920 : List (ℕ × ℕ) :=
  [(199,0x4498605800a0091f902a34aca5352c5409f89005001a061923),
   (43,0x68908610917),
   (331,0x41a92210420048c4da628c088a611e8e0023c375090aec3c400717886511031465b2312004208449583),
   (967,0x50f241b64060100295aac1a35806827614882066012920b188438f823aa295144dc30636744c000127b88134211a513021630ae118014222115221200004844a88444280188750c6840c8a58842c811de48000322e6c60c3b228a9455c41f1c2118d049480660411286e41601ac58355a9400806026d824f0b),
   (991,0x50c248b4162b300cc18763014563f20e0ae50344830009009c04c5e015e63216264016845da186120025db70a92989a02008b293030c00227410014180a425018280082e440030c0c94d1004059194950edba400486185ba21680264684c67a807a32039009000c122c0a750704fc6a280c6e183300cd4682d12430b),
   (2179,0x7ad8e291f8489606fb8070849268007cbe8a80416a00917096583d8010503be0caad8188c050201228880500c2166b40c26d62840aa28004121022141a9ab840a08988e2d452c491a14132114850024d5c80808101761051e01947686c9e2001f40c68a6294dc420048898089000107446584300080c4230468c838d8e8064019c0490c2d184e84cf3217218b4309203980260171b1c131620c42301000c21a622e080009101911200423b2946516302f8004793616e298078a086e808101013ab2400a12884c828589234a2b47119105021d595828440848200145502146b64302d6684300a0111448040a031181b55307dc0a0801bc1a690e8900568201517d3e001649210e01df6069121f89471b5f)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem lift7920 (n m a : ℕ) (eq : lucas m=lucas n+a^3)
    (old : (n%720,m%720) ∈ C720) : (n%7920,m%7920) ∈ C7920 := by
  refine lift_pair n m a 720 11 eq (by decide) (by decide) C720 C7920 M7920 old ?_ ?_
  · decide +kernel
  · decide +kernel

private def C2160 : List (ℕ × ℕ) :=
  [(0,1),(0,7),(0,721),(1,0),(2,3),(2,5),(3,2),
    (3,2158),(4,1079),(4,2159),(5,2),(5,2158),(7,0),(721,0),
    (1076,1079),(1076,2159),(1078,1083),(1078,1085),(1079,4),(1079,1076),(1079,1084),
    (1079,2156),(1080,1081),(1080,1087),(1080,1801),(1081,1080),(1082,1083),(1082,1085),
    (1083,1078),(1083,1082),(1084,1079),(1084,2159),(1085,1078),(1085,1082),(1087,1080),
    (1801,1080),(2156,1079),(2156,2159),(2158,3),(2158,5),(2159,4),(2159,1076),
    (2159,1084),(2159,2156)]

private def M2160 : List (ℕ × ℕ) :=
  [(5779,0x448e365460c3140ad7610025c1c382041100c08c06ece20049a402801af1095960f0e002020f0a44cc83034f1046a0f2101942d0209508622c064058af088508d0e604921798bb8600a2ab015840518a0a0f21057200560020299e52238800b280994d200a4404cae0ff680c692fd7f6c2122a1202248c2627446c3536817c66502d52801003288250453c4821010f06c88e212215110244882d1e3c958d345234225605248cff1484e29c36d0942573c0a2830d314280322700184c421301464887692dda11418296529a4c01800a33023a50040122f04682286611011500004a245480c221b026c1a0859e3110328451011504c40a559821924480810b05c601d7a4085070030c8ca987a164333904dc80870470440a0a327048604e0094444e2c4c120338867609081c04a8e28ec2762000088002e15c01d57d0014ca0c0184992215c9c53050e20828020040809307430201180bc0d31091110fa58980e5182e508258344a002090400522c1a410a7418a70191a5f0888908cb03d0188040c2e0c9010200401410470a0ca393a84499218030532800beab803a8740011000046e43714715203810906e611cc0483234722229007206120e4c5050220e20e1013b209ccc2685e1953130c00e0a1025eb8063a0d0810122498419aa502320a8808a214c088c79a10583640d8443012a24520000a88088661441620f4480200a5c40cc50018032594a694182885bb496e1126280c842321800e44c01428cb0c14503cea4290b6c39472128ff3124a06a442c4a2cb1a93c78b411224088a84484711360f08084123ca20a4114c008014ab40a663e816cac3622e464312440485448436febf4963016ff075320225004b299014d0011c44a799404006a004ea084f050518a021a80d5450061dd19e84920670b10a110f51a0260344610a9040b4298084f056208f2c0c1332250f04040070f069a908f580140259200473760310300882041c383a40086eb5028c3062a6c7123),
   (271,0x50e4119f314901408481cb242ae00514281428a0075424d381210280928cf988270b),
   (811,0x6983901e864147b8c4282442306a8e84b4600cd00820200d0b502d98c4acc0249b20290514b0e30000d05910485014b6518a264518a6d280a12089a0b0000c70d28a09404d92403352319b40ad0b00404100b30062d2171560c422414231de282617809c197)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem lift2160 (n m a : ℕ) (eq : lucas m=lucas n+a^3)
    (old : (n%720,m%720) ∈ C720) : (n%2160,m%2160) ∈ C2160 := by
  refine lift_pair n m a 720 3 eq (by decide) (by decide) C720 C2160 M2160 old ?_ ?_
  · decide +kernel
  · decide +kernel

private def C15120 : List (ℕ × ℕ) :=
  [(0,1),(0,7),(1,0),(2,3),(2,5),(3,2),(3,15118),
    (4,7559),(4,15119),(5,2),(5,15118),(7,0),(7556,7559),(7556,15119),
    (7558,7563),(7558,7565),(7559,4),(7559,7556),(7559,7564),(7559,15116),(7560,7561),
    (7560,7567),(7561,7560),(7562,7563),(7562,7565),(7563,7558),(7563,7562),(7564,7559),
    (7564,15119),(7565,7558),(7565,7562),(7567,7560),(15116,7559),(15116,15119),(15118,3),
    (15118,5),(15119,4),(15119,7556),(15119,7564),(15119,15116)]

private def M15120 : List (ℕ × ℕ) :=
  [(13,0x1123),
   (211,0x449c215800a00129d90923e0e294707c4909b948005001a843923),
   (421,0x10e90405130b7467a784a11602281c055d0480618a12840180cd806cc0600852146180482ea80e05101a214879798bb432280825c3),
   (379,0x468201564dc898519a4c1a160000910c0572520535021dc03b840aca04a4ea030890000685832598a1913b26a804163),
   (631,0x4680045a6b9888228421300824600126071e026425b47a1a329841dc8828a1023e848113ac208781e10435c881217c408514113b82194c585e2da4264078e064800624100c8421441119d65a200163)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem lift15120 (n m a : ℕ) (eq : lucas m=lucas n+a^3)
    (old : (n%2160,m%2160) ∈ C2160) : (n%15120,m%15120) ∈ C15120 := by
  refine lift_pair n m a 2160 7 eq (by decide) (by decide) C2160 C15120 M15120 old ?_ ?_
  · decide +kernel
  · decide +kernel

/-- Shifting both indices by four makes all sixteen pairs small. -/
def offsets : List (ℕ × ℕ) :=
  [(0,3),(2,7),(2,9),(3,0),(3,8),(4,5),(4,11),(5,4),
   (6,7),(6,9),(7,2),(7,6),(8,3),(9,2),(9,6),(11,4)]

private theorem project (x d T : ℕ) (small : 360 ∣ T) (large : d ∣ T)
    (h : (x%T+4)%d=(x%T+4)%360) : (x+4) ≡ (x+4)%360 [MOD d] := by
  have l := ((Nat.mod_modEq x T).of_dvd large).add_right 4
  have s := ((Nat.mod_modEq x T).of_dvd small).add_right 4
  exact l.symm.trans ((show x%T+4 ≡ (x+4)%360 [MOD d] by
    rw [←show (x%T+4)%360=(x+4)%360 from s]
    exact (show x%T+4 ≡ x%T+4 [MOD d] from Nat.ModEq.refl _).trans
      (by unfold Nat.ModEq; rw [←h,Nat.mod_mod])))

private theorem join (x : ℕ) (h : x+4 ≡ (x+4)%360 [MOD 1800])
    (k : x+4 ≡ (x+4)%360 [MOD 3960]) (l : x+4 ≡ (x+4)%360 [MOD 7560]) :
    (x+4)%415800=(x+4)%360 := by
  have a : (x+4)%415800=((x+4)%360)%415800 := Nat.mod_lcm h (Nat.mod_lcm k l)
  rwa [Nat.mod_eq_of_lt (by omega : (x+4)%360<415800)] at a

/-- A necessary condition for any cubic Lucas difference with opposite index parity. -/
theorem classification (n m a : ℕ) (par : n%2 ≠ m%2) (eq : lucas m = lucas n + a^3) :
    ((n+4)%415800,(m+4)%415800) ∈ offsets := by
  have first : (n%2,m%2) ∈ C2 := by
    change (n%2,m%2) ∈ [(0,1),(1,0)]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    omega
  have b := lift720 _ _ _ eq (lift240 _ _ _ eq (lift120 _ _ _ eq (lift24 _ _ _ eq first)))
  have c := lift3600 _ _ _ eq b
  have d := lift7920 _ _ _ eq b
  have e := lift15120 _ _ _ eq (lift2160 _ _ _ eq b)
  have subc : ∀ z ∈ C3600, (z.1+4)%1800=(z.1+4)%360 ∧
      (z.2+4)%1800=(z.2+4)%360 := by decide +kernel
  have hc := subc _ c
  have subd : ∀ z ∈ C7920, (z.1+4)%3960=(z.1+4)%360 ∧
      (z.2+4)%3960=(z.2+4)%360 := by decide +kernel
  have hd := subd _ d
  have sube : ∀ z ∈ C15120, (z.1+4)%7560=(z.1+4)%360 ∧
      (z.2+4)%7560=(z.2+4)%360 := by decide +kernel
  have he := sube _ e
  rw [join n (project _ 1800 3600 (by decide) (by decide) hc.1)
    (project _ 3960 7920 (by decide) (by decide) hd.1)
    (project _ 7560 15120 (by decide) (by decide) he.1)]
  rw [join m (project _ 1800 3600 (by decide) (by decide) hc.2)
    (project _ 3960 7920 (by decide) (by decide) hd.2)
    (project _ 7560 15120 (by decide) (by decide) he.2)]
  have last : ∀ z ∈ C3600, ((z.1+4)%360,(z.2+4)%360) ∈ offsets := by decide +kernel
  have h := last _ c
  change ((n%3600+4)%360,(m%3600+4)%360) ∈ offsets at h
  have rem (x : ℕ) : (x%3600+4)%360=(x+4)%360 :=
    ((Nat.mod_modEq x 3600).of_dvd (by decide : 360 ∣ 3600)).add_right _
  rwa [rem,rem] at h

theorem gap (n m a : ℕ) (par : n%2 ≠ m%2) (lo : 7 < n) (hi : n < 415796) :
    lucas m ≠ lucas n + a^3 := by
  intro eq
  have b : ∀ z ∈ offsets, z.1 ≤ 11 := by decide +kernel
  have h : (n+4)%415800 ≤ 11 := b _ (classification _ _ _ par eq)
  omega

end LucasCubes

theorem OMA.solution : OMA.R_oeis_a113191_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro n k a lo hi _ _ _ _
  exact LucasCubes.gap _ _ _ (by omega) (by omega) (by omega)
