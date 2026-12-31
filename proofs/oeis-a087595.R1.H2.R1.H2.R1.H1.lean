import OMAReductions.R_oeis_a087595_R1_H2_R1_H2_R1

/-!
OEIS A087595, lengths 401 through 800.

The decimal shape lemma, modular powering and order argument below adapt
@ErwinTxp's proof for 101 through 400, proofs/oeis-a087595.R1.H2.R1.H1.lean
at lefttosolve2/open-math-agents commit 27fbbe887bc4efa6b04ab9e207414fc899c11f72.

Here each group of ten prefixes shares a single difference prime. Starting
at digit zero and following steps of prescribed absolute sizes in either
direction produces many prefixes with the same differences. Repetitions
of the leading digit cost no change in the value of the difference numeral.
For each group we check one common certificate and ten individual ones.
-/

namespace DigitWalks800

open OMA.S_oeis_a087595

private def changes (l : List ℕ) : List ℕ :=
  List.zipWith (fun a b : ℕ => Int.natAbs ((a : ℤ) - (b : ℤ))) l l.tail

private theorem prefix_zeros (t : ℕ) (l : List ℕ) :
    changes (0 :: (List.replicate t 0 ++ l)) =
    List.replicate t 0 ++ changes (0 :: l) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append]
    exact congrArg (List.cons 0) ih

private theorem shape (A t : ℕ) (hA : 0 < A) :
    (Nat.digits 10 (A * 10^(t+2) + 1)).length = (Nat.digits 10 A).length + t + 2 ∧
    dd (A * 10^(t+2) + 1) = dd (10*A) * 10^(t+1) + 1 := by
  have he : A * 10^(t+2) + 1 = 1 + 10 * (10^(t+1)*A) := by ring
  have hd : Nat.digits 10 (A * 10^(t+2) + 1) =
      1 :: 0 :: (List.replicate t 0 ++ Nat.digits 10 A) := by
    rw [he, Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide)),
      Nat.digits_base_pow_mul (by decide) hA, List.replicate_succ, List.cons_append]
  constructor
  · rw [hd]
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega
  · change Nat.ofDigits 10 (changes (Nat.digits 10 (A * 10^(t+2) + 1))) =
      Nat.ofDigits 10 (changes (Nat.digits 10 (10*A))) * 10^(t+1) + 1
    rw [hd, Nat.digits_base_mul (by decide) hA]
    change 1 + 10 * Nat.ofDigits 10 (changes (0 :: (List.replicate t 0 ++ Nat.digits 10 A))) = _
    rw [prefix_zeros, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, List.length_replicate]
    ring

/-- Evaluate a power modulo n in base 8. The explicit fuel bound
is checked along with each use, so running out cannot prove a false fact. -/
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | t+1, k =>
    if k = 0 then 1 % n else
    ((mpow n a t (k/8))^8 * a^(k%8)) % n

private theorem mpow_eq (n a t k : ℕ) (hk : k < 8^t) :
    mpow n a t k = a^k % n := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, mpow]
  | succ t ih =>
    rw [mpow]
    split
    · rename_i he
      simp [he]
    · rw [pow_succ] at hk
      rw [ih (k/8) (by omega), Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [← pow_mul, ← pow_add, show k/8 * 8 + k%8 = k by omega]

/-- A special case of Pocklington's criterion. Every prime factor of n
would have to exceed 5^r, by considering the order of a modulo the factor. -/
private theorem prime5 (n r a : ℕ)
    (hn : 1 < n) (hr : 0 < r) (hd : 5^r ∣ n-1) (hb : n < (5^r)^2)
    (x : ℕ) (hx : x = a^((n-1)/5) % n)
    (h5 : x^5 % n = 1) (hc : Nat.gcd n (x-1) = 1) : n.Prime := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp1 := hp.one_lt
  have hpn : p ∣ n := Nat.minFac_dvd n
  have : Fact p.Prime := ⟨hp⟩
  have hxq : (x : ZMod p) = (a : ZMod p)^((n-1)/5) := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', hx, Nat.mod_mod_of_dvd _ hpn]
  have hx5 : (x : ZMod p)^5 = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff']
    rw [← Nat.mod_mod_of_dvd _ hpn, h5]
  have hne : (x : ZMod p) ≠ 1 := by
    intro h
    rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff'] at h
    have hpd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (show n.Coprime (x-1) from hc) hpn hpd)
  have hdiv : 5 ∣ n-1 := dvd_trans (dvd_pow_self _ (ne_of_gt hr)) hd
  have ha : (a : ZMod p)^(n-1) = 1 := by
    conv_lhs => rhs; rw [← Nat.div_mul_cancel hdiv]
    rw [pow_mul, ← hxq, hx5]
  have hanz : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : n-1 ≠ 0)] at ha
    exact zero_ne_one ha
  let d := orderOf (a : ZMod p)
  obtain ⟨s, hs⟩ := (show d ∣ n-1 from orderOf_dvd_of_pow_eq_one ha)
  have hns : ¬ 5 ∣ s := by
    rintro ⟨v, hv⟩
    have he : (n-1)/5 = d*v :=
      Nat.div_eq_of_eq_mul_left (by decide) (by rw [hs, hv]; ring)
    apply hne
    rw [hxq, he, pow_mul]
    exact (congrArg (fun y : ZMod p => y^v) (pow_orderOf_eq_one (a : ZMod p))).trans
      (one_pow v)
  have hpow : 5^r ∣ d := by
    rw [hs] at hd
    have hcop := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hns).pow_left r
    exact hcop.dvd_of_dvd_mul_right hd
  have hpd : d ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hanz)
  have hle := Nat.le_of_dvd (by omega : 0 < p-1) (dvd_trans hpow hpd)
  by_contra hnot
  exact (not_le.mpr hb) ((Nat.pow_le_pow_left (show 5^r ≤ p by omega) 2).trans
    (Nat.minFac_sq_le_self (by omega) hnot))

private def good (n r a : ℕ) : Bool :=
  let x := mpow n a 900 ((n-1)/5)
  decide (1 < n ∧ 0 < r ∧ n < 8^900 ∧ 5^r ∣ n-1 ∧ n < (5^r)^2 ∧
    x^5 % n = 1 ∧ Nat.gcd n (x-1) = 1)

private theorem good_prime {n r a : ℕ} (ok : good n r a) : n.Prime := by
  unfold good at ok
  dsimp only at ok
  obtain ⟨hn, hr, hu, hd, hb, h5, hc⟩ := of_decide_eq_true ok
  exact prime5 n r a hn hr hd hb _
    (mpow_eq n a 900 _ ((Nat.div_le_self _ _).trans_lt (by omega))) h5 hc


/-- A row gives the prefix and a base certifying primality of the resulting number. -/
private def rowOK (n t B A a : ℕ) : Bool :=
  decide (0 < A ∧ (Nat.digits 10 A).length + t + 2 = n ∧ dd (10*A) = B ∧
    good (A * 10^(t+2)+1) (t+2) a)

private def covers (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ (dd p).Prime

private theorem row_sound {n t B A a : ℕ} (hq : (B * 10^(t+1) + 1).Prime)
    (ok : rowOK n t B A a) : covers n := by
  unfold rowOK at ok
  obtain ⟨hA, hn, hB, hp⟩ := of_decide_eq_true ok
  obtain ⟨hl, he⟩ := shape A t hA
  refine ⟨_, good_prime hp, hl.trans hn, ?_⟩
  rwa [he, hB]

private def rowsOK (t B : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (A,a) :: xs => rowOK n t B A a && rowsOK t B (n+1) xs

private theorem rows_sound {t B : ℕ} (hq : (B * 10^(t+1) + 1).Prime)
    (s : ℕ) (L : List (ℕ × ℕ)) (ok : rowsOK t B s L)
    (d : ℕ) (hl : s ≤ d) (hu : d < s + L.length) : covers d := by
  induction L generalizing s with
  | nil => simp at hu; omega
  | cons row L ih =>
    obtain ⟨A,a⟩ := row
    simp only [rowsOK, Bool.and_eq_true] at ok
    simp only [List.length_cons] at hu
    rcases hl.eq_or_lt with h | h
    · subst d
      exact row_sound hq ok.1
    · exact ih (s+1) ok.2 (by omega) (by omega)

/-- Check the common prime just once for this whole interval. -/
private def batch (s t B b : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  good (B * 10^(t+1)+1) (t+1) b && rowsOK t B s L

private theorem prepend {s k t B b : ℕ} {L : List (ℕ × ℕ)}
    (ok : batch s t B b L) (hk : k = s + L.length)
    (rest : ∀ d, k ≤ d → d ≤ 800 → covers d) :
    ∀ d, s ≤ d → d ≤ 800 → covers d := by
  intro d hd hmax
  rcases lt_or_ge d k with hl | hl
  · simp only [batch, Bool.and_eq_true] at ok
    exact rows_sound (good_prime ok.1) s L ok.2 d hd (by omega)
  · exact rest d hl hmax

private def rows401 : List (ℕ × ℕ) :=
  [(989796754210210125412, 2),
   (5567536754234232125632, 2),
   (55545796534656432125412, 2),
   (333343536798678654547632, 3),
   (5555567974356434656785412, 2),
   (77777787574356876432125412, 7),
   (111111121314578654232125632, 2),
   (7777777765314532434678985632, 2),
   (55555555565796578678656785412, 2),
   (555555555565758798654654325632, 2)]

set_option maxRecDepth 10000 in
private theorem block401 :
    batch 401 378 112231212112111131312 3 rows401 := by decide +kernel

private def rows411 : List (ℕ × ℕ) :=
  [(432030136967434136524, 3),
   (8876474358521454752364, 2),
   (66654696796365232574364, 3),
   (888876414530365210352364, 3),
   (4444432414530367432574524, 3),
   (44444456858974145878574524, 2),
   (222222212036536367434136524, 2),
   (6666666676414536965232536524, 2),
   (66666666654636536365232536524, 2),
   (888888888898696530367434136524, 2)]

set_option maxRecDepth 10000 in
private theorem block411 :
    batch 411 388 112331233313113231324 2 rows411 := by decide +kernel

private def rows421 : List (ℕ × ℕ) :=
  [(974545765457867689864, 2),
   (5536765787875687689864, 3),
   (11136545323457643423424, 2),
   (555536543545653467645464, 2),
   (5555536567567879865645464, 3),
   (77777796767545657867687864, 2),
   (111111130123545653421201024, 2),
   (7777777796545767657867865464, 2),
   (55555555536543121213243243464, 2),
   (333333333314345345457645423424, 3)]

set_option maxRecDepth 10000 in
private theorem block421 :
    batch 421 398 231112111121211211224 3 rows421 := by decide +kernel

private def rows431 : List (ℕ × ℕ) :=
  [(368974565686753013565, 2),
   (5524574543464575235765, 2),
   (77746796789864575213545, 2),
   (999968796567864579675345, 2),
   (7777742352121202313657565, 2),
   (99999964536765468979653565, 3),
   (111111142136787864531453565, 2),
   (1111111146752343246753675345, 2),
   (11111111142136545424531431345, 3),
   (999999999964314343202357453565, 2)]

set_option maxRecDepth 10000 in
private theorem block431 :
    batch 431 408 321231111221223122115 2 rows431 := by decide +kernel

private def rows441 : List (ℕ × ℕ) :=
  [(524353230212323013425, 2),
   (3364353458656765235685, 2),
   (55524353436456765235425, 2),
   (777742131236454345897685, 2),
   (5555520135674656545235425, 2),
   (11111146579874210101435425, 2),
   (999999964353452012321435425, 2),
   (3333333364313452456565897685, 2),
   (33333333302353214656765875685, 2),
   (555555555586531014656543657685, 3)]

set_option maxRecDepth 10000 in
private theorem block441 :
    batch 441 418 321221132111113121235 2 rows441 := by decide +kernel

private def rows451 : List (ℕ × ℕ) :=
  [(576542323258768985686, 3),
   (3356568765696546763246, 2),
   (77756546565474324347646, 2),
   (777798786543414542325646, 2),
   (7777754320121258768763246, 2),
   (11111134324543474564547686, 2),
   (111111134342123414546763246, 2),
   (3333333356546765696546541246, 3),
   (33333333354564545636546547646, 2),
   (999999999976546543258764547686, 7)]

set_option maxRecDepth 10000 in
private theorem block451 :
    batch 451 428 211121111331121131226 2 rows451 := by decide +kernel

private def rows461 : List (ℕ × ℕ) :=
  [(565745634767546896752, 2),
   (5565745478543546458752, 7),
   (77767523256987546896752, 2),
   (555565367856345764652352, 2),
   (1111121301256323124658752, 3),
   (33333345365410321342014352, 2),
   (555555543589856987546896752, 3),
   (3333333345301254789764214352, 2),
   (55555555545743254101324236752, 2),
   (333333333345743254789764674352, 2)]

set_option maxRecDepth 10000 in
private theorem block461 :
    batch 461 438 112311313112122131232 2 rows461 := by decide +kernel

private def rows471 : List (ℕ × ℕ) :=
  [(201245696746875234346, 2),
   (2245645474368657456546, 2),
   (44423421036746431456786, 2),
   (666643243252364213656786, 3),
   (4444467687696586453656546, 2),
   (88888865421258964231434546, 2),
   (222222243201258746879676786, 2),
   (8888888865643258746431454546, 2),
   (22222222243423414520213654346, 2),
   (888888888867687852142431456546, 2)]

set_option maxRecDepth 10000 in
private theorem block471 :
    batch 471 448 211211331322123111126 2 rows471 := by decide +kernel

private def rows481 : List (ℕ × ℕ) :=
  [(214757975435767652413, 2),
   (8874131357657565452413, 3),
   (44430353531013123230253, 11),
   (888874135353235323236853, 3),
   (4444458575353213543436853, 2),
   (44444430353579879767674253, 2),
   (666666652535353235323236853, 2),
   (2222222214135753453543452413, 3),
   (44444444430313131235767652413, 2),
   (222222222236313135657567896853, 2)]

set_option maxRecDepth 10000 in
private theorem block481 :
    batch 481 458 133222221122111132323 2 rows481 := by decide +kernel

private def rows491 : List (ℕ × ℕ) :=
  [(421013525476436865432, 2),
   (6643231303410214643232, 3),
   (88865435303410214243232, 3),
   (222201231303412452421212, 2),
   (6666643231363476436423212, 3),
   (44444421013585410230201212, 2),
   (888888865431363410230245432, 2),
   (4444444467675303256436421232, 2),
   (22222222243435363410214201012, 3),
   (444444444423457963410214201012, 3)]

set_option maxRecDepth 10000 in
private theorem block491 :
    batch 491 468 211122331312132211112 2 rows491 := by decide +kernel

private def rows501 : List (ℕ × ℕ) :=
  [(564576345324354134346, 7),
   (5546798565342312576786, 2),
   (11102132545342132578786, 2),
   (555568978567546578578986, 2),
   (3333342134765768754132346, 11),
   (99999986798567986576356786, 7),
   (333333320134765342356976786, 2),
   (9999999986798543102132578786, 2),
   (99999999986754789786798576786, 2),
   (555555555546756345324356312346, 3)]

set_option maxRecDepth 10000 in
private theorem block501 :
    batch 501 478 121213112121213211126 2 rows501 := by decide +kernel

private def rows511 : List (ℕ × ℕ) :=
  [(236768787674323410313, 2),
   (8874342101014323410353, 2),
   (22236786567652343410353, 2),
   (666652324543436565476353, 3),
   (4444458986545458765410313, 2),
   (88888874342323458767856313, 2),
   (444444452102121214565634753, 2),
   (6666666674324545436789856313, 2),
   (44444444452124543436565476313, 2),
   (222222222214546545436565634753, 3)]

set_option maxRecDepth 10000 in
private theorem block511 :
    batch 511 488 131121111131111313223 2 rows511 := by decide +kernel

private def rows521 : List (ℕ × ℕ) :=
  [(524564798756476786743, 2),
   (7746546978756854342143, 2),
   (77742324134532410102143, 2),
   (555586568534576856564523, 2),
   (5555524324132312034342143, 11),
   (55555524342534310256546743, 2),
   (555555520124756578632324523, 2),
   (5555555586568534312476568743, 2),
   (99999999964346356754254568743, 2),
   (333333333364564754534698764523, 2)]

set_option maxRecDepth 10000 in
private theorem block521 :
    batch 521 498 321123211212311121313 3 rows521 := by decide +kernel

private def rows531 : List (ℕ × ℕ) :=
  [(656365645765479754234, 2),
   (2234143465767635356434, 2),
   (66678523243123413534234, 2),
   (444456965467565697534654, 2),
   (4444434745687567635356454, 2),
   (22222234143423565475312434, 2),
   (222222212589867545635354654, 3),
   (2222222234745421343413134234, 2),
   (44444444454143467543479756454, 3),
   (444444444434743243101253578654, 2)]

set_option maxRecDepth 10000 in
private theorem block531 :
    batch 531 508 113311212111322212114 2 rows531 := by decide +kernel

private def rows541 : List (ℕ × ℕ) :=
  [(520120132320145312012, 2),
   (1146564576546523576432, 2),
   (33368786532124367534232, 2),
   (111142102132124367534232, 2),
   (9999968764312124523132012, 2),
   (11111142342132120145354212, 2),
   (999999964546534564587532012, 2),
   (5555555524564578786589754212, 7),
   (33333333368764532346523576432, 2),
   (111111111146764354346745756432, 2)]

set_option maxRecDepth 10000 in
private theorem block541 :
    batch 541 518 321121211121312212112 2 rows541 := by decide +kernel

private def rows551 : List (ℕ × ℕ) :=
  [(978647523642352457656, 2),
   (1134685365868758675676, 2),
   (77754203145202314675676, 3),
   (333310247965868752457656, 2),
   (3333310247967464352457876, 2),
   (33333310203523646536435656, 2),
   (777777756863521420136435676, 3),
   (7777777798685743646574679876, 2),
   (33333333312469743646536435676, 2),
   (555555555578647965242314235656, 2)]

set_option maxRecDepth 10000 in
private theorem block551 :
    batch 551 528 212232313221232121116 2 rows551 := by decide +kernel

private def rows561 : List (ℕ × ℕ) :=
  [(642301413424532576853, 2),
   (4424367413202134754253, 3),
   (66686523635464576976413, 3),
   (888864587479864310354253, 2),
   (2222246745257642132576853, 2),
   (66666646745257864356356413, 2),
   (444444464365853468976976413, 2),
   (8888888864301475464356312413, 11),
   (88888888868745257642356312413, 3),
   (666666666646587413468756356413, 2)]

set_option maxRecDepth 10000 in
private theorem block561 :
    batch 561 538 221313321221213212323 3 rows561 := by decide +kernel

private def rows571 : List (ℕ × ℕ) :=
  [(564689652545342035687, 2),
   (3346865896989786475467, 3),
   (33324201458567986475467, 2),
   (333320201436345324697867, 2),
   (3333320201436345342475467, 2),
   (11111120245236345764635687, 2),
   (555555542467436323124257687, 3),
   (7777777764645874765342035687, 2),
   (11111111124645214765324257687, 2),
   (555555555568687436345786857867, 2)]

set_option maxRecDepth 10000 in
private theorem block571 :
    batch 571 548 122213133112122321217 3 rows571 := by decide +kernel

private def rows581 : List (ℕ × ℕ) :=
  [(546789867686587868532, 2),
   (3346545467686523424132, 3),
   (33346543465420145424132, 2),
   (111102343243424523242532, 2),
   (9999986567687686745468532, 3),
   (77777786543423468965686312, 2),
   (777777764345689864521246312, 2),
   (1111111120101021202145642532, 2),
   (99999999986565643464589864132, 3),
   (111111111124543467864301202532, 2)]

set_option maxRecDepth 10000 in
private theorem block581 :
    batch 581 558 121111211221311223212 2 rows581 := by decide +kernel

private def rows591 : List (ℕ × ℕ) :=
  [(978787867452301024687, 3),
   (1134343423652365686867, 7),
   (77754345421458967864687, 2),
   (333356545645214587686867, 3),
   (3333356545687452145642467, 2),
   (33333356565421452365424687, 2),
   (333333356545421452365424687, 2),
   (1111111132343245214367868687, 2),
   (33333333354345689658743242467, 3),
   (333333333356767689652145686867, 2)]

set_option maxRecDepth 10000 in
private theorem block591 :
    batch 591 568 211111213131311222217 2 rows591 := by decide +kernel

private def rows601 : List (ℕ × ℕ) :=
  [(678642121012574234356, 2),
   (2212468789876358678976, 2),
   (44434202345656358678976, 2),
   (222212424567876314656756, 2),
   (6666656864545678530234576, 2),
   (88888898686567676314234576, 2),
   (666666654246545654136876576, 2),
   (6666666678686765676352434576, 2),
   (66666666676864565456352456756, 2),
   (222222222212464321012536454356, 2)]

set_option maxRecDepth 10000 in
private theorem block601 :
    batch 601 578 112221111113232111216 2 rows601 := by decide +kernel

private def rows611 : List (ℕ × ℕ) :=
  [(745245453102023254654, 2),
   (7745201213546423254234, 2),
   (77743643453102467698654, 2),
   (111143689875764689854654, 2),
   (1111145245457546865476454, 2),
   (33333301421235786421256434, 2),
   (999999967465457546467632454, 2),
   (1111111145201231320245412434, 2),
   (99999999967467653542423254654, 2),
   (111111111145245457568645634234, 7)]

set_option maxRecDepth 10000 in
private theorem block611 :
    batch 611 588 313211122122211312114 2 rows611 := by decide +kernel

private def rows621 : List (ℕ × ℕ) :=
  [(356534356568757578586, 2),
   (9978978756564353532586, 2),
   (11134534576768753578586, 2),
   (333356576754546753132586, 2),
   (3333312134354324313132586, 7),
   (55555576756756764579798586, 2),
   (111111132356756564313578586, 2),
   (5555555534312354564535798586, 2),
   (33333333312134534342135354146, 2),
   (999999999978754578764353578586, 2)]

set_option maxRecDepth 10000 in
private theorem block621 :
    batch 621 598 211211211121222213326 2 rows621 := by decide +kernel

private def rows631 : List (ℕ × ℕ) :=
  [(657425453201024643034, 2),
   (6653025453245686465854, 3),
   (88897425653423464645254, 2),
   (888879647675421202465854, 2),
   (2222213647657865420243034, 2),
   (88888879647675467646865854, 2),
   (444444453685657643202023034, 2),
   (4444444453647653245686423034, 2),
   (44444444435863435645424243634, 2),
   (666666666675241013423420243034, 3)]

set_option maxRecDepth 10000 in
private theorem block631 :
    batch 631 608 123231121211222213314 3 rows631 := by decide +kernel

private def rows641 : List (ℕ × ℕ) :=
  [(696424236743134632453, 3),
   (4474242014523132034653, 2),
   (66630246452143532032453, 7),
   (888852424214365354634653, 2),
   (2222258642014521356476453, 2),
   (44444474246458745756856453, 2),
   (888888858686874521356478653, 2),
   (4444444414642452145312478653, 2),
   (88888888858686896745798632013, 2),
   (888888888852464214523576412013, 7)]

set_option maxRecDepth 10000 in
private theorem block641 :
    batch 641 618 332222131312212312123 2 rows641 := by decide +kernel

private def rows651 : List (ℕ × ℕ) :=
  [(967876523642435242353, 2),
   (7745454521424235242313, 2),
   (11145678743686435246753, 2),
   (999965454587464235242353, 2),
   (7777745456589646897424313, 2),
   (55555587654523642453642353, 2),
   (111111145678967424657424353, 2),
   (3333333367654365868657424353, 2),
   (33333333365654365246879686753, 3),
   (999999999967898965246431424353, 7)]

set_option maxRecDepth 10000 in
private theorem block651 :
    batch 651 628 311111313222123221223 2 rows651 := by decide +kernel

private def rows661 : List (ℕ × ℕ) :=
  [(869879764212325213414, 2),
   (6685453120234325875414, 2),
   (66685679764210125235474, 2),
   (444425431320232125213474, 2),
   (8888869897546876785213474, 2),
   (66666647875346878763013474, 2),
   (444444425453120212341453414, 2),
   (2222222241235346432125213474, 2),
   (66666666647657568656569675474, 2),
   (666666666641213124654325875414, 2)]

set_option maxRecDepth 10000 in
private theorem block661 :
    batch 661 638 231122122111133121334 2 rows661 := by decide +kernel

private def rows671 : List (ℕ × ℕ) :=
  [(689686564232342346454, 2),
   (6687424342012102324654, 2),
   (66687424324654324346434, 2),
   (666645202124234342342454, 2),
   (4444421464320232346546434, 2),
   (22222245242102454542102454, 11),
   (222222201468764656568786434, 2),
   (2222222201424564232102324654, 2),
   (88888888867420120234324542454, 2),
   (444444444423642324654564542434, 2)]

set_option maxRecDepth 10000 in
private theorem block671 :
    batch 671 648 213221122111121122114 2 rows671 := by decide +kernel

private def rows681 : List (ℕ × ℕ) :=
  [(964745464124576578686, 2),
   (3302587868568798754686, 2),
   (33368523424786798978686, 3),
   (555586365646342134578646, 2),
   (1111142587646324578978686, 3),
   (11111146967646986756754646, 2),
   (555555520367864124576578646, 2),
   (7777777746365464124356578646, 2),
   (33333333368587646324356754686, 2),
   (999999999968523202568978798646, 3)]

set_option maxRecDepth 10000 in
private theorem block681 :
    batch 681 658 323311223121211212226 2 rows681 := by decide +kernel

private def rows691 : List (ℕ × ℕ) :=
  [(652101023645345435353, 2),
   (4452101201467987879753, 3),
   (66674343245245345431313, 2),
   (444430123465867565431353, 2),
   (8888896545645243123231313, 2),
   (66666674545423023543435313, 2),
   (888888874345689689787679753, 2),
   (4444444452123421465765675753, 2),
   (44444444452345645243565675353, 2),
   (888888888896767643645789875753, 2)]

set_option maxRecDepth 10000 in
private theorem block691 :
    batch 691 668 131111213212111122223 2 rows691 := by decide +kernel

private def rows701 : List (ℕ × ℕ) :=
  [(412014564345245687676, 2),
   (4476874546545243467676, 2),
   (88856874324321467645656, 2),
   (666634236564345865465456, 3),
   (2222254674324545245467676, 2),
   (44444412452342123023467876, 2),
   (888888854214324343689867676, 2),
   (6666666634658764321467687676, 2),
   (88888888856874564343023467656, 2),
   (888888888856452324343023423456, 3)]

set_option maxRecDepth 10000 in
private theorem block701 :
    batch 701 678 312131121113211211116 2 rows701 := by decide +kernel

private def rows711 : List (ℕ × ℕ) :=
  [(786757675321243635457, 2),
   (1102357875789865853457, 2),
   (11124531235345467413457, 2),
   (333324353435787865253457, 2),
   (3333346575431345643697657, 3),
   (33333346757675765467479897, 2),
   (777777768975453101243697657, 2),
   (5555555568757897567645257897, 2),
   (33333333346579897987643697897, 2),
   (777777777768797653567865853457, 2)]

set_option maxRecDepth 10000 in
private theorem block711 :
    batch 711 688 121221122111213321127 2 rows711 := by decide +kernel

private def rows721 : List (ℕ × ℕ) :=
  [(343587654545656865467, 2),
   (5545365454565434643467, 2),
   (33321365454345434689867, 2),
   (333323145656545456467867, 3),
   (5555545743456789876865467, 2),
   (33333345367678767876865687, 2),
   (111111123145656567656467867, 2),
   (7777777767523454343434689867, 3),
   (77777777765745434323234687867, 3),
   (333333333323145454343234245467, 2)]

set_option maxRecDepth 10000 in
private theorem block721 :
    batch 721 698 112311111111112211217 7 rows721 := by decide +kernel

private def rows731 : List (ℕ × ℕ) :=
  [(246898785253124352453, 3),
   (8864210125253564536453, 3),
   (22246454547475768752013, 2),
   (444464654347475342352013, 2),
   (6666646898763697568752453, 2),
   (44444468676563635324358653, 7),
   (666666686898985857986536453, 2),
   (8888888864234347475346796453, 2),
   (66666666646898985253564574653, 3),
   (444444444424656569631324314653, 2)]

set_option maxRecDepth 10000 in
private theorem block731 :
    batch 731 708 222111133322121232123 2 rows731 := by decide +kernel

private def rows741 : List (ℕ × ℕ) :=
  [(676434213101210125686, 2),
   (2212432453567676541246, 3),
   (66678656453567878985646, 2),
   (666654212457987676547686, 2),
   (4444434232453565456547646, 2),
   (44444454656435343234347646, 3),
   (888888898676431345432325646, 2),
   (6666666678656435321212347646, 2),
   (44444444432454675765654541246, 2),
   (222222222234676435765432341246, 2)]

set_option maxRecDepth 10000 in
private theorem block741 :
    batch 741 718 112112122111111131226 2 rows741 := by decide +kernel

private def rows751 : List (ℕ × ℕ) :=
  [(474346565753454657652, 2),
   (4414342123131232453452, 2),
   (66630102121353454235652, 2),
   (222252346565753456435652, 2),
   (4444414568787531234235452, 2),
   (22222252342121353454675452, 2),
   (444444474342123535454653452, 2),
   (2222222258986565753212457652, 2),
   (66666666636764565313232435652, 2),
   (888888888858768987575678653452, 7)]

set_option maxRecDepth 10000 in
private theorem block751 :
    batch 751 728 331121112221112121132 2 rows751 := by decide +kernel

private def rows761 : List (ℕ × ℕ) :=
  [(646745897654578963234, 3),
   (2242143675654312141234, 2),
   (22202145213234356525434, 2),
   (666642145235434534363434, 2),
   (4444468743657676754303434, 3),
   (88888868967457878754303234, 3),
   (444444424521431012134525434, 2),
   (6666666642143675434576525654, 2),
   (88888888864589657676756747654, 2),
   (666666666646743679878756585454, 3)]

set_option maxRecDepth 10000 in
private theorem block761 :
    batch 761 738 221313121111211331114 2 rows761 := by decide +kernel

private def rows771 : List (ℕ × ℕ) :=
  [(246532135436532130102, 2),
   (2202132135658756752342, 2),
   (66642134353236578752102, 2),
   (444464532313214354574342, 2),
   (2222242312357652312352102, 2),
   (44444424534353236798752102, 2),
   (666666646576753436578752342, 2),
   (2222222246532131014354314342, 2),
   (88888888868756575452134530102, 3),
   (888888888864534357896578752342, 2)]

set_option maxRecDepth 10000 in
private theorem block771 :
    batch 771 748 221211221131211231122 3 rows771 := by decide +kernel

private def rows781 : List (ℕ × ℕ) :=
  [(652434787545434574235, 2),
   (8896454767567876536435, 3),
   (88896434123123454314235, 2),
   (444436898543101212136875, 2),
   (6666658656321321212352435, 2),
   (88888874212543545656574235, 2),
   (444444452434767565676574235, 2),
   (6666666658676323101212136435, 2),
   (88888888896454767565456752435, 2),
   (888888888874234787545456758675, 2)]

set_option maxRecDepth 10000 in
private theorem block781 :
    batch 781 758 132113112111111232125 2 rows781 := by decide +kernel

private def rows791 : List (ℕ × ℕ) :=
  [(875346354231453463674, 2),
   (4453564756431431025874, 2),
   (88875320354213013463674, 2),
   (444457564798679679863674, 2),
   (2222213542578675213425214, 2),
   (88888875764134653657863674, 2),
   (222222235786354213675685214, 3),
   (6666666675324134675235463674, 2),
   (44444444431324798657435685214, 3),
   (444444444453120354675879863014, 2)]

set_option maxRecDepth 10000 in
private theorem block791 :
    batch 791 768 122123212123121233134 2 rows791 := by decide +kernel

private theorem all_lengths : ∀ d, 401 ≤ d → d ≤ 800 → covers d := by
  refine prepend (k := 411) block401 (by decide +kernel) ?_
  refine prepend (k := 421) block411 (by decide +kernel) ?_
  refine prepend (k := 431) block421 (by decide +kernel) ?_
  refine prepend (k := 441) block431 (by decide +kernel) ?_
  refine prepend (k := 451) block441 (by decide +kernel) ?_
  refine prepend (k := 461) block451 (by decide +kernel) ?_
  refine prepend (k := 471) block461 (by decide +kernel) ?_
  refine prepend (k := 481) block471 (by decide +kernel) ?_
  refine prepend (k := 491) block481 (by decide +kernel) ?_
  refine prepend (k := 501) block491 (by decide +kernel) ?_
  refine prepend (k := 511) block501 (by decide +kernel) ?_
  refine prepend (k := 521) block511 (by decide +kernel) ?_
  refine prepend (k := 531) block521 (by decide +kernel) ?_
  refine prepend (k := 541) block531 (by decide +kernel) ?_
  refine prepend (k := 551) block541 (by decide +kernel) ?_
  refine prepend (k := 561) block551 (by decide +kernel) ?_
  refine prepend (k := 571) block561 (by decide +kernel) ?_
  refine prepend (k := 581) block571 (by decide +kernel) ?_
  refine prepend (k := 591) block581 (by decide +kernel) ?_
  refine prepend (k := 601) block591 (by decide +kernel) ?_
  refine prepend (k := 611) block601 (by decide +kernel) ?_
  refine prepend (k := 621) block611 (by decide +kernel) ?_
  refine prepend (k := 631) block621 (by decide +kernel) ?_
  refine prepend (k := 641) block631 (by decide +kernel) ?_
  refine prepend (k := 651) block641 (by decide +kernel) ?_
  refine prepend (k := 661) block651 (by decide +kernel) ?_
  refine prepend (k := 671) block661 (by decide +kernel) ?_
  refine prepend (k := 681) block671 (by decide +kernel) ?_
  refine prepend (k := 691) block681 (by decide +kernel) ?_
  refine prepend (k := 701) block691 (by decide +kernel) ?_
  refine prepend (k := 711) block701 (by decide +kernel) ?_
  refine prepend (k := 721) block711 (by decide +kernel) ?_
  refine prepend (k := 731) block721 (by decide +kernel) ?_
  refine prepend (k := 741) block731 (by decide +kernel) ?_
  refine prepend (k := 751) block741 (by decide +kernel) ?_
  refine prepend (k := 761) block751 (by decide +kernel) ?_
  refine prepend (k := 771) block761 (by decide +kernel) ?_
  refine prepend (k := 781) block771 (by decide +kernel) ?_
  refine prepend (k := 791) block781 (by decide +kernel) ?_
  refine prepend (k := 801) block791 (by decide +kernel) ?_
  omega

end DigitWalks800

theorem OMA.solution : OMA.R_oeis_a087595_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact DigitWalks800.all_lengths n hlo hhi
