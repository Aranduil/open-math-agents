import OMAReductions.R_oeis_a218086_R1_H1_R1_H2_R1

-- Source: https://oeis.org/A218086 and https://oeis.org/A000043 (guidance on the finite intervals).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a218086.R1.H1.R1.lean
-- Source: https://www.mersenne.org/report_factors/ (additional trial divisors, GIMPS PrimeNet).
-- The parent reduction by @MonMothma1ABY uses finite kernel scans for earlier indices.
-- Here use trial division and Fermat's congruence. First isolate k = 4253 or k = 4423, then
-- bound both logarithms via ratios near 1 to isolate the two possible n intervals.

namespace Gap218086

def fast (m i : ℕ) := Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x^2%m) i

lemma cast_fast (m i : ℕ) :
    (fast m i : ZMod m) = (3 : ZMod m)^(2^i : ℕ) := by
  induction i with
  | zero =>
    change (↑(3 : ℕ) : ZMod m) = _
    norm_num
  | succ i ih =>
    change (↑(fast m i ^ 2 % m) : ZMod m) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, ih, pow_succ 2, pow_mul]

lemma fermat (p : ℕ) (h : (mersenne p).Prime) (hp : 4252 < p) :
    fast (mersenne p) p % mersenne p = 9 := by
  have hn : 9 < mersenne p := lt_trans (show 9 < mersenne 4252 by decide +kernel)
    (mersenne_lt_mersenne.mpr hp)
  have : Fact (mersenne p).Prime := ⟨h⟩
  have e : (fast (mersenne p) p : ZMod (mersenne p)) = ↑(9 : ℕ) := by
    rw [cast_fast, ← succ_mersenne, pow_succ, ZMod.pow_card]
    norm_num
  have he : fast (mersenne p) p % mersenne p = 9 % mersenne p :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  exact he.trans (Nat.mod_eq_of_lt hn)

-- Trial divisors 2jp + 1 in increasing order of the associated exponent.
-- The proof needs only the bounds below and kernel-checked gcd calculations,
-- independently of the source of the divisors or whether they are prime.
set_option maxRecDepth 10000 in
def divisors : List ℕ :=
  [918648240952126271, 8543, 25639, 80203116140787492698009223167, 34313, 893777, 946574521,
    159211271, 36055069969873, 12100966474679, 43360962365747604112466717235823, 61223,
    8783, 149118978601, 34582608761, 30735944006497, 26647, 71153, 196315807, 1631263,
    1498603993, 14479706658892300816736754888747697, 5854799, 6393188928634500752988047,
    21381209, 135391, 27103, 6537366161, 19651821391729, 205815409, 136471, 72977,
    622304041006452740824160434864315474346236458056663, 27583, 626009, 110051730487,
    222056657, 194839, 27596389885210603211826035351, 595073, 440221842011689948657231,
    1145623, 177367777000231, 21672542207, 25920616132094129, 572303, 2909369,
    61944189981415866671112479477273, 362881855889769844394256911, 268982617, 114217,
    3694965073643903392086015598839991, 114889, 6854888399, 67103,
    95107521213788362634330367555986457210799, 28807, 28879,
    119616429400858789246117983557623, 989629142336959, 29167, 9743,
    384899903860394486820209, 262049930657, 49031, 17693989783, 9839, 33264527, 29599,
    224209400033890009931837488284049711636925260561, 9887, 243284941247, 148711, 327823,
    879473249, 5798233674070162400497237352133948204889121, 13274064994423, 79889,
    209959, 10007, 36425449, 80177, 40169, 606490566146953, 10079, 10103, 179331433,
    127615111167457, 40911503911841, 40697, 13582766112419006118398423, 8110591, 51071,
    44652248830618077673, 82978991, 4185169817, 107893061830917983, 6531089, 10343,
    248593, 155671, 31183, 1945613591, 1129033, 10463, 994271, 4022017, 42089, 38134337,
    10559, 24715081, 4449481, 10607, 4379627179880971499877583266262615461322386849281,
    2372950817, 2426064004333395742703, 310127, 25689701826359, 48170713, 35028913631,
    32359, 10799, 3926359707497, 5326393, 433361, 782469299187971113, 54311, 2087809,
    3656353, 2930273793047969596698853986078324244506549586319342419121, 2517439,
    206252836463853481, 753523338932084919041220877353528938929, 888247, 693127,
    21675553, 662281, 88337, 249997794593, 940271, 33343, 534049, 37813511,
    194068767222503, 129359320121, 52462455217, 1135847, 11279, 49748069257,
    29344601623139452340102540734183, 2828212481, 71199037537, 218122607, 867830287,
    122398868791, 875183, 919724609777, 100465287743791, 1918055679217805939887, 11423,
    34303, 438596920096930297, 48224401, 643217, 4088779944647, 924641,
    2406840633283729162356197916395548795481, 926561, 34807, 139369,
    79063000874994277751315148907828539364795889, 88805177, 91658711, 712847, 4105999,
    279866694071779813592303016839839, 9080465102919076112833, 46889, 16239857,
    1182184688161, 2560595532531701427371780022123225088181047175166718282727, 662671081,
    2970583620693002864570235337, 11807, 39615112643045557727531880705107806493554991,
    198969391, 617657, 2694642773231, 3883379567, 60583758167, 288529, 84407,
    58194583651751, 11155520642419038056369903183, 31301267434013399, 1061934183028727,
    206279, 1347181665686696152773873989250263072133313, 52969672361, 40684558428994327,
    7906897, 2530783, 81237913, 12263, 89505004194252474001, 884593,
    41946341707022612971225440961, 591649, 37039, 297457, 61991, 148873,
    1110196860540711188306812523817624319633363099818286801, 7910022330311,
    555190029021937960947814145119, 165989240868343, 2554089851655343, 12527,
    10279965366823, 13959247, 37663, 5029601, 8371129231783, 150959359, 3647759, 694871,
    12647, 26367627467345446174566335936121340946860202281,
    867442823536500063364056974417, 9045119, 38119, 1559789651884561141271, 404816368127,
    63671, 38239, 4972928063, 191671, 1944689, 5689007, 10951609, 51593,
    1835345745569959138793, 63612540526125463, 2796337, 622177, 12983, 4890751, 731249,
    5954218817991769671847, 13103, 1454767, 13127, 6621553, 71740065988607,
    789788513056621835547617455039685666797407894620591, 57296124370235529118491623,
    8034113, 471762607, 5203409, 4305755071, 226211124686120782835233945344253671049543,
    33930121529, 6766423, 320648629862234889621472578316217395385028879203662321,
    142168007, 321169, 167900095177, 442399, 770678287537, 1290049, 741071, 26340857,
    35331931073, 108497, 248207439687089, 13261715767, 217697,
    11610103966191879627695393, 108958921, 8286786631, 229091334408799, 41047,
    1567422963895137373273, 1608865639, 257051719, 288583, 1885943, 13799, 60312932423,
    3415848123679, 55337, 180623, 6879511, 55673, 584208887, 1072919, 41863, 13967,
    15150796780703, 2169071, 39107810033, 54547899457, 990366863, 373119647, 1252943,
    14087, 621017, 14159, 14207, 420123402383, 2410950176567, 1867799, 14303, 26058761,
    40689508079890260035646243353, 48871601, 5409137, 172969, 14423, 4565381799020249,
    164362193, 6846585126656039, 140293584015721, 616371151999917979410919391,
    64222791715560094681, 52613263, 102267887, 1868033, 42715085233, 21069822509327,
    458072843161, 5491103102393, 42197959,
    68395426428631245237167716855062743466651615583157434009, 135953283494993,
    6525239233, 1022719, 118673, 1735955307676370227033, 95506919, 19969847, 134263,
    8303323208630384921910830498744689673, 155813430814304469564431631959, 179689,
    1732276648889069656007, 99121783, 71722077351430099722929, 12012167,
    14243534274472525406257, 105407, 723553, 9711963409, 16980751, 7460767289,
    17268839507863, 589759, 45439, 757126627374005209, 5889276287, 288383, 1897751,
    918910927273, 550009, 15287, 131093887, 184153, 3994121, 445847, 15383, 19446841,
    8964079, 139663, 872369, 15647, 2367983, 47119, 1180951, 517471639, 259250617, 15767,
    47407, 546405329, 63353, 498813937, 152889601, 2066542193, 80111, 128273, 968554799,
    219927431, 7043567, 3498814409, 96671999, 712889, 16223, 25798649, 6708343, 3136129,
    800759, 4318513, 14759783, 1988999, 920753, 214007, 1054337, 16487, 727673, 1042399,
    36877151, 199033, 382583, 50119, 50263, 9276023, 488303, 353767, 67433, 809377,
    1404527, 203209, 680081, 3042625769, 100402343, 243583, 17218217, 731287, 84263,
    102144937, 2328576898800241, 3710873, 1245067728857, 468929399474410665907657,
    24371796370525133247710669713409, 483442950007662777621720527, 7182520159, 117087767,
    18870894799485089, 97157716363151, 23302435803321697487, 107816551,
    1515126718627412711220193, 7327553459172545709217481446597645480698552986153,
    451131505419601, 10376349547873, 788003147648644892030593601, 86621503,
    273934443730307466400313999813703601409, 84719, 487120009, 100099199, 8902111,
    254383, 1676784233, 10632698655146783, 932999, 26735311, 2376809]

set_option maxRecDepth 10000 in
lemma divisors_small : divisors.all (fun d => decide (0 < d ∧ d < mersenne 4252)) = true := by
  decide +kernel

/-- For each possible exponent reject when p has a small factor, when 2^p - 1
has a factor in a short list, or when a Fermat congruence with base 3 fails. -/
def passes (p : ℕ) : Bool :=
  decide (p = 4253 ∨ p = 4423) ||
  decide (p.gcd (Nat.factorial 210) ≠ 1) ||
  decide ((mersenne p).gcd divisors.prod ≠ 1) ||
  decide (fast (mersenne p) p % mersenne p ≠ 9)

def covered (a b : ℕ) : Prop :=
  ∀ p : ℕ, a ≤ p → p < b → p.Prime → LucasLehmerTest p → p = 4253 ∨ p = 4423

lemma join {a b c : ℕ} (u : covered a b) (v : covered b c) : covered a c := by
  intro p h₁ h₂
  rcases lt_or_ge p b with h | h
  · exact u p h₁ h
  · exact v p h h₂

lemma block {a b : ℕ} (ha : 4252 < a) (hc : (List.range' a (b-a)).all passes = true) :
    covered a b := by
  intro p hlo hhi hp hll
  have pm : (mersenne p).Prime := lucas_lehmer_sufficiency p (by omega) hll
  have hm : mersenne 4252 < mersenne p := mersenne_lt_mersenne.mpr (by omega)
  have he : p.gcd (Nat.factorial 210) = 1 :=
    (hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)).gcd_eq_one
  have hf : (mersenne p).gcd divisors.prod = 1 := by
    refine (Nat.coprime_list_prod_right_iff.mpr ?_).gcd_eq_one
    intro d hd
    have hh := of_decide_eq_true (List.all_eq_true.mp divisors_small d hd)
    exact pm.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh.1 (lt_trans hh.2 hm))
  have h := List.all_eq_true.mp hc p (List.mem_range'.mpr ⟨p-a, by omega, by omega⟩)
  simpa only [passes, he, hf, fermat p pm (by omega), ne_eq, not_true_eq_false,
    decide_false, Bool.or_false, decide_eq_true_eq] using h

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part4253 : covered 4253 6581 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part6581 : covered 6581 7607 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part7607 : covered 7607 7727 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part7727 : covered 7727 7829 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part7829 : covered 7829 7949 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part7949 : covered 7949 8117 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part8117 : covered 8117 8291 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part8291 : covered 8291 8369 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part8369 : covered 8369 8505 :=
  block (by decide) (by decide +kernel)

lemma indices : covered 4253 8505 :=
  join (join (join part4253 part6581) (join part7607 part7727)) (join (join part7829
    part7949) (join part8117 (join part8291 part8369)))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part40577 : covered 40577 40630 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part42131 : covered 42131 42239 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part42239 : covered 42239 42293 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part42293 : covered 42293 42433 :=
  block (by decide) (by decide +kernel)

set_option maxRecDepth 180000 in
set_option maxHeartbeats 8500000 in
lemma part42433 : covered 42433 42448 :=
  block (by decide) (by decide +kernel)

lemma exponents : covered 42131 42448 :=
  join (join part42131 part42239) (join part42293 part42433)

lemma log_bounds (x : ℝ) (hx : 0 < x) (p q : ℕ) :
    (q * Real.log 2 + 1 - 2^q / x^p ≤ p * Real.log x) ∧
    (p * Real.log x ≤ q * Real.log 2 + x^p / 2^q - 1) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)^q / x^p by positivity)
  have h' := Real.log_le_sub_one_of_pos (show 0 < x^p / (2 : ℝ)^q by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h h'
  constructor <;> linarith

lemma log_4423 :
    let L := Real.log 4423
    8.3945 < L ∧ L < 8.3946 ∧ 2.1275 < Real.log L ∧ Real.log L < 2.1277 := by
  dsimp only
  have h := log_bounds 4423 (by norm_num) 9 109
  have h' := log_bounds 8.3945 (by norm_num) 14 43
  have h'' := log_bounds 8.3946 (by norm_num) 14 43
  norm_num at h h' h''
  have hlo : 8.3945 < Real.log 4423 := by linarith only [h.1, Real.log_two_gt_d9]
  have hhi : Real.log 4423 < 8.3946 := by linarith only [h.2, Real.log_two_lt_d9]
  refine ⟨hlo, hhi, ?_, ?_⟩
  · have H := Real.log_le_log (by norm_num) hlo.le
    linarith only [H, h'.1, Real.log_two_gt_d9]
  · have H := Real.log_le_log (by linarith) hhi.le
    linarith only [H, h''.2, Real.log_two_lt_d9]

lemma window (n : ℕ)
    (h : let L := Real.log 4423
         let v := Real.log L
         |((n : ℝ) / 4423 - (L + v - 1)) * L - v + 9/5| ≤ 3/10) :
    42130 < n ∧ n < 42448 := by
  dsimp only at h
  obtain ⟨ha,hb,hc,hd⟩ := log_4423
  obtain ⟨he,hf⟩ := abs_le.mp h
  set L := Real.log 4423
  set v := Real.log L
  let u := (n : ℝ)/4423 - (L+v-1)
  have hL : 0 < L := by linarith
  constructor
  · by_contra! hno
    have hu : u ≤ 42130/4423 - (8.3945+2.1275-1) := by
      unfold u
      have hh : (n : ℝ) ≤ 42130 := by exact_mod_cast hno
      linarith
    have hu' := mul_le_mul_of_nonneg_right hu hL.le
    unfold u at hu'
    linarith
  · by_contra! hno
    have hu : 42448/4423 - (8.3946+2.1277-1) ≤ u := by
      unfold u
      have hh : 42448 ≤ (n : ℝ) := by exact_mod_cast hno
      linarith
    have hu' := mul_le_mul_of_nonneg_right hu hL.le
    unfold u at hu'
    linarith

lemma window4253 (n : ℕ)
    (h : let L := Real.log 4253
         let v := Real.log L
         |((n : ℝ) / 4253 - (L + v - 1)) * L - v + 9/5| ≤ 3/10) :
    n < 40630 := by
  have h₁ := log_bounds 4253 (by norm_num) 18 217
  have h₂ := log_bounds 8.3554 (by norm_num) 16 49
  norm_num at h₁ h₂
  have hlo : 8.3553 < Real.log 4253 := by linarith only [h₁.1, Real.log_two_gt_d9]
  have hhi : Real.log 4253 < 8.3554 := by linarith only [h₁.2, Real.log_two_lt_d9]
  have hv : Real.log (Real.log 4253) < 2.123 := by
    have H := Real.log_le_log (by linarith) hhi.le
    linarith only [H, h₂.2, Real.log_two_lt_d9]
  dsimp only at h
  have hf := (abs_le.mp h).2
  by_contra! hno
  have hu : 40630/4253 - (8.3554+2.123-1) ≤
      (n : ℝ)/4253 - (Real.log 4253+Real.log (Real.log 4253)-1) := by
    have hh : 40630 ≤ (n : ℝ) := by exact_mod_cast hno
    linarith only [hhi, hv, hh]
  have hu' := mul_le_mul_of_nonneg_right hu (show 0 ≤ Real.log 4253 by linarith only [hlo])
  linarith only [hlo, hv, hu', hf]

end Gap218086

open Gap218086

theorem OMA.solution : OMA.R_oeis_a218086_R1_H1_R1_H2_R1.H1 := by
  intro k n hlo hhi hn hkp hnp _ _ hkll hnll
  rcases indices k hlo (by omega) hkp hkll with rfl | rfl
  · dsimp only
    norm_num only [Nat.cast_ofNat]
    by_contra! h
    have hn' := part40577 n hn (window4253 n h) hnp hnll
    omega
  · dsimp only
    norm_num only [Nat.cast_ofNat]
    by_contra! h
    obtain ⟨hn₁,hn₂⟩ := window n h
    have hn' := exponents n hn₁ hn₂ hnp hnll
    omega
