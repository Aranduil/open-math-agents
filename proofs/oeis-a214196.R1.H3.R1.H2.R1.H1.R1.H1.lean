import OMAReductions.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1

-- Step oeis-a214196.R1.H3.R1.H2.R1.H1.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
-- Source: @para1lel's reduction to products of consecutive primes, R1.

namespace OMA.P_oeis_a214196_R1_H3_R1_H2_R1_H1_R1_H1

/-! Reuse a single certificate per modulus, independently of n.
For n between 301 and 450 the lower index is at most 112. The size
condition 45z < n² lets us extend the upper index to 330 for z ≥ 2500.
A zero length certifies a violation of the divisor condition instead. -/

-- Twelve bits per entry, least significant first. Check all ranks by counting.
private def tab (k : ℕ) : ℕ := (0x8f98f58ef8e98e18dd8db8cb8c38bf8bd8ad8a589f89b88387186985f85d85985385184183f83382982782382181580f8057f77ed7eb7e17db7d37cf7cd7c97c37bb7b579f79d78d78b77977376d76175775575174f74b74573772771f7137096fd6fb6f76f16df6d96d36cd6c56bb6b96ad6a36a169d68568367f67966565b65565364d64964764163d62f62b62361f61761160d6075fb5f35e75db5d55d15cf5cb5c95bf5b35ad5ab5a759f59959559358f58157756555d55755152f52952751b51751551150b5095034ff4fd4eb4e14d54cf4cd4c74c14bd4b14a94a349d49348b48147f46946345d45544f44944544343f42d42742541b41940f4094073fd3fb3f53f13e53df3d73d13cb3c73b93b33ad3a93a139738f38b37737337136d35f35b35935534733d33b33733532b32931d3133053012f92f52ef2e72e32dd2d72cf2c52bd2b32ab2a52a129529328d28728328127726b26926525f25925725124b24123b23923322d22321d20b2091fd1f71f31eb1e71df1d31cf1cd1c91c11bb1b71b11af1a51a319919118d18517f17b17516f16716115d15b15114b13d13913713312511b11911510f10d1071010fb0f10ef0e90e50e30df0d30c70c50c10bf0b50b30ad0a70a309d09709508b08908307f07106d06b06706506105905304f04904704303d03b03502f02b02902501f01d01701301100d00b007005003002 >>> (12 * k)) % 4096

private def test (p : ℕ) : Bool :=
  if p ≤ 48 then decide p.Prime else p.gcd (Nat.factorial 48) == 1

private lemma test_iff {p : ℕ} (hp : p < 2300) : test p = true ↔ p.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  next h =>
    rw [beq_iff_eq]
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hl : p.minFac ≤ 48 := by nlinarith
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
      rw [hc] at hd
      exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
    · intro hpr
      exact (hpr.coprime_iff_not_dvd.mpr (fun d => h (hpr.dvd_factorial.mp d))).gcd_eq_one

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => c == d
  | t+1, p, c, d =>
    if test p then (tab c == p) && scan t (p+1) (c+1) d
    else scan t (p+1) c d

private def ranked (p c : ℕ) : Prop :=
  Nat.count Nat.Prime p = c ∧ ∀ i, i < c → tab i = Nat.nth Nat.Prime i

private lemma advance (t p c d : ℕ) (lim : p+t ≤ 2300) (ok : ranked p c)
    (h : scan t p c d = true) : ranked (p+t) d := by
  induction t generalizing p c with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    exact h ▸ ok
  | succ t ih =>
    rw [scan] at h
    rw [show p + (t+1) = p+1+t by omega]
    split at h
    next ht =>
      have hp := (test_iff (by omega : p < 2300)).mp ht
      obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp h
      apply ih (p+1) (c+1) (by omega) _ hr
      refine ⟨by rw [Nat.count_succ, ok.1, if_pos hp], ?_⟩
      intro i hi
      by_cases hlt : i < c
      · exact ok.2 i hlt
      have he : i = c := by omega
      have hn : Nat.nth Nat.Prime c = p := by simpa only [ok.1] using Nat.nth_count hp
      rw [he, hn]
      exact eq_of_beq hb
    next ht =>
      have hp := mt (test_iff (by omega : p < 2300)).mpr ht
      apply ih (p+1) c (by omega) _ h
      exact ⟨by rw [Nat.count_succ, ok.1, if_neg hp, Nat.add_zero], ok.2⟩

private theorem rank_ok (i : ℕ) (hi : i < 330) : tab i = Nat.nth Nat.Prime i := by
  have h0 : ranked 0 0 := ⟨rfl, by intros; omega⟩
  have h1 := advance 460 0 0 88 (by decide) h0 (by decide +kernel)
  have h2 := advance 460 460 88 157 (by decide) h1 (by decide +kernel)
  have h3 := advance 460 920 157 220 (by decide) h2 (by decide +kernel)
  have h4 := advance 460 1380 220 282 (by decide) h3 (by decide +kernel)
  have h5 := advance 460 1840 282 342 (by decide) h4 (by decide +kernel)
  exact h5.2 i (by omega)

private def span (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => span i d * tab (i+d)

private lemma span_eq (i d : ℕ) (h : i+d ≤ 330) :
    span i d = ∏ k ∈ Finset.Ico i (i+d), Nat.nth Nat.Prime k := by
  induction d with
  | zero => simp [span]
  | succ d ih =>
    rw [span, ih (by omega), rank_ok _ (by omega), ← Nat.add_assoc,
      Finset.prod_Ico_succ_top (by omega)]

private def bound (z : ℕ) : ℕ := if z < 2500 then 301 else 330

-- One word per z coprime to six. The low byte is i-112 and the high byte is j-i.
private def good (z i d : ℕ) : Bool :=
  if d = 0 then decide (i + z / tab i < bound z) && (z % tab i == 0)
  else decide (i+d ≤ bound z) && (span i d % z == 1)

private def batch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, z, b =>
    if z.gcd 6 == 1 then
      good z (112 + b%256) (b/256%256) && batch t (z+1) (b/65536)
    else batch t (z+1) b

private def witness (z : ℕ) : Prop :=
  ∃ i d : ℕ, 112 ≤ i ∧ good z i d = true

private lemma batch_ok (t a b : ℕ) (h : batch t a b = true)
    (z : ℕ) (lo : a ≤ z) (hi : z < a+t) (hz : z.Coprime 6) : witness z := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    rw [batch] at h
    split at h
    next =>
      obtain ⟨hv, hr⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : z = a
      · subst z
        exact ⟨_, _, Nat.le_add_right _ _, hv⟩
      · exact ih (a+1) _ hr (by omega) (by omega)
    next hn =>
      have hne : z ≠ a := by
        rintro rfl
        exact hn (beq_iff_eq.mpr hz.gcd_eq_one)
      exact ih (a+1) b h (by omega) (by omega)

private def verified (t : ℕ) : Prop :=
  ∀ z : ℕ, 227 ≤ z → z < t → z.Coprime 6 → witness z

private lemma extend (t a b : ℕ) (v : verified a) (h : batch t a b = true) :
    verified (a+t) := by
  intro z lo hi hz
  by_cases he : z < a
  · exact v z lo he hz
  · exact batch_ok t a b h z (by omega) hi hz

private theorem all_moduli : verified 4500 := by
  have h0 : verified 227 := by intro z lo hi; omega
  have h1 := extend 210 227
    0x19d0125019a0250043301210354011f0192062c018e026c02a70326021b087b0308054203650333017d01130333058d0324010f031102b504010641016b010b0324023001bb010701630105015d028e01b001ac015801a903580603015101a1021d019c0199028d014902780191020101410188034101820139045e017a0178017401b4012f016d0277029c
    h0 (by decide +kernel)
  have h2 := extend 210 437
    0x400030467031d0002015c022c027b0001000002060157023a044b0701023c059a01520367053d0548014f0500014d0632023b0362047803200517034d014804670145069403370331030a0218022103100e250373013c0638013a054402070311036101b9013501b701330985083701b2013001af028202350226048f012b0b430230029f012902680982
    h1 (by decide +kernel)
  have h3 := extend 210 647
    0x220b0902a5040f064b0021077301950020001f001e001d03ac0325001c001b04b4018c0200001a031f01890019018702770185028900180017026d032e00160015017f0014017e02a60013001204430011077b001001750697000f040f0170000e0574066f000d03a80583000c02360537000b0221000a000902040c8d05ae000800070497000606970005
    h2 (by decide +kernel)
  have h4 := extend 210 857
    0x420041045009030040003f020903b3003e0a0b003d003c034d0327003b003a0765003900380339030c0697003702a6003601ba045c0035022a0034065c0033003201b50c51038d02100031063800300474002f002e01ad070c002d023b01aa002c0e340961002b002a01a70782073b040c01a4023c002900280027002604b402870373041e002500240023
    h3 (by decide +kernel)
  have h5 := extend 210 1067
    0xf0f03a80b69041f030a005c05830341005b07920e5e0509005a071d00590058053900570323005600550b3d0589031300540209063f00530f330052093c0051033107260050021d0278004f1b030287004e004d029f055a110407281f450697004c02b7004b1813004a04ae05440049032500480a140047004600450044028908730710049a038900431472
    h4 (by decide +kernel)
  have h6 := extend 210 1277
    0x7a00791204041e00780781033505ae0077171d007600750074050d04730073108a007200710070006f041a038303520710006e03b20c04006d03a9076b0623049f02b3006c04920496006b0296006a0c190069062b039911290e7b0e71097a030a0c520c23038700680c04006700660d62075f059a0065006400630062048a00610060026d005f005e005d
    h5 (by decide +kernel)
  have h7 := extend 210 1487
    0x971d7702b703330a380395048f078300960095009405440093089011430221056c032302a6009211430289009107880090008f0e7b008e008d008c0d72008b008a054402960c46085e008900880c57069700870086085f0e2900850b99008400830d8100820c2b037e0a9f0081058305660080196c0e360b18007f03000d080587007e0788007d007c007b
    h6 (by decide +kernel)
  have h8 := extend 210 1697
    0xe5400b20b471500020400b103330e7100b000af00ae00ad00ac080000ab040f086d0953075a00aa1b6b03610661033300a9191806a000a803a3303e193c00a70a9b08b200a60a0b1479187400a500a400a30e5c00a20369107d094903080c7900a1086d00a003a3009f0c3d009e06a10c61009d097004b7009c009b103004612674009a02040e6a00990098
    h7 (by decide +kernel)
  have h9 := extend 210 1907
    0x6490619117a04330922087412391039165a0daa106f0437126109610209067b16a3100206770268022d0335317e08821424115e099d0a5407710c43021d06620400040f03710b6709440471113f2f5f09340c0e00bb054c085e00ba076200b904361a300a93135707030c0400b800b73767064b03080e6a00b600b5025405ae18941d1f080900b4081d00b3
    h8 (by decide +kernel)
  have h10 := extend 210 2117
    0x2f23022a0c60045c0214028d0b6212200f01037718460377042e048f2368097f08a1126b020b067205210b6058031325077e082602301177077d03440d080d55052f3a6c0a8402a508000d60063b0f730976147c0f9102b3046702a610670e170c1908580634096007780f4e041f04441759086209b20362074b144a0b7804800c382e850e0c067b0325039b
    h9 (by decide +kernel)
  have h11 := extend 210 2327
    0x8812f0c0f2605b4399b0277065309051eb80dc11aa308ce1f4503111734224e080f0448041d06770c7103080d5d1270079c04860829134b096e0682093502150a92321f0c36105b044909630e250f180c9e0a8e2912098505970973103a561a0c4e2144046102552c29057e045a09970d080a9b0704112515831446025b0a060a3d129d08691d800f740396
    h10 (by decide +kernel)
  have h12 := extend 210 2537
    0x154d032f0474238913a0149c049a04bf03d108b20b05082603060694027f170418a21c964a1d2840020e08092665177e14320bb6030a11410eaa12611b640abd0496021809230c9403a80231202f027f701504d204900461076b0398345d05bf0c521d78085205d0047c06ad0aae36140c1f32810b6808bb027807780e6c093a072505a30a9f3c146c0b0841
    h11 (by decide +kernel)
  have h13 := extend 210 2747
    0x29a132e186708cd350e2968065b03d50359096b0d6403b91f2c05d202900e10046110b414681826286e039209980e0c02ab02c404b4141a1e61147f0abd26ae0f2013c0034e0661023b082b021d198c10490b8d0a0b149c08bf036b04780765382a06830c81146e081b0d0d05d1122f1c310f4902a70ac80c4103252793108a0583029f2a0a18000a8611b6
    h12 (by decide +kernel)
  have h14 := extend 210 2957
    0xb5f0b0208ce000203b6203b0ab1077e08410a700bb30521098b060a134517a12f63035203860236212304b32c2d00011099087900003b4620a8437b074713b61a9b1b1e146a2d3b13620d0d0869030831860c01160917c004240ec5044b07490b6d1d021d0c0e6b022109210c6d0c0308561e63496e16bd077c0399157f0bb60d7c310d2360029302011c2a
    h13 (by decide +kernel)
  have h15 := extend 210 3167
    0x8380f1511190009093a0e1a020417811c46066d065c026d105e0c8d040a050203c805cc0b2f0521116904a5136b000861150db30007029f132539290935044407a610bf06370a5b00063e1b1264096a0346045d0a692145128409c400050c0410051e090948483b0ca7000408b206880003062621640c8d099705bf26710d81037f09a0114303245e470fa9
    h14 (by decide +kernel)
  have h16 := extend 210 3377
    0x21095e58486c13ab0f9712a508cd19bd02ce023405bf2a8e073e000e066e063f0a310ca0329d19c0227512090fc6066f05c6067c000d0c750c0b24b61aac028802a503a82fa7080f092305cc186007380b890d1a0bbb000c202e07500ea204080b66042e28ac338e0e26053704360361000b177814ae0b3c09c804360c3a031d0e630d65000a076b08641043
    h15 (by decide +kernel)
  have h17 := extend 210 3587
    0xca10dca225400150a541a621e61066c0e3a6a460f6c1c94141a001415a0072405c9066f0bbd49843008093c14810d161a560d34001303730d63089b0c582f340f48001206a2022105830444564402020275021308d0001103100fbd1f0f0aca0c46111302b4176f045a0010025204481028038c105e1ab90d6b195c3361085e08a10238000f061d0ab50a1f
    h16 (by decide +kernel)
  have h18 := extend 210 3797
    0xfba08b922290e4d237a09b5001a192e823a030a472f08b204170a060278041d2046161b1d4e067f07761c520f020019197c0d7a041c1a0e30a503cc0e9324950db703990e4d051708d03e9289191b1d030804ad5f2709330bae0f6d0018047d112a03490fa41c631c0b00171035053b026d114404671d7708092da60c99040c1b240391001603a31b240723
    h17 (by decide +kernel)
  have h19 := extend 210 4007
    0x299918610921275d07602a6a0021023c0238054821470427493610903757036f0d6604390e1e299c0c9d09d00aae00200d440e43001f10270794116c1b020b305614001e238e053d001d081a0b3003130c860e380a0603ac0548030f060a04cc046704610200202e1615001c4f5f2816001b08580e0c055c0e360c8d109c04b4070b04900d03372816c2172d
    h18 (by decide +kernel)
  have h20 := extend 210 4217
    0xb91305000020028026c3203002712600f0107150a692dab5a190026033303771690068b0a0b02a7248c0467119805a62a48254802bc03ca0a830f9100010238037b041e1251000000250c033915062102160f490ac7002408460da300230a681e8f07ca02790f6914a60022537816ab0b090a910ba820444814126304ae42670b911c2c057d030a2caa0a24
    h19 (by decide +kernel)
  have h21 := extend 73 4427
    0xabd076503b702ab000318b71bb0272e0a8a08bb0e360726164b04670a4f21510534130a031d03963a2c0029040f0a034d16
    h20 (by decide +kernel)
  exact h21

theorem result : OMA.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n z lo hi _ hz hc hsize hmin hd
  have loglo : 8 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by norm_num; omega)
  have big : 45*z < n^2 := by
    have hh := (Nat.mul_lt_mul_of_pos_right hsize (Nat.succ_pos n.log2)).trans_le
      (Nat.div_mul_le_self (n^2) (n.log2+1))
    nlinarith [Nat.mul_le_mul_left (5*z) (show 9 ≤ n.log2+1 by omega)]
  have hz' : z < 4500 := by nlinarith [Nat.pow_le_pow_left hi 2]
  have limits : bound z ≤ n ∧ bound z ≤ 330 := by
    unfold bound
    split
    · omega
    · constructor
      · by_contra! h
        nlinarith [Nat.pow_le_pow_left h.le 2]
      · exact le_rfl
  obtain ⟨i, d, hl, ok⟩ := all_moduli z (by omega) hz' hc
  unfold good at ok
  split at ok
  next =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have hx : i < bound z := lt_of_le_of_lt (Nat.le_add_right _ _) ok.1
    rw [rank_ok i (hx.trans_le limits.2)] at ok
    have hw := hd i (by omega) (hx.trans_le limits.1) (Nat.dvd_of_mod_eq_zero ok.2)
    omega
  next =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    refine ⟨i, i+d, by omega, by omega, by omega, ?_⟩
    rw [span_eq i d (by omega)] at ok
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hz]
    exact ok.2

end OMA.P_oeis_a214196_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a214196_R1_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.P_oeis_a214196_R1_H3_R1_H2_R1_H1_R1_H1.result
