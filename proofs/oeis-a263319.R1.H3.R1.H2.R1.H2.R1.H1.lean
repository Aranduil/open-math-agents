import OMAReductions.R_oeis_a263319_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a263319.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @BAIPIAOKER
/-!
# Separation and a scale-independent restriction for Sun's third product

For F(n) = φ(n²)π(n²), the comparison of ga and gb cancels gφ(g).
The lemma collision_window confines every remaining equality to bφ(b) ≤ a²
and 2b⁵ ≤ 9a⁶, even if the common divisor is arbitrarily large.

For the initial segment, use a single primorial through 1700 for all
intervals above 42². Each integer tested there exceeds 1700 and is at most
1700². Below that point the sieve stops at the next square root.
A checked left inverse distinguishes all first 1700 values. The maximum
through 1200 is smaller than 738720 · π(1700²). The tail estimate uses
the sharp bound 2n² ≤ 9φ(n)³, with equality at n = 6.

The square-interval count, small totient evaluator and table-based left
inverse adapt @BAIPIAOKER's adjacent 301–600 proof (PR #407683, file
proofs/oeis-a263319.R1.H3.R1.H2.R1.H1.lean) and the interval cutoff
approach of @ordinarybob in proofs/oeis-a263319.R1.H3.R1.H1.lean.
Source https://oeis.org/A263319
-/

namespace OMA.Gap

private def F (n : ℕ) := (n^2).totient * Nat.primeCounting (n^2)

private theorem F_eq (n : ℕ) (hn : 0 < n) :
    F n = n * n.totient * Nat.primeCounting (n^2) := by
  have h := Nat.totient_gcd_mul_totient_mul n n
  rw [Nat.gcd_self] at h
  have hsq : (n^2).totient = n * n.totient := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn)
    rw [sq, h]
    ring
  rw [F, hsq]

private def weight (n : ℕ) : ℕ :=
  (if 2 ∣ n then 4 else 1) * (if 3 ∣ n then 9 else 8)

private lemma weight_mul {a b : ℕ} (hc : a.Coprime b) :
    weight a * weight b = 8 * weight (a*b) := by
  have h₂ := fun (u : 2 ∣ a) (v : 2 ∣ b) =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) u v hc
  have h₃ := fun (u : 3 ∣ a) (v : 3 ∣ b) =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) u v hc
  unfold weight
  simp only [Nat.prime_two.dvd_mul, Nat.prime_three.dvd_mul]
  by_cases ha : 2 ∣ a <;> by_cases hb : 2 ∣ b <;>
    by_cases hu : 3 ∣ a <;> by_cases hv : 3 ∣ b <;>
    first | exact (h₂ ha hb).elim | exact (h₃ hu hv).elim |
      norm_num [ha, hb, hu, hv]

/-- The exceptional local factors in n²/φ(n)³ are 4 at 2 and 9/8 at 3.
    Having a higher power in the index can only reduce either factor. -/
theorem weighted_totient (n : ℕ) :
    8 * n ^ 2 ≤ weight n * n.totient ^ 3 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => norm_num [weight]
    | succ k =>
      have base : 8*p^2 ≤ weight (p^(k+1)) * (p-1)^3 := by
        have hd : p ∣ p ^ (k+1) := dvd_pow_self _ (by omega)
        rcases eq_or_ne p 2 with rfl | hn
        · have := show 8 ≤ (if 3 ∣ 2^(k+1) then 9 else 8 : ℕ) by split <;> decide
          unfold weight
          rw [if_pos hd]
          omega
        rcases eq_or_ne p 3 with rfl | ht
        · unfold weight
          rw [if_pos hd]
          split <;> decide
        have hp4 : 4 ≤ p := by have := hp.two_le; omega
        have hpow : p^2 ≤ (p-1)^3 := by
          have he : p = (p-4)+4 := by omega
          have he' : p-1 = p-4+3 := by omega
          rw [he', he]
          simp only [Nat.add_sub_cancel]
          nlinarith [Nat.zero_le ((p-4)^3)]
        apply (Nat.mul_le_mul_left 8 hpow).trans
        exact Nat.mul_le_mul_right _ (by unfold weight; split <;> split <;> decide)
      rw [Nat.totient_prime_pow_succ hp, pow_succ p k, mul_pow, mul_pow]
      have hpos : 0 < p^k := pow_pos hp.pos _
      calc
        _ = (8*p^2) * (p^k)^2 := by ring
        _ ≤ (weight (p^(k+1)) * (p-1)^3) * (p^k)^3 :=
          Nat.mul_le_mul base (Nat.pow_le_pow_right hpos (by decide))
        _ = _ := by rw [pow_succ p k]; ring
  | coprime a b _ _ hab ha hb =>
    have h := Nat.mul_le_mul ha hb
    rw [mul_mul_mul_comm 8, mul_mul_mul_comm (weight a), weight_mul hab,
      ← mul_pow, ← mul_pow, ← Nat.totient_mul hab] at h
    rw [mul_assoc, mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)

theorem height (n : ℕ) : 2 * n^2 ≤ 9 * n.totient^3 := by
  have h := (weighted_totient n).trans
    (Nat.mul_le_mul_right _ (by unfold weight; split <;> split <;> decide : weight n ≤ 36))
  omega

private lemma totient_upper (a g : ℕ) (ha : 0 < a) :
    Nat.totient (g*a) ≤ a * Nat.totient g := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a = 1
    · simp [h]
    let p := a.minFac
    have hp : p.Prime := Nat.minFac_prime h
    have hd : p ∣ a := Nat.minFac_dvd a
    have hx := ih (a / p) (Nat.div_lt_self ha hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos)
    calc
      Nat.totient (g*a) = Nat.totient (p*(g*(a/p))) := by
        rw [mul_left_comm p, Nat.mul_div_cancel' hd]
      _ ≤ p * Nat.totient (g*(a/p)) := by
        by_cases hdv : p ∣ g*(a/p)
        · exact (Nat.totient_mul_of_prime_of_dvd hp hdv).le
        · rw [Nat.totient_mul_of_prime_of_not_dvd hp hdv]
          exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ ≤ p * (a/p * Nat.totient g) := Nat.mul_le_mul_left p hx
      _ = _ := by rw [← mul_assoc, Nat.mul_div_cancel' hd]

private lemma totient_lower (b g : ℕ) (hg : 0 < g) :
    g.totient * b.totient ≤ (g*b).totient := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left b hg))
  rw [Nat.totient_gcd_mul_totient_mul, mul_comm _ (g.gcd b)]
  exact Nat.mul_le_mul_right _ (Nat.totient_le _)

/-- Uniformly in the common factor g, a collision with smaller reduced
    index a can only occur when b φ(b) ≤ a². -/
theorem scaled_separation (g a b : ℕ) (hg : 0 < g) (ha : 0 < a)
    (hab : a < b) (hc : a^2 < b * Nat.totient b) :
    Nat.totient ((g*a)^2) * Nat.primeCounting ((g*a)^2) <
    Nat.totient ((g*b)^2) * Nat.primeCounting ((g*b)^2) := by
  have hb := ha.trans hab
  have hl : 2 ≤ g*b := by nlinarith
  have hpi : 0 < Nat.primeCounting ((g*b)^2) := by
    have h0 : 0 < Nat.primeCounting 2 := by decide
    exact h0.trans_le (Nat.monotone_primeCounting (by nlinarith))
  have hphi : (g*a) * (g*a).totient < (g*b) * (g*b).totient := by
    calc
      _ ≤ (g*a) * (a * g.totient) := Nat.mul_le_mul_left _ (totient_upper a g ha)
      _ = (g * g.totient) * a^2 := by ring
      _ < (g * g.totient) * (b * b.totient) :=
        Nat.mul_lt_mul_of_pos_left hc (Nat.mul_pos hg (Nat.totient_pos.mpr hg))
      _ = (g*b) * (g.totient * b.totient) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (totient_lower b g hg)
  change F (g*a) < F (g*b)
  rw [F_eq _ (Nat.mul_pos hg ha), F_eq _ (Nat.mul_pos hg hb)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.monotone_primeCounting
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left g hab.le) 2)))
    (Nat.mul_lt_mul_of_pos_right hphi hpi)

private def sieve : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let d := sieve n
    if Nat.gcd (n+1) d = 1 then (n+1)*d else d

private lemma sieve_spec (n : ℕ) :
    sieve n ∣ n.factorial ∧ ∀ p : ℕ, p.Prime → p ≤ n → p ∣ sieve n := by
  induction n with
  | zero => exact ⟨dvd_refl 1, fun p hp h => False.elim (hp.pos.not_ge h)⟩
  | succ n ih =>
    rw [sieve, Nat.factorial_succ]
    split
    · refine ⟨Nat.mul_dvd_mul_left _ ih.1, fun p hp h => ?_⟩
      rcases h.eq_or_lt with e | h
      · subst p; exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (ih.2 p hp (by omega)) _
    · rename_i hg
      refine ⟨dvd_mul_of_dvd_right ih.1 _, fun p hp h => ?_⟩
      rcases h.eq_or_lt with e | h
      · subst p
        by_contra hn
        exact hg ((hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one)
      · exact ih.2 p hp (by omega)

private lemma test_iff {m x : ℕ} (hm : 2 ≤ m) (hx : m < x) (hb : x ≤ m^2) :
    Nat.gcd x (sieve m) = 1 ↔ x.Prime := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := (Nat.minFac_sq_le_self (by omega) hn).trans hb
    have hr : x.minFac ≤ m := by nlinarith
    exact hp.ne_one ((hc.coprime_dvd_left (Nat.minFac_dvd x)).eq_one_of_dvd
      ((sieve_spec m).2 _ hp hr))
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr
      (fun h => hx.not_ge (hp.dvd_factorial.mp (h.trans (sieve_spec m).1)))

private def tally (D a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tally D a i + (if Nat.gcd (a+i) D = 1 then 1 else 0)

private lemma tally_spec {k m : ℕ} (hk : 2 ≤ k) (hkm : k+1 ≤ m) (hm : m ≤ k^2)
    (i : ℕ) (hi : i ≤ 2*k+1) :
    Nat.count Nat.Prime (k^2 + 1 + i) =
      Nat.count Nat.Prime (k^2 + 1) + tally (sieve m) (k^2 + 1) i := by
  induction i with
  | zero => simp [tally]
  | succ i ih =>
    have he : Nat.gcd (k^2+1+i) (sieve m) = 1 ↔ (k^2+1+i).Prime :=
      test_iff (by omega) (by omega) (by nlinarith [Nat.pow_le_pow_left hkm 2])
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), tally, if_congr he rfl rfl,
      Nat.add_assoc]

private def counts : ℕ := 0x33227331433305f32f7532e9732dbb32cdb32c0032b1432a333295e3287532796326ac325cf324f2324073230f32225321573207331f8731ea231dbc31cc631be631af731a0d31935318513177331698315b8314d6313fb3131d3123d311593107930f8b30eab30dda30cfb30c1e30b3e30a503097e308ad307ca306f33061b3054f3045e3037e302a1301bc300d72ffff2ff1f2fe3c2fd5a2fc7a2fb952fac02f9e42f8fb2f8322f7612f6762f5aa2f4c62f3dd2f3042f2242f1422f05b2ef8c2eeb92edcd2eced2ec1c2eb3c2ea6f2e98b2e8a42e7ce2e6fc2e6272e5522e4792e39b2e2c42e1ee2e1152e02e2df482de702dd8d2dcaf2dbdf2dafe2da292d9522d8772d79f2d6c62d5f82d51d2d44f2d3812d2982d1c52d0d82d0052cf3d2ce602cd842ccb52cbdc2cafd2ca252c94d2c8812c7a92c6ca2c5fa2c5282c4522c3842c2b22c1e62c10c2c0302bf592be802bda92bcd92bbfa2bb1c2ba5b2b9822b8b32b7e72b7152b6402b5712b4932b3b92b2ec2b2262b14c2b0842af9d2aedc2ae102ad2d2ac5e2ab832aab22a9e52a9102a84b2a7772a69b2a5ca2a4ef2a4212a3512a2802a1c22a0f12a02329f5229e7929db929cda29c1629b5129a85299ba298f129816297572968a295b0294dd294112934129271291ac290ec2902128f5728e7c28da328cd528c0128b3428a552897c288c1287f1287242865c28592284c4283f62832d2825228184280be2800027f3627e7b27da227cd227bfe27b3e27a7f279b7278ed2781b277522768f275cb274f42742e2736527299271e0271122704526f6d26e9e26de026d1726c4526b7a26ab5269e6269212685a26788266c6265ff265402646f263ad262e326219261502608225fb925f0225e3925d7225ca325be025b2225a5e2599d258dc258102575325681255bb254ea2542a2536e252af251ed251242506424fa724ee624e1724d4e24c8b24bd024b0824a4624975248b7247ee24723246592459f244d02440c2434024280241c1240f92403523f6f23eb723dfb23d4a23c8a23bce23b0a23a5323994238cb2381b2375423688235c823500234472338e232ca23200231392307f22fc922efe22e3e22d7722cad22bf122b3822a89229c72290e2284d22787226c2226102254b2248d223cb223112225f22198220cc2201321f5621e9521dd521d1521c5521b9721ad221a1a21971218b6217fc2173b2167a215af214f32144621389212d321212211562109d20fe920f2020e6920daa20ce720c3e20b8220ac720a0a2094d20894207db2072220665205a92050020457203a5202f3202302016c200a81fff41ff441fe8b1fdd31fd191fc6d1fbb51faf91fa4e1f99f1f8e51f82c1f7841f6c91f6121f56a1f4a91f3ea1f32f1f27c1f1c41f11a1f05d1efb91ef061ee481ed891ecdc1ec2b1eb641eab51e9fc1e9501e8a81e7eb1e7331e67c1e5cc1e5141e4691e3c11e3191e2601e1a51e0f51e02f1df841ded11de191dd6a1dcbf1dc0f1db661dab61d9f61d9381d88d1d7df1d7281d68d1d5ce1d52f1d47c1d3d21d3291d2771d1ca1d1121d0721cfb71cf0b1ce681cdb61ccf41cc491cb9f1caec1ca361c99c1c8ec1c83b1c7881c6df1c6441c5921c4f21c43b1c3951c2f01c2411c1951c0ec1c0331bf8c1bece1be1c1bd781bcd01bc1c1bb711bab71ba0e1b96b1b8bd1b8081b7541b6b51b6021b5621b4c21b40f1b3621b2b51b2121b15c1b0b11b00a1af611aeb11ae0e1ad681acbd1ac141ab601aaac1aa0a1a9571a8a51a8031a7621a6c31a6311a5801a4d51a42c1a38f1a2f11a24b1a1971a0e21a03519f9419ef019e4819da519d0519c5a19ba719b0219a64199bb1990f19873197ca1972219687195d51953519489193f319355192b41920e19160190bc1901f18f7c18edb18e4118d9d18cf518c4a18ba818b0218a64189c51892018882187e51873d18698185ff18556184bf1842618386182d9182351818f180f01805517fbe17f2517e7717dd617d3117c9017bee17b5017a9f17a0017968178d2178271777e176de17644175a71750217470173e617342172a3172061716d170d31703816f9616ef816e5316dae16d1c16c8116bf016b5e16ac016a231698d168f416853167b91671c16677165dd1653616492163f41635a162c7162291618c160f71604b15fa915f1115e6915dd715d3d15c9915c0515b6f15ad815a44159ae1591d15883157e61574b156ac156141557b154f615458153c01532f1529b151f215162150c01501f14f8914ef314e5d14dca14d2f14c8b14bec14b6314acb14a3c149a71490714874147e014746146b51461b14586144f614456143d014343142ae1421e1418a140fe1406913fd813f4913eb413e1913d9213d0213c6e13bd013b5113abd13a2a13991139031386d137d613749136b41361e13594134fb1345d133d31333a132a21321713180130ec1306812fd412f4512eb912e2a12d9e12d1012c8a12c0612b7012ae812a4e129bf12932128a7128131277f126f21266e125e412558124c91243c123b4123331229f1220d12182120fb1207311fe011f5611ecd11e4411dba11d2011c9011c0511b7811aea11a63119ea11963118c71182f1179f1171e116971161a1158c1150111476113e911367112d91124d111c911145110b51102510fa110f0d10e9010e0e10d7f10cf010c6310be210b5410ac610a43109b21092e108b11082a107a0107191069e10612105861050810484103fd10384102f81026c101f010167100db100500ffc70ff370febf0fe350fdb60fd340fcab0fc230fbb00fb200faa20fa280f9960f9180f8900f80a0f7830f6fd0f6810f5f80f5760f4f10f4720f3ec0f3690f2e60f26d0f1e90f16a0f0e60f0630efe00ef550eed90ee500edc80ed4d0ecd50ec4a0ebcc0eb4c0eac90ea4d0e9d60e9620e8e60e86e0e7ec0e7700e6e90e66a0e5ea0e56d0e4f00e46f0e3f30e3710e2ea0e26b0e1f80e17e0e1050e08a0e00c0df890df090de890de040dd830dd090dc910dc1e0db9e0db240daa10da2b0d9b10d9320d8b50d83c0d7c20d74a0d6c30d64a0d5d20d5560d4df0d45f0d3e40d3710d2fd0d27e0d2010d18d0d10a0d0950d01b0cfa40cf2d0ceb10ce3e0cdc40cd490cccf0cc520cbe00cb6a0caff0ca8e0ca120c9990c9210c8a70c8380c7c90c75b0c6e40c66f0c5fd0c5880c51a0c4970c41b0c3a60c3300c2c10c2450c1cd0c15d0c0e10c06e0bff90bf860bf140bea10be280bdb10bd3e0bcd40bc690bbe40bb6e0bafd0ba890ba0f0b9a00b92e0b8b70b8450b7d80b75c0b6e50b6720b6040b5970b5210b4b10b44e0b3cd0b3620b2ed0b2880b2150b1a90b1340b0c30b0510afe60af790af0d0ae9b0ae2c0adc30ad5d0ace00ac7b0ac0d0ab9e0ab2f0aac30aa5a0a9e30a9720a90a0a8950a8280a7ba0a7440a6cd0a66a0a5f60a5910a5230a4b90a4510a3e50a3700a3090a2ab0a2370a1c40a15a0a0f20a07c0a01209faa09f3e09ece09e5e09df109d9c09d3309cc409c5a09bf109b8109b2309aac09a3d099db0996b098fc0988d09826097c50974e096e50968a0962a095c10955c094f80948e0942d093cd09360092f30929509236091db0916b090fb090930902708fc608f6a08f0708e9708e2e08dbf08d5708ceb08c8908c2808bcb08b6408afa08a9b08a37089ce089660890b088a20883b087e20877908713086ae08645085ee085910852e084cc0847608415083b10834d082f5082930822e081c00815e080f5080950803e07fe007f7d07f1a07eba07e5d07dff07d9d07d4507ce507c7807c1e07bbb07b6307b0907ab907a5c079f50799607939078dc0787307825077cb0776807712076bd07656075f9075970753a074da0748307423073c4073680730e072b107255071fa071a807149070e8070920703506fd806f8206f2506ec906e7206e1006dbc06d5c06cff06cac06c5106bf906b9706b3506adc06a7d06a29069ca069700691a068c40686e06816067c50676c0670c066b20665106600065a406550064ff064af0645406402063ac0635e0630c062b30625e06201061ba0616506118060b80606c0601905fbb05f6505f1505ec205e7305e1b05dc005d7505d2905cd005c7c05c2a05bd705b7705b2405acf05a8005a27059d80598d0593d058ed058970584705801057a90575b0570a056bc056630561c055cc0557405527054d2054820542d053de053930533e052ef0529e0524c05205051b70517305120050d60508d0504404ffc04fa104f4d04f0004eb404e6a04e1904dce04d7c04d3504ce804c9e04c4a04bfb04bad04b6804b1f04ad504a8c04a44049fe049b20496004913048c3048750482b047df047940475304709046bc0467604631045e90459f045520450e044c70447b04437043ec043a50435b04317042c90428304244041f6041ad0415f0411b040d20408a040410400903fbe03f7203f2503ee803e9e03e5103e1603dcf03d8e03d4703cfd03cbc03c7103c2e03bf203bb303b6903b2a03aec03aaa03a6703a1d039e2039a00395b03917038d80389a0385403818037d5037940375403714036d2036880364703605035bc0357c0353f034fe034bb0347b0343c03402033c70338c0334903306032c503286032490320d031cf031850314503109030ca030910304e0301302fd802f9b02f6302f2002ede02ea002e6a02e2f02df202db502d7902d3a02d0202cc402c8702c4702c0a02bce02b9702b5a02b2102aeb02aa902a7302a3b02a04029c20298f029540291b028e2028af028710283a027fe027cf0278f0275d02726026ec026b30267f0264d02611025d50259f0256c02535024fa024c8024910245d0242c023f5023bb023810235102319022e0022a6022750224102209021d1021980216b0213a02104020d5020a20206f0203b0200601fd801fa701f7501f3f01f0e01ed301ea201e6d01e3f01e0e01de201daa01d7801d4b01d1a01ce701cb701c8401c5401c2601bf901bc401b9101b5f01b3001afe01ad501aa701a7f01a4f01a1c019ec019c30198e0195f019360190e018dd018b001883018580182a01803017d5017ab017820175001726016fa016cb016a00166f0164201614015eb015c2015920156b0154201515014ec014c60149a0146d0144701420013f2013c90139e013720134e01323012f9012d5012ad01287012630123d01213011ed011c7011a301180011540112c01100010d9010af0108c0106b010440101f00ff900fd400fb200f9200f6900f4400f1c00efa00ed300eb500e9300e6f00e4800e2900e0100ddf00db800d9400d6c00d4f00d3100d0a00ce600cca00ca900c8b00c6a00c4900c2300c0400be300bc200ba400b8700b6300b4300b2300b0200ae400ac500aa900a8e00a7000a4d00a2f00a14009f3009d3009b9009980097a009580093e0091e00906008e9008c8008af0088e008730085d008460082800809007f0007d4007b80079c007840076c00755007380071d00704006e6006cf006b300696006830066e006510063a006240060b005f3005da005bf005a70058f00578005650054d00538005230050e004fa004e4004cd004b8004a10048b00476004610044c00435004220040e003fa003e8003d6003c0003ab0039b0038a00376003630034f003420032b003190030b002f5002e3002d2002c1002b2002a30028e002810027000261002520024200234002250021400207001f7001e7001da001c9001bd001b2001a500199001890017a0016f0016500156001490013f00132001270011b0011200107000fb000f0000e4000db000d2000c8000bf000b5000ac000a20009a0009200089000810007a0007200069000630005c000550004e00048000420003d00036000300002c00027000220001e0001900016000120000f0000b000090000600004000020000000000

private def row (k : ℕ) : ℕ := (counts >>> (20*k)) % 1048576

private def wheel : ℕ := 0x1e384567301dd8d6d42a74716eb5fe332e618b557716bd4961a70f7dedd6501d8fdfdc0994dd6a8c2e167f88c7f6a3be3a9d56496ce37494f2b588e9b1ad6dc91acbdf5bf15fe6d09ca867dcf8dee8e15c075ade78a4514f8ad8c59577bdb99205c685767ac6243dc743554d2f4db72efe254e2e8b2c0bdfe03f5b1976e8de0f1df8de47b525281823496e5dc743ed17c3571e657bcad5af8d59e97e03437e2af4ae8c7b9eb2f2f98ec24f2a9ec4b30e5060984fb8dfcceb2e0562af6fc4f0d758173f4be648bf6f8bcee3f458c538a206b4de0300290c229a92f7ceb73b9715ab5e0ed6b6877ce28c55120eed563420bc7c044458af0761946e2503e5cd520d87ae3ef20fa36b684fc7601f93200b2e22162554cadff422a2a672936e3a9e8965bfd08043a4b09ab7b6faee

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1200000 in
private theorem wheel_spec : wheel = sieve 1700 := by decide +kernel

private def valid (k : ℕ) : Bool :=
  row (k+1) == row k + tally (if k < 42 then sieve (k+1) else wheel) (k^2+1) (2*k+1)

private def Band (P : ℕ → Bool) (l r : ℕ) : Prop :=
  ∀ x, l ≤ x → x < r → P x = true

private theorem Band.pack {P : ℕ → Bool} {l r : ℕ}
    (h : ∀ i : Fin (r-l), P (l+i.val) = true) : Band P l r := by
  intro x hx hy
  have hh := h ⟨x-l, by omega⟩
  change P (l+(x-l)) = true at hh
  rwa [Nat.add_sub_of_le hx] at hh

private theorem Band.join {P : ℕ → Bool} {l m r : ℕ}
    (ha : Band P l m) (hb : Band P m r) : Band P l r := by
  intro x hx hy
  rcases lt_or_ge x m with e | e
  · exact ha x hx e
  · exact hb x e hy

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_2 : Band valid 2 34 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_34 : Band valid 34 66 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_66 : Band valid 66 98 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_98 : Band valid 98 130 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_130 : Band valid 130 162 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_162 : Band valid 162 194 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_194 : Band valid 194 226 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_226 : Band valid 226 258 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_258 : Band valid 258 290 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_290 : Band valid 290 322 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_322 : Band valid 322 354 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_354 : Band valid 354 386 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_386 : Band valid 386 418 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_418 : Band valid 418 450 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_450 : Band valid 450 482 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_482 : Band valid 482 514 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_514 : Band valid 514 546 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_546 : Band valid 546 578 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_578 : Band valid 578 610 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_610 : Band valid 610 642 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_642 : Band valid 642 674 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_674 : Band valid 674 706 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_706 : Band valid 706 738 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_738 : Band valid 738 770 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_770 : Band valid 770 802 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_802 : Band valid 802 834 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_834 : Band valid 834 866 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_866 : Band valid 866 898 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_898 : Band valid 898 930 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_930 : Band valid 930 962 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_962 : Band valid 962 994 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_994 : Band valid 994 1026 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1026 : Band valid 1026 1058 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1058 : Band valid 1058 1090 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1090 : Band valid 1090 1122 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1122 : Band valid 1122 1154 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1154 : Band valid 1154 1186 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1186 : Band valid 1186 1218 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1218 : Band valid 1218 1250 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1250 : Band valid 1250 1282 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1282 : Band valid 1282 1314 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1314 : Band valid 1314 1346 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1346 : Band valid 1346 1378 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1378 : Band valid 1378 1410 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1410 : Band valid 1410 1442 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1442 : Band valid 1442 1474 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1474 : Band valid 1474 1506 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1506 : Band valid 1506 1538 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1538 : Band valid 1538 1570 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1570 : Band valid 1570 1602 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1602 : Band valid 1602 1634 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1634 : Band valid 1634 1666 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1666 : Band valid 1666 1698 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1698 : Band valid 1698 1700 :=
  Band.pack (by decide +kernel)

private theorem valid_all : Band valid 2 1700 :=
  (Band.join (Band.join (Band.join (Band.join (Band.join (Band.join valid_2 valid_34) (Band.join valid_66 valid_98)) (Band.join (Band.join valid_130 valid_162) (Band.join valid_194 valid_226))) (Band.join (Band.join (Band.join valid_258 valid_290) (Band.join valid_322 valid_354)) (Band.join (Band.join valid_386 valid_418) (Band.join valid_450 valid_482)))) (Band.join (Band.join (Band.join (Band.join valid_514 valid_546) (Band.join valid_578 valid_610)) (Band.join (Band.join valid_642 valid_674) (Band.join valid_706 valid_738))) (Band.join (Band.join (Band.join valid_770 valid_802) (Band.join valid_834 valid_866)) (Band.join (Band.join valid_898 valid_930) (Band.join valid_962 valid_994))))) (Band.join (Band.join (Band.join (Band.join (Band.join valid_1026 valid_1058) (Band.join valid_1090 valid_1122)) (Band.join (Band.join valid_1154 valid_1186) (Band.join valid_1218 valid_1250))) (Band.join (Band.join (Band.join valid_1282 valid_1314) (Band.join valid_1346 valid_1378)) (Band.join (Band.join valid_1410 valid_1442) (Band.join valid_1474 valid_1506)))) (Band.join (Band.join (Band.join valid_1538 valid_1570) (Band.join valid_1602 valid_1634)) (Band.join valid_1666 valid_1698))))

private theorem row_spec (k : ℕ) (hk : k ≤ 1700) : row k = Nat.primeCounting (k^2) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    by_cases hs : 2 ≤ k
    · have h := valid_all k hs hk
      rw [valid, beq_iff_eq, ih (by omega)] at h
      rw [h]
      change _ = Nat.count Nat.Prime ((k+1)^2+1)
      rw [show (k+1)^2+1 = k^2+1+(2*k+1) by ring]
      split
      · exact (tally_spec hs (le_refl (k+1)) (by nlinarith) _ le_rfl).symm
      · rename_i hn
        rw [wheel_spec]
        exact (tally_spec hs hk (by nlinarith [show 42 ≤ k by omega]) _ le_rfl).symm
    · interval_cases k <;> decide +kernel

private def phiPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private def phiDivisor (n : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldr (fun p v => if n % p = 0 then p else v) n

private theorem phiDivisor_eq (n : ℕ) (hn : 0 < n) (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hd : ∀ d ∈ ps, 2 ≤ d) (hm : n.minFac ∈ ps ∨ n.minFac = n) :
    phiDivisor n ps = n.minFac := by
  induction ps with
  | nil =>
    simp only [List.not_mem_nil, false_or] at hm
    exact hm.symm
  | cons d ps ih =>
    rw [List.pairwise_cons] at hs
    rw [List.mem_cons] at hm
    change (if n % d = 0 then d else phiDivisor n ps) = _
    split
    · rename_i h
      have hdvd := Nat.dvd_of_mod_eq_zero h
      refine le_antisymm ?_ (Nat.minFac_le_of_dvd (hd d List.mem_cons_self) hdvd)
      rcases hm with (e | hmem) | e
      · exact e.ge
      · exact (hs.1 _ hmem).le
      · rw [e]
        exact Nat.le_of_dvd hn hdvd
    · rename_i h
      have hne : n.minFac ≠ d := fun e => h (e ▸ Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
      exact ih hs.2 (fun p hp => hd p (List.mem_cons_of_mem _ hp)) (by tauto)

private theorem phiSmall : ∀ d : ℕ, d ≤ 80 → d.Prime → d ∈ phiPrimes := by
  decide +kernel

private def phiLoop : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n =>
    if n = 1 then 1 else
      let p := phiDivisor n phiPrimes
      let m := n / p
      (if m % p = 0 then p else p - 1) * phiLoop k m

private theorem phiLoop_eq (k n : ℕ) (hn : 0 < n) (hb : n ≤ 6400)
    (hk : n < 2 ^ k) : phiLoop k n = n.totient := by
  induction k generalizing n with
  | zero => simp at hk; omega
  | succ k ih =>
    rw [phiLoop]
    split
    · rename_i h
      rw [h, Nat.totient_one]
    · rename_i h
      have hp := Nat.minFac_prime h
      have hf : phiDivisor n phiPrimes = n.minFac := by
        apply phiDivisor_eq n hn phiPrimes (by decide +kernel) (by decide +kernel)
        by_cases hprime : n.Prime
        · exact Or.inr hprime.minFac_eq
        · left
          have hs := Nat.minFac_sq_le_self hn hprime
          exact phiSmall _ (by nlinarith) hp
      have hd := Nat.minFac_dvd n
      have hm : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      have hlt : n / n.minFac < 2 ^ k := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
        rw [pow_succ] at hk
        exact hk.trans_le (Nat.mul_le_mul_left _ hp.two_le)
      rw [hf]
      dsimp only
      rw [ih _ hm ((Nat.div_le_self _ _).trans hb) hlt]
      refine Eq.trans ?_ (congrArg Nat.totient (Nat.mul_div_cancel' hd))
      split
      · rename_i hdvd
        exact (Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hdvd)).symm
      · rename_i hndvd
        exact (Nat.totient_mul_of_prime_of_not_dvd hp
          (fun e => hndvd (Nat.mod_eq_zero_of_dvd e))).symm

def phi (n : ℕ) : ℕ := phiLoop 13 n

theorem phi_eq (n : ℕ) (hn : 0 < n) (hb : n ≤ 6400) : phi n = n.totient :=
  phiLoop_eq 13 n hn hb (lt_of_le_of_lt hb (by decide))

/- Each value v addresses a slot via its quotient and remainder modulo 521.
The offsets need no injectivity assumption. Lean checks the left inverse
identity at every positive index through 1700. -/
private def displacement : ℕ := 0x00100701e01000b00100b00200100100000200202000000202a00200d00900000002500900000000100900f00500000600600000700900f00403800400900802c00000200001000600700b02400100100c01c03902400000200204c00400100a00400000600000000000001600500000000d00200102802500600100400a00100400300202e00000900200c00102400100100201700400e00500102002300a00000801500100b00400000d00000004400400000800101500801500b00200802100202700600000703500000300a01b00200a00000001900000801600000300701c00100400400000001000002701000d00000000001a00600600401600100500100100200100000000c00100000800503400900401401000d00c00800100301600000300200500400200000600500300101200e00300100b00900000401100100500200e01600c00100100700300200100800400d00601301400000e00000b00600100100300c00400000400700700602d00200200700c00d00300300400500100000000100000300000002d00000400600400c00000500000000b00300600000300000500100000001201d00000800500100900201200800100101500300900200600000100100c00000102e00000000400100900000300800200b00001200400000000000000e00f00100000200100200001000d01000300000100b00103300000500200000c00600003001a00200800100700000100b01500000502600900200100100002900000300000501500300c02001c00a00000000201600000d00100700a00400003100100100200004c00600b00300300000501202900e00100200800100600200300700700100200200000302400600a00e00300100000200900400300600f00000000300f00200300900300a00005300300000600800000000c00100100200200d00300100901100300001b03200100300000000000800500000600301c01700501200c00100f00600800201100000100800000000000300001700600200800300f00000900000300000900400d00100e00300300600c000003000001005005003005000000002
private def slots : ℕ := 0x4ae4461d152f0000000002710006662893252ef39600028227c1223f75b10006680002bc23043213a12743134c4bd6915be49100003538a4cb5ea1992ce3cd0000001462b30000000a25ec1ca00048144e6583814f334f63065757c0004693a01b74756602ea33650e57846f28e22a00063b29865600046c4f25a90fe0000001e61532c65425200000566114d004622900051e5a64f12dc0003324115c70000002a74b70000000c70000b027f0000000003230003bf00004b34400005b5f85a85bd43016e4be46e4f013760232e4e24493384e919d2062db10b4b025c6252aa1eb45448b2e70ba45f4050002275aa0c90002e62281694955f330f0006160474740000000001a54ec5a72730001634c900005a39b1330920001b267514017251651a5e055054e33a2f726d3731a237c3655960000000002885e86340002c30000004640006a358f00000000037243900062c2490005c60005440000000000003b218b00048300045907900000049400064d1be6172381280002da4e000049229a2e300043528141d42266b30516727e1581422cd26f2500733ef45d4f74e14de57765b1f50005bf3474d330a06900007566440a6083e80002235b856f1cb41f6631c30b903e60667c3ac60405018423f4015792364662f153d17d5724791f60002a90003620004a50865f942621224d0001ba12651c21c64f5370004d82191a84710670005000aa0c02635dc0000002952df4294f93cb2a13d638b00000042837a0001d200038417b1ac07d0371161bb5945e43c224766e1e768220c00039f24129f00061c5a30593352f54781e80950395113ad2a81ce2cb6951d51654c01456130710760001625b262865f3b70ec2035f61c05b300053923d1af6780000005972fa04c64900053b59944549300009467a4620000002c149f5b400036c1863e32765040ae5ac3805671b51ab3c90a111931442e10315f4a03a710d0db4650006795130001110000004074483de0005fc20b14f3a522b5ee00030d00018700025734b0000003d050f62f4505ab4e30001000000005d439e0005de69b3c100000046826700066a29400040b55b2440ea0000000000000003f00000005860000001855c140e5c30892c700008e3280002450006230003ba0003022bd0000001700e30bc06c60c6365f51c718d5b52990f70d662e2931613a83ff35431a68e6395d363c18062638e05c3313ec0a451b1db52819021d1ea24634a61e16c49755e3954fb4473600000f936b3453c33210001171aa0000681d43202133744f85d912500052d1b12310000c614959b3d900025f5ef4ad00025e59d6503940000003916433f30004ea00049d0004fa0ff26b54527b68936f00000015b6760a64f618816d0003610000be2790f345c0454523fb0005fd4cf44100000035f0005690b50d463f3f50006a100047011400032c2903b504a1e469a2b408704200005f00020d0fa0000c20003a95e70003c65243fd56021735a29748e2e13dc4b42685da1742a603a1a140f2fe0dd24c2d628c57e5ce51f3773e44eb18a0005ff2a263239266158a0000001c82050000000004bc12359215d1520cf03d6921cd63830e1890003c80001f206b3a65800002fb33b0e52d90780000005c436d26531c3665b02de07c17503128a2be00019563332431f0000002422eb3c40001644c400022d4d70000004fc0002590006480d35fe2cf09c00056340834d0cd33c00015e4b117e06600000000000052300002f0fc0000000000000005224094180a81760000000000000006010f60003e638c2874ce0545db6776051f422f3511b661b09e61f5460000000005a52c569908b0985660000003f82d14bf00000021063119106d00030300043f3eb0770820b70000c86723260006371a054065e2b80000001fb0000001c60000001fd0000002d22d01d72fd0000000005fb5f042439863d0005eb0000002b000033456425528604100006e5f20001c252a5e353552e60a5fa14364e5ba27753226660e3a115a6270000800000000c55b73bd21b00032f00000034100000013d25600068d1345072000001355b956e0d055f17708f61519b0000ed0b641025832242a6930002751446804e52e55df4d462b0331bc3894dc3b434e0de58d6851c10c300031960324007200000000046300000022e0e00002324a80003850000000380fb4881e93cc3be0f44da2c44a65e61c517c12d4db52619406a1301f16836194fd3300004c50000000006961c93991df3434c20000000000001fc2d41155d26350cc00000000000000048f0005085c000030b0001d94530a70da2080b200052764143b5701f960019747f14c6550bd48025319300000041462029626a6540005513643da6670003673003041d80001ed56d2ff5e930858c29b54a05209128d10600035800000062d00065c0000006421291d00005334826093705ad2c223433e40c5c512a0000002d71045d840d3114e64e81b30d713c17a14d02b3bb5d636a0005e500060b00003b5a10003d100025a42050b5565cc41200000000000000060735e00000000000008a5064c154c0000f20000005cb0004154ca0003d71b90000853f21100611bf2f000061d3aa0e71a953e40213b63a4a700042f1500000001f303467e00018f00045a50d0000f11d643762a03c0ac1c42f900059f0004440002d30002e00af00052c00019f5a451d4cd0b121a54365148753f31364b3e769f38730708d29e46b24333d1ec61200068f0000004163d300040656800000040329c5c21325764430002ab1960f847e5af54f44d2f83b80002a050900021849621f2e847a42b64010a0b350a0004840eb00049800017857541b5880001071bd00022525238f19e6293b000005502900012b0002202ae4a13494380000000000a93403795831790000c10000000003bc13f0000002740000000430991e500000000058b00004f5584134850362b911c3532852610004b920927d35d5d159a5611ee5362f358757a0005573fe0003ee42d2f225169d22c4890004b62af00056b00044c00000021443a38844247d0dc1e21a330916a30141a0004a91dd3db12f3df00034241e38d3171fe60f66c34655c2165d53150d86945470ee35269c0e24252cc58e26e3290320831413694e44bb00020f5bc10f41912153a00039c15649c16b2f400021169843c69725b1dc40007e0000d229d28f0003fa10251409b2265595210000000000bf6141ae3e52ca21e31e00004e00000055500000048c5310d55190d942102e57d0644aa5030004b202d0003903fc13848d11f2723f42335053e14a30f54b82ee6a461047c54d42c0003c01680004a25385710002ed0000000005305851810a500024b1550003a346d11b5f700000033f5ca17f11d6810000bb3680974d528b3636842a52c800000000045b52b4400000000003d40005bb0250531590002e90630000000000001090620005020001cf00053c46106f67f0001ef4ff32d5ed0005540004a44d10002371b400037b0003560df00018205d09d3ab2d867150c2843752ad2b700065a00009a03056a0490510000001b002c0002625015a244a0004364900001ff2dd1126452a408426056265900000065d1600003f92043b62213ed5f42910000000000004335410ce00000032b00020a0000006700003ce52956500000000051552535551031b0002830005ae0000003d80001de02700000000045600000000017300012c1181200006730003e20003936a22fc2c966f5534ee37d44b04411e0004ac35c0e600029269e0000005e11242e43b94cc20e26c09f0004f46693974d255d0ca14b3dd64a07f00046700037e0d10000b44af00000000057b08147b0000004df0a002800000030c64c0002010000000000000004772350cb0000000004b54c60001082d55913820965820b865313968712e5dd2540233394d92b505e59e17155a07b1476a04275a04b364700000054b01f42337f14a04d0260ab0001b80e800055218e1056652bf1663101513ae46a2242643a23b31a431d2f64e70001360000c43af45743d3b100063e02a4f51483164762225735c91a607a1cc61a5740e145e59c1a70001ad40458100024e2b14c73712692ec6213336866222e24dd59358402101d19a5903485340000005cf0220934863830003ca0003c756c4513d24fe15449a66200024a0005d00570f03f12b215c67d00039a36e1e045810c67435021503f6883180204603122074c84c35c823a02414e0000003270004d66520001925f10001571f800039d3865b625d4ed00020216f0e900044f5cd37600013e3cf0000000a30e44ab0001f011a0883a41fa27a00000000058928049b01b06064600009045500000000043e00024819c01900000010e0003e90003f668a2bb2390006440ef00059824f0170000fd4ba04847300051201c3592b667b1011da3065d72ac59501657f23c19813101a1831e101e4990112c048a32a37860d68c5490742700ad2782a33d501823e1e300549e00601318c66d11323b3e001506533762408c43407000e00900d01441c1d33ea0400583576904ef00461868b5180122ba00f4723c551701000b35b1f700a0075e241700c548002001008003

private def recover (v : ℕ) : ℕ :=
  let d := (displacement >>> (12 * (v % 521))) % 4096
  (slots >>> (12 * ((v / 521 + d) % 2203))) % 4096

private def val (n : ℕ) : ℕ := n * phi n * row n

private def good (n : ℕ) : Bool :=
  (recover (val n) == n) && (decide (1200 < n) || decide (val n ≤ 154590285704))

private def above (n : ℕ) : Bool :=
  decide (738720 ≤ n * phi n)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1 : Band good 1 201 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_201 : Band good 201 401 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_401 : Band good 401 601 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_601 : Band good 601 801 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_801 : Band good 801 1001 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1001 : Band good 1001 1201 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1201 : Band good 1201 1401 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1401 : Band good 1401 1601 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1601 : Band good 1601 1701 :=
  Band.pack (by decide +kernel)

private theorem good_all : Band good 1 1701 :=
  (Band.join (Band.join (Band.join (Band.join good_1 good_201) (Band.join good_401 good_601)) (Band.join (Band.join good_801 good_1001) (Band.join good_1201 good_1401))) good_1601)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_1701 : Band above 1701 1941 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_1941 : Band above 1941 2181 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_2181 : Band above 2181 2421 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_2421 : Band above 2421 2661 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_2661 : Band above 2661 2901 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_2901 : Band above 2901 3141 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_3141 : Band above 3141 3381 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_3381 : Band above 3381 3621 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_3621 : Band above 3621 3861 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_3861 : Band above 3861 4101 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_4101 : Band above 4101 4341 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_4341 : Band above 4341 4581 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_4581 : Band above 4581 4821 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_4821 : Band above 4821 5061 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_5061 : Band above 5061 5200 :=
  Band.pack (by decide +kernel)

private theorem above_all : Band above 1701 5200 :=
  (Band.join (Band.join (Band.join (Band.join above_1701 above_1941) (Band.join above_2181 above_2421)) (Band.join (Band.join above_2661 above_2901) (Band.join above_3141 above_3381))) (Band.join (Band.join (Band.join above_3621 above_3861) (Band.join above_4101 above_4341)) (Band.join (Band.join above_4581 above_4821) above_5061)))

private theorem val_eq (n : ℕ) (hn : 0 < n) (hb : n ≤ 1700) : val n = F n := by
  rw [F_eq n hn, val, phi_eq n hn (by omega), row_spec n hb]

theorem tail_height (n : ℕ) (hn : 1700 < n) : 738720 ≤ n * n.totient := by
  by_cases h : n < 5200
  · have hh := above_all n hn h
    rwa [above, decide_eq_true_eq, phi_eq n (by omega) (by omega)] at hh
  have ht : 143 ≤ n.totient := by
    by_contra! hm
    have he := height n
    have hu := Nat.pow_le_pow_left (show n.totient ≤ 142 by omega) 3
    have hv := Nat.pow_le_pow_left (show 5200 ≤ n by omega) 2
    omega
  exact le_trans (by decide : 738720 ≤ 5200 * 143) (Nat.mul_le_mul (by omega) ht)

private theorem large (n : ℕ) (hn : 1700 < n) : 154590285704 < F n := by
  have hp : 209447 ≤ Nat.primeCounting (n^2) := by
    have he : Nat.primeCounting (1700^2) = 209447 := by
      rw [← row_spec _ le_rfl]
      decide +kernel
    rw [← he]
    exact Nat.monotone_primeCounting (Nat.pow_le_pow_left hn.le 2)
  rw [F_eq n (by omega)]
  exact lt_of_lt_of_le (by decide : 154590285704 < 738720 * 209447)
    (Nat.mul_le_mul (tail_height n hn) hp)

/-- The certified interval is separated from every positive index. -/
theorem separate (m n : ℕ) (hm : 0 < m) (hm' : m ≤ 1200) (hn : 0 < n)
    (h : Nat.totient (m ^ 2) * Nat.primeCounting (m ^ 2) =
      Nat.totient (n ^ 2) * Nat.primeCounting (n ^ 2)) : m = n := by
  change F m = F n at h
  have ha := good_all m hm (by omega)
  simp only [good, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    val_eq m hm (by omega)] at ha
  have hn' : n ≤ 1700 := by
    by_contra! ht
    have hh := large n ht
    omega
  have hb := good_all n hn (by omega)
  simp only [good, Bool.and_eq_true, beq_iff_eq, val_eq n hn hn'] at hb
  exact ha.1.symm.trans ((congrArg recover h).trans hb.1)

/-- After cancellation the larger index b in a hypothetical collision
    lies in an explicit finite interval depending only on a. -/
theorem collision_window (g a b : ℕ) (hg : 0 < g) (ha : 0 < a) (hab : a < b)
    (h : Nat.totient ((g*a)^2) * Nat.primeCounting ((g*a)^2) =
      Nat.totient ((g*b)^2) * Nat.primeCounting ((g*b)^2)) :
    1200 < g*a ∧ b * b.totient ≤ a^2 ∧ 2*b^5 ≤ 9*a^6 := by
  have hc : b * b.totient ≤ a^2 :=
    le_of_not_gt (fun e => (scaled_separation g a b hg ha hab e).ne h)
  have hs : 1200 < g*a := by
    by_contra! hx
    exact (Nat.mul_lt_mul_of_pos_left hab hg).ne
      (separate _ _ (Nat.mul_pos hg ha) hx (Nat.mul_pos hg (ha.trans hab)) h)
  refine ⟨hs, hc, ?_⟩
  calc
    _ = b^3 * (2*b^2) := by ring
    _ ≤ b^3 * (9*b.totient^3) := Nat.mul_le_mul_left _ (height b)
    _ = 9 * (b*b.totient)^3 := by ring
    _ ≤ 9 * (a^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
    _ = _ := by ring

end OMA.Gap

theorem OMA.solution : OMA.R_oeis_a263319_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro m n _ hm hpos hn h
  exact OMA.Gap.separate m n hpos hm hn h
