import OMAReductions.R_oeis_a263319_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a263319.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @BAIPIAOKER
/-!
# A joint inverse for two prime-counting products

Write A(n) = φ(n) π(n²) and B(n) = φ(n) π(n(n-1)).
For positive m,n with min(m,n) ≤ 1200, both products distinguish the
indices within their own sequence. There are only four coincidences
across the sequences, including A(1) = B(1) = 0.

The two counts for k+1 split the interval (k²,(k+1)²] into consecutive
pieces of lengths k and k+1. Both use the same primorial. The shared
inverse assigns code 2n to B(n) and 2n+1 to A(n), giving priority to
the former at the four coincidences. The kernel checks all the codes.

The uniform inequality 2n⁵ ≤ 243φ(n)⁶ is sharp at n = 6. It bounds the
tail beyond 4300, and restricts equalities after cancelling any common
factor of the indices. The intermediate range needs only totients.

The cutoff and inverse build on @ordinarybob's first prefix proof,
@huurou's proof of 300 < m ≤ 600 (PR #405131), and @BAIPIAOKER's
square-interval and small-totient calculations for clause (iii).
The public bounded scan by @ilpoli (desk #1997062) tested the individual
claims numerically. Here the second index is unbounded.
Source https://oeis.org/A263319
-/

namespace OMA.Paired

def A (n : ℕ) := n.totient * Nat.primeCounting (n^2)
def B (n : ℕ) := n.totient * Nat.primeCounting (n*(n-1))

private def weight (n : ℕ) : ℕ :=
  (if 2 ∣ n then 32 else 1) * (if 3 ∣ n then 243 else 64)

private lemma weight_mul {a b : ℕ} (hc : a.Coprime b) :
    weight a * weight b = 64 * weight (a*b) := by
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

/-- The exceptional local factors in n⁵/φ(n)⁶ are 32 at 2 and 243/64 at 3.
    Having a higher power in the index can only reduce either factor. -/
theorem weighted_totient (n : ℕ) :
    64 * n ^5 ≤ weight n * n.totient ^6 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => norm_num [weight]
    | succ k =>
      have base : 64*p^5 ≤ weight (p^(k+1)) * (p-1)^6 := by
        have hd : p ∣ p ^ (k+1) := dvd_pow_self _ (by omega)
        rcases eq_or_ne p 2 with rfl | hn
        · have := show 64 ≤ (if 3 ∣ 2^(k+1) then 243 else 64 : ℕ) by split <;> decide
          unfold weight
          rw [if_pos hd]
          omega
        rcases eq_or_ne p 3 with rfl | ht
        · unfold weight
          rw [if_pos hd]
          split <;> decide
        have hp4 : 5 ≤ p := by
          have h4 : p ≠ 4 := by intro e; subst p; exact (by decide : ¬ Nat.Prime 4) hp
          have := hp.two_le
          omega
        have hpow : p^5 ≤ (p-1)^6 := by
          have he : p = (p-5)+5 := by omega
          have he' : p-1 = p-5+4 := by omega
          rw [he', he]
          simp only [Nat.add_sub_cancel]
          nlinarith [Nat.zero_le ((p-5)^3), Nat.zero_le ((p-5)^4), Nat.zero_le ((p-5)^5),
            Nat.zero_le ((p-5)^6)]
        apply (Nat.mul_le_mul_left 64 hpow).trans
        exact Nat.mul_le_mul_right _ (by unfold weight; split <;> split <;> decide)
      rw [Nat.totient_prime_pow_succ hp, pow_succ p k, mul_pow, mul_pow]
      have hpos : 0 < p^k := pow_pos hp.pos _
      calc
        _ = (64*p^5) * (p^k)^5 := by ring
        _ ≤ (weight (p^(k+1)) * (p-1)^6) * (p^k)^6 :=
          Nat.mul_le_mul base (Nat.pow_le_pow_right hpos (by decide))
        _ = _ := by rw [pow_succ p k]; ring
  | coprime a b _ _ hab ha hb =>
    have h := Nat.mul_le_mul ha hb
    rw [mul_mul_mul_comm 64, mul_mul_mul_comm (weight a), weight_mul hab,
      ← mul_pow, ← mul_pow, ← Nat.totient_mul hab] at h
    rw [mul_assoc, mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)

theorem height (n : ℕ) : 2 * n^5 ≤ 243 * n.totient^6 := by
  have h := (weighted_totient n).trans
    (Nat.mul_le_mul_right _ (by unfold weight; split <;> split <;> decide : weight n ≤ 7776))
  omega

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

private lemma tally_spec {k m x : ℕ} (hk : 2 ≤ k) (hkm : k+1 ≤ m)
    (hm : m ≤ k^2) (hx : k^2 ≤ x) (i : ℕ) (hi : x+i ≤ (k+1)^2) :
    Nat.count Nat.Prime (x + 1 + i) =
      Nat.count Nat.Prime (x + 1) + tally (sieve m) (x + 1) i := by
  induction i with
  | zero => simp [tally]
  | succ i ih =>
    have he : Nat.gcd (x+1+i) (sieve m) = 1 ↔ (x+1+i).Prime :=
      test_iff (by omega) (by omega)
        (le_trans (by omega : x + 1 + i ≤ (k+1)^2) (Nat.pow_le_pow_left hkm 2))
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), tally, if_congr he rfl rfl,
      Nat.add_assoc]

private def counts : ℕ := 0x41f4541ec841e4541dbb41d3641cc441c4441bca41b5141ac941a48419c741944418c041842417ba41744416c941648415ca41547414d141463413eb41369412ed41268411e041152410da4106040fe840f6940ef240e7140dea40d7440cee40c6540be540b5640ad540a55409d04094e408ce40853407c940757406d04065e405da4055d404de40458403d64034a402d14024b401ce4014f400d1400553ffe33ff5c3fed03fe493fdd03fd463fcc63fc493fbca3fb4a3fac33fa533f9d63f9493f8cb3f84f3f7e03f76c3f6f53f6783f6003f57c3f5033f4893f4123f3943f3133f28f3f2153f1983f1123f0883f0083ef8f3ef0a3ee8f3ee053ed8a3ed043ec783ebf83eb7b3eaf73ea7b3e9f63e9733e8f53e8853e8063e7873e7043e6863e6043e58a3e5123e4943e41e3e3aa3e32d3e2b03e22a3e1a53e1243e0b13e02c3dfb63df333deb53de383ddc33dd493dcc43dc493dbd13db563dae63da6f3d9eb3d9693d8e73d8733d7f33d7873d70f3d69d3d6193d5a23d5313d4b93d42f3d3b13d3353d2c73d2453d1ba3d1483d0cc3d05a3cfe53cf653cee43ce643cdf23cd753ccfd3cc8e3cc163cb9c3cb2a3cab93ca363c9c13c94b3c8ca3c84e3c7d93c7643c6ed3c6763c5fe3c57d3c50b3c4983c40c3c39b3c3203c29c3c21f3c1a13c1253c09a3c0293bfa33bf2e3beb53be343bdb43bd3c3bcc53bc4a3bbcc3bb5a3bae03ba603b9dd3b95d3b8e53b86d3b7e83b76b3b6f93b6763b5f53b5793b50c3b48c3b4103b3923b3163b29a3b2223b1ae3b1263b0ac3b0383afc23af413aec53ae3b3adb53ad4a3acce3ac643abf33ab7c3ab063aa963aa193a99d3a9293a8b63a8383a7b43a7373a6be3a64b3a5d73a5613a4e83a4703a3f33a3793a2f63a2853a20f3a1963a11f3a0a83a02739fa939f3739eb339e3439dc139d5639ce539c6639bef39b8539b0839a8739a0d399933991c398aa39831397bb3973a396bd39644395d13955d394e039463393ec3937a392f439279392023918c39119390a33902838fb238f3738ebf38e4c38de038d6738ce538c6238bed38b7138aff38a7e38a0b389943891a388a238830387b838737386c138648385d138552384d038467383ec3836d382e838271381f73817f38105380903801037f9737f2337ea237e2537db937d4237ccb37c5d37bdf37b5e37aef37a7c379f23797237909378963782e377ab37739376ba3763e375c63754b374d937463373ee3737f37302372963721f371a937136370b83703e36fcc36f5f36ee536e6e36dfe36d7b36cff36c8936c1b36ba436b2836ab536a39369c03693d368df36871367fa3678f367143669d366203659c36528364b636449363c936356362e036265361e43616c360f0360733600235f9235f2b35eae35e3b35dc235d5535ce235c6835bfd35b8635b1635aa435a2e359b13593b358cf35857357ef35777357053569635623355a635531354c73544f353da35369352fe3528e352173519c3512d350b23504534fcf34f5534ee134e6d34df334d7c34d0a34c9034c2734bb634b4834acb34a53349db34962348ef348823480d3479a34731346b834641345cb34558344db34461343f03438434318342af34235341c034144340dd3406733ff533f8e33f2433ead33e2d33db733d4c33ce033c6433bf433b8a33b1233aa133a33339b73393f338cf3385f337ef337823370c3369533624335ad33541334ce3344f333e83337c333083329b33227331b633143330d03305f32fec32f7532f0b32e9732e3032dbb32d4b32cdb32c7632c0032b8832b1432aa332a33329c93295e328ee3287532809327963271e326ac32649325cf3255d324f23248032407323903230f3229c32225321bc32157320e83207331ffc31f8731f1331ea231e3931dbc31d4131cc631c5331be631b7331af731a8931a0d3199631935318bf31851317dd317733170b3169831621315b831542314d631464313fb313893131d312a13123d311cc31159310ed3107930ffe30f8b30f2230eab30e4230dda30d6130cfb30c8b30c1e30bb030b3e30acc30a50309e73097e30917308ad30836307ca30763306f3306913061b305b63054f304d03045e303ed3037e3030e302a13022d301bc30141300d73006f2ffff2ff8e2ff1f2feaf2fe3c2fdd22fd5a2fceb2fc7a2fc062fb952fb2b2fac02fa4a2f9e42f9692f8fb2f8902f8322f7cd2f7612f6f62f6762f6122f5aa2f5392f4c62f4512f3dd2f3772f3042f2982f2242f1b12f1422f0d52f05b2eff12ef8c2ef1d2eeb92ee492edcd2ed552eced2ec852ec1c2ebaa2eb3c2ead42ea6f2e9ff2e98b2e9182e8a42e83e2e7ce2e7652e6fc2e6912e6272e5c02e5522e4e72e4792e4042e39b2e3362e2c42e25d2e1ee2e1852e1152e09c2e02e2dfbe2df482ded32de702ddfe2dd8d2dd212dcaf2dc4c2dbdf2db6e2dafe2da922da292d9c42d9522d8dd2d8772d8082d79f2d7372d6c62d65d2d5f82d5902d51d2d4b82d44f2d3eb2d3812d30a2d2982d2312d1c52d1482d0d82d0702d0052cf9e2cf3d2ced02ce602cdf02cd842cd1c2ccb52cc412cbdc2cb692cafd2ca972ca252c9be2c94d2c8eb2c8812c8202c7a92c7352c6ca2c6642c5fa2c58e2c5282c4ba2c4522c3ee2c3842c3162c2b22c24a2c1e62c1702c10c2c09f2c0302bfc32bf592bef72be802be102bda92bd3c2bcd92bc682bbfa2bb982bb1c2bab82ba5b2b9f02b9822b91d2b8b32b8522b7e72b77e2b7152b6b22b6402b5d32b5712b5022b4932b4232b3b92b34e2b2ec2b2882b2262b1bc2b14c2b0ec2b0842b0102af9d2af3e2aedc2ae772ae102ad9d2ad2d2acbb2ac5e2abf32ab832ab152aab22aa462a9e52a9852a9102a8b32a84b2a7dd2a7772a7042a69b2a62f2a5ca2a5592a4ef2a48b2a4212a3bb2a3512a2ee2a2802a2262a1c22a15e2a0f12a0852a02329fbd29f5229ee429e7929e1c29db929d4929cda29c7d29c1629bb129b5129ae329a8529a1e299ba29960298f12988929816297b329757296f02968a29617295b02953d294dd2947729411293ab29341292db2927129209291ac2914d290ec2908a2902128fc328f5728ef028e7c28e1028da328d3928cd528c6428c0128b9b28b3428ac228a55289e82897c28919288c12885b287f12878d28724286bd2865c285f72859228536284c42845b283f6283932832d282c128252281ea281842811b280be2805e2800027f9727f3627ede27e7b27e0427da227d3427cd227c6727bfe27b9c27b3e27ae827a7f27a1b279b72794e278ed278852781b277b827752276ec2768f2762c275cb27564274f4274982742e273c627365272f6272992723c271e02717927112270b22704526fd626f6d26f0826e9e26e3526de026d7926d1726cb826c4526bde26b7a26b1826ab526a47269e62698a26921268c32685a267f02678826728266c626663265ff265a526540264d72646f26408263ad26348262e32628126219261b126150260e7260822601e25fb925f5c25f0225e9b25e3925dda25d7225d0a25ca325c4325be025b8525b2225ab625a5e259fa2599d25942258dc2587525810257af25753256e02568125624255bb25556254ea2548f2542a253cd2536e2530b252af2524e251ed2519025124250d0250642500824fa724f4824ee624e6e24e1724db524d4e24ce824c8b24c2f24bd024b6624b0824aa624a46249e12497524911248b724853247ee2478624723246bd24659245ff2459f24539244d0244692440c243a424340242de242802421d241c124160240f9240992403523fd023f6f23f0f23eb723e5523dfb23d9f23d4a23ceb23c8a23c3023bce23b6923b0a23aa623a53239f5239942392a238cb238702381b237b723754236eb2368823629235c82355e23500234a123447233e52338e2332e232ca23269232002319623139230d62307f2301f22fc922f6422efe22ea122e3e22ddf22d7722d1622cad22c5522bf122b9822b3822adf22a8922a25229c72296a2290e228ab2284d227e32278722726226c22266d22610225ac2254b224ee2248d2242e223cb2237322311222b32225f221ff2219822130220cc220732201321fb421f5621efd21e9521e2d21dd521d6521d1521cb421c5521bf621b9721b3221ad221a7921a1a219c3219712191c218b62185e217fc2179a2173b216dc2167a21615215af21557214f32149c21446213ee213892132f212d32127921212211b521156210f22109d2104020fe920f8820f2020ec120e6920e0720daa20d4a20ce720c9320c3e20bdb20b8220b2920ac720a6e20a0a209aa2094d208ef208942082e207db2077d20722206c3206652060e205a92054f20500204ae2045720401203a52034c202f32028d20230201c82016c20107200a8200521fff41ffa21ff441fedf1fe8b1fe281fdd31fd7d1fd191fcc41fc6d1fc171fbb51fb5a1faf91faad1fa4e1f9f41f99f1f9431f8e51f88a1f82c1f7da1f7841f7271f6c91f66e1f6121f5b71f56a1f5091f4a91f44b1f3ea1f38e1f32f1f2d81f27c1f2201f1c41f1741f11a1f0bf1f05d1f00f1efb91ef631ef061eea21ee481eded1ed891ed301ecdc1ec851ec2b1ebcf1eb641eb021eab51ea5c1e9fc1e9a81e9501e9001e8a81e8441e7eb1e7851e7331e6d61e67c1e62a1e5cc1e5721e5141e4b61e4691e40c1e3c11e3751e3191e2bd1e2601e1fc1e1a51e1521e0f51e0911e02f1dfdb1df841df2e1ded11de781de191ddc81dd6a1dd0c1dcbf1dc711dc0f1dbbb1db661db0c1dab61da5b1d9f61d9941d9381d8e91d88d1d83b1d7df1d7831d7281d6dc1d68d1d62b1d5ce1d5801d52f1d4d21d47c1d42b1d3d21d3751d3291d2cf1d2771d21f1d1ca1d16e1d1121d0bc1d0721d0181cfb71cf621cf0b1cebe1ce681ce081cdb61cd561ccf41cca91cc491cbfb1cb9f1cb4a1caec1ca971ca361c9e51c99c1c9421c8ec1c8981c83b1c7e61c7881c7341c6df1c6921c6441c5e81c5921c5471c4f21c4941c43b1c3e81c3951c3431c2f01c2971c2411c1f11c1951c1421c0ec1c0931c0331bfe51bf8c1bf251bece1be761be1c1bdca1bd781bd281bcd01bc7c1bc1c1bbc61bb711bb151bab71ba671ba0e1b9c61b96b1b9101b8bd1b8681b8081b7b01b7541b7061b6b51b65e1b6021b5b61b5621b5171b4c21b4681b40f1b3bf1b3621b3071b2b51b2651b2121b1bf1b15c1b1081b0b11b0611b00a1afb71af611af0a1aeb11ae631ae0e1adba1ad681ad101acbd1ac691ac141abb51ab601ab0a1aaac1aa561aa0a1a9b51a9571a8fe1a8a51a8571a8031a7ae1a7621a70c1a6c31a6721a6311a5d81a5801a5271a4d51a4851a42c1a3e41a38f1a33b1a2f11a2a01a24b1a1f21a1971a1351a0e21a0861a03519feb19f9419f4219ef019ea119e4819df419da519d5e19d0519caf19c5a19bf919ba719b5419b0219ab019a6419a0d199bb199641990f198c8198731981a197ca1977519722196d41968719631195d51958419535194e71948919445193f3193a51935519305192b4192601920e191b51916019110190bc190661901f18fcf18f7c18f2818edb18e8818e4118de818d9d18d5018cf518c9418c4a18bfd18ba818b5318b0218ab518a6418a17189c51897118920188d1188821882f187e51878a1873d186eb186981864b185ff185ab185561850a184bf1847118426183d7183861832b182d91828118235181e81818f18144180f0180a1180551800217fbe17f7417f2517ecf17e7717e2717dd617d8717d3117cd717c9017c3a17bee17b9e17b5017af817a9f17a5917a00179b1179681791d178d21787917827177d81777e17732176de1769617644175f6175a71755617502174bf174701742b173e61738b17342172f2172a31725917206171bd1716d1711e170d31708f1703816fed16f9616f4d16ef816ea916e5316e0216dae16d6216d1c16cd216c8116c3f16bf016ba816b5e16b0f16ac016a7316a23169dc1698d1693f168f4168a31685316807167b9167611671c166c91667716625165dd1658816536164e51649216444163f4163a21635a1630e162c71627716229161db1618c16145160f7160a61604b15ff515fa915f6215f1115ebe15e6915e1f15dd715d8915d3d15ceb15c9915c5415c0515bb915b6f15b2515ad815a9415a44159fc159ae159671591d158d31588315832157e6157931574b156fd156ac1565d15614155c91557b15537154f61549a1545815413153c0153781532f152e31529b15247151f2151a81516215107150c0150751501f14fd514f8914f3914ef314e9d14e5d14e1414dca14d7e14d2f14cdb14c8b14c3914bec14baf14b6314b1a14acb14a8714a3c149f7149a71495e14907148bb1487414831147e01478d14746146ff146b5146691461b145cf145861453c144f6144ac144561441b143d01438914343142f1142ae1425e1421e141d01418a14144140fe140b6140691402313fd813f9513f4913ef513eb413e6713e1913dd613d9213d4a13d0213cb613c6e13c1d13bd013b9113b5113b0213abd13a7313a2a139de139911394c13903138ba1386d1381e137d61379013749136fc136b4136721361e135d81359413549134fb134ad1345d13412133d31338c1333a132ed132a21326113217131c5131801313a130ec130aa130681301912fd412f8b12f4512f0612eb912e6f12e2a12de112d9e12d5712d1012cd312c8a12c4512c0612bbf12b7012b3112ae812a9d12a4e12a05129bf1297412932128f1128a71285f12813127c61277f12739126f2126ad1266e1262d125e4125a01255812515124c91247f1243c123f5123b41236f12333122ec1229f1225a1220d121c6121821213f120fb120b4120731202911fe011f9911f5611f1511ecd11e8511e4411e0111dba11d6a11d2011cdb11c9011c4911c0511bc111b7811b2f11aea11aaa11a6311a2f119ea1199e1196311917118c71187d1182f117ef1179f117611171e116e111697116511161a115d31158c1154d11501114ba1147611434113e9113aa1136711320112d9112951124d1120f111c91118511145110fc110b51106e1102510fe510fa110f5110f0d10ecd10e9010e4b10e0e10dc810d7f10d3b10cf010cb110c6310c1b10be210b9410b5410b0510ac610a8610a43109fc109b2109731092e108f3108b1108671082a107e9107a01076110719106de1069e1065610612105c9105861054810508104c11048410444103fd103bd103841033e102f8102af1026c1022e101f0101ae1016710125100db1009710050100050ffc70ff830ff370fefe0febf0fe790fe350fdf70fdb60fd790fd340fcf00fcab0fc630fc230fbe90fbb00fb6c0fb200fadd0faa20fa610fa280f9da0f9960f95e0f9180f8d30f8900f8520f80a0f7cc0f7830f7440f6fd0f6bf0f6810f6390f5f80f5bd0f5760f5330f4f10f4b90f4720f4270f3ec0f3ae0f3690f3250f2e60f2ac0f26d0f2280f1e90f1ac0f16a0f1250f0e60f0a30f0630f0250efe00ef970ef550ef140eed90ee930ee500ee090edc80ed880ed4d0ed120ecd50ec940ec4a0ec100ebcc0eb880eb4c0eb0c0eac90ea870ea4d0ea0d0e9d60e99d0e9620e9230e8e60e8a90e86e0e8250e7ec0e7a70e7700e72c0e6e90e6aa0e66a0e62c0e5ea0e5ae0e56d0e5290e4f00e4b10e46f0e4340e3f30e3b20e3710e3320e2ea0e2aa0e26b0e22e0e1f80e1bd0e17e0e13c0e1050e0c80e08a0e0480e00c0dfc70df890df4d0df090deca0de890de480de040ddc60dd830dd450dd090dcd00dc910dc5e0dc1e0dbdc0db9e0db610db240dae20daa10da600da2b0d9ed0d9b10d9740d9320d8f20d8b50d8750d83c0d7f90d7c20d7860d74a0d7010d6c30d67a0d64a0d60f0d5d20d5950d5560d5190d4df0d49b0d45f0d4210d3e40d3ad0d3710d3370d2fd0d2bd0d27e0d23d0d2010d1c50d18d0d14a0d10a0d0cd0d0950d0560d01b0cfe70cfa40cf650cf2d0cee90ceb10ce770ce3e0cdfd0cdc40cd850cd490cd0c0cccf0cc880cc520cc180cbe00cba60cb6a0cb300caff0cacb0ca8e0ca540ca120c9d60c9990c9600c9210c8df0c8a70c86d0c8380c8000c7c90c78b0c75b0c7240c6e40c6a50c66f0c6350c5fd0c5bb0c5880c5500c51a0c4d70c4970c4570c41b0c3e70c3a60c36f0c3300c2f70c2c10c2820c2450c20a0c1cd0c1980c15d0c11f0c0e10c0ae0c06e0c0370bff90bfbe0bf860bf4c0bf140beda0bea10be6a0be280bdf40bdb10bd730bd3e0bd080bcd40bc9e0bc690bc260bbe40bbab0bb6e0bb300bafd0babf0ba890ba4e0ba0f0b9db0b9a00b9630b92e0b8f60b8b70b87d0b8450b80c0b7d80b7960b75c0b7260b6e50b6af0b6720b6370b6040b5cf0b5970b55c0b5210b4f20b4b10b47a0b44e0b4150b3cd0b3980b3620b32c0b2ed0b2bb0b2880b2500b2150b1dc0b1a90b16f0b1340b0ff0b0c30b0850b0510b0180afe60afac0af790af4c0af0d0aed30ae9b0ae630ae2c0adfa0adc30ad890ad5d0ad1d0ace00acab0ac7b0ac400ac0d0abd10ab9e0ab6a0ab2f0aaf90aac30aa8d0aa5a0aa1c0a9e30a9a50a9720a9390a90a0a8d10a8950a85d0a8280a7f10a7ba0a7850a7440a7060a6cd0a6a20a66a0a6350a5f60a5c90a5910a55b0a5230a4ed0a4b90a4820a4510a4160a3e50a3a40a3700a33b0a3090a2da0a2ab0a26f0a2370a1fe0a1c40a1940a15a0a12a0a0f20a0b70a07c0a0470a01209fe309faa09f7609f3e09f0709ece09e9809e5e09e2609df109dc609d9c09d6609d3309cf809cc409c8e09c5a09c2609bf109bb609b8109b5609b2309ae309aac09a7509a3d09a0c099db099a30996b09931098fc098c50988d0985409826097f5097c5097870974e09719096e5096be0968a096550962a095f6095c1095940955c09528094f8094bf0948e0945a0942d09404093cd0939e093600932a092f3092c809295092630923609207091db091a40916b09130090fb090c6090930905e0902708ff908fc608f9c08f6a08f3908f0708ed008e9708e6308e2e08df908dbf08d8d08d5708d2408ceb08cbf08c8908c5808c2808bf808bcb08b9808b6408b2e08afa08acb08a9b08a6908a3708a03089ce0899c089660893b0890b088d4088a2088680883b0880e087e2087a8087790874608713086e1086ae08679086450861c085ee085b8085910855c0852e08501084cc084a2084760844808415083e4083b10837e0834d08321082f5082c308293082660822e081f9081c0081920815e0812b080f5080c3080950806b0803e0800f07fe007fab07f7d07f4807f1a07ee307eba07e8a07e5d07e3007dff07dcd07d9d07d7207d4507d0f07ce507cb007c7807c4607c1e07beb07bbb07b9107b6307b3907b0907ae207ab907a8d07a5c07a28079f5079c607996079650793907904078dc078a8078730784e07825077fe077cb07797077680773b07712076ea076bd076890765607625075f9075c7075970756a0753a0750d074da074b1074830745007423073f2073c407398073680733b0730e072df072b1072830725507224071fa071d0071a807173071490711a070e8070bd0709207061070350700b06fd806fb106f8206f5206f2506ef906ec906e9e06e7206e4406e1006de706dbc06d8d06d5c06d2a06cff06cd506cac06c7d06c5106c2206bf906bc706b9706b6506b3506b0706adc06aab06a7d06a5106a29069fb069ca0699e06970069400691a068f0068c40689c0686e0684306816067f1067c5067950676c0673d0670c066df066b206683066510663006600065d5065a40657c0655006526064ff064d3064af0647e064540642d06402063d7063ac063890635e063330630c062e1062b3062860625e0622906201061db061ba06191061650614106118060e7060b80608f0606c060430601905fe905fbb05f8f05f6505f3c05f1505eeb05ec205e9a05e7305e4605e1b05dee05dc005d9905d7505d5005d2905cf905cd005ca705c7c05c5105c2a05bfd05bd705bb105b7705b4d05b2405af905acf05aa205a8005a5505a2705a02059d8059b20598d059640593d05913058ed058c40589705872058470582605801057d6057a90577f0575b0572c0570a056e3056bc05693056630563d0561c055f4055cc055a0055740554805527054f8054d2054a805482054590542d05407053de053bb05393053670533e05314052ef052c60529e052760524c0522305205051db051b705195051730514805120050fb050d6050b30508d0506c050440502004ffc04fce04fa104f7b04f4d04f2404f0004ed604eb404e8f04e6a04e4004e1904df304dce04da804d7c04d5a04d3504d0c04ce804cc204c9e04c6e04c4a04c2004bfb04bd804bad04b8904b6804b4304b1f04b0204ad504aae04a8c04a6404a4404a24049fe049d6049b20498c049600493704913048ed048c30489c04875048550482b0480a047df047bb0479404772047530472d04709046e8046bc046990467604655046310460a045e9045c60459f04579045520452f0450e044e8044c7044a00447b0445e0443704414043ec043c8043a5043790435b0433404317042f3042c9042a604283042640424404218041f6041d7041ad041870415f0413c0411b040fc040d2040b10408a0406204041040220400903fe303fbe03f9503f7203f4a03f2503f0403ee803ec903e9e03e7503e5103e3703e1603df403dcf03da903d8e03d6b03d4703d2303cfd03ce003cbc03c9503c7103c5003c2e03c0f03bf203bd403bb303b8e03b6903b4a03b2a03b0703aec03acd03aaa03a8503a6703a4303a1d03a04039e2039c1039a00397c0395b0393803917038f9038d8038ba0389a03875038540383403818037f7037d5037b4037940376f037540373003714036f1036d2036b00368803667036470362603605035e3035bc0359a0357c035610353f0351b034fe034de034bb0349b0347b0345e0343c0342003402033e2033c7033a70338c0336a033490332903306032e5032c5032a8032860326b032490322a0320d031ec031cf031ad031850316b031450312603109030eb030ca030b003091030720304e030300301302ff302fd802fbf02f9b02f7d02f6302f4102f2002f0302ede02ec202ea002e8302e6a02e4d02e2f02e0f02df202dd202db502d9702d7902d5b02d3a02d1f02d0202ce302cc402ca602c8702c6402c4702c2a02c0a02bee02bce02bb302b9702b7f02b5a02b3e02b2102b0402aeb02ad002aa902a8e02a7302a5202a3b02a1c02a04029ec029c2029aa0298f0297302954029390291b028fc028e2028cd028af0289202871028560283a0281b027fe027eb027cf027ad0278f027740275d0273d0272602705026ec026ce026b3026970267f0266a0264d0263102611025f2025d5025ba0259f025840256c0254e0253502517024fa024dd024c8024af024910247c0245d024440242c02410023f5023d5023bb0239f0238102368023510233802319022fd022e0022c0022a6022900227502259022410222902209021f0021d1021b702198021810216b021570213a0211f02104020ed020d5020b6020a2020860206f020520203b020200200601fef01fd801fbe01fa701f9001f7501f5c01f3f01f2301f0e01ef201ed301ebe01ea201e8601e6d01e5601e3f01e2601e0e01df601de201dc501daa01d9001d7801d6001d4b01d3201d1a01d0001ce701cd001cb701c9d01c8401c6f01c5401c4001c2601c0d01bf901be101bc401baf01b9101b7a01b5f01b4901b3001b1501afe01aec01ad501ac001aa701a9001a7f01a6701a4f01a3301a1c01a03019ec019d5019c3019ac0198e019790195f0194a01936019220190e018f9018dd018c2018b001899018830187001858018450182a0181401803017ed017d5017c2017ab0179b017820176b017500173c0172601711016fa016e4016cb016b8016a0016860166f01656016420162e01614015fe015eb015d6015c2015ac01592015810156b01553015420152d0151501500014ec014da014c6014af0149a014800146d0145801447014340142001409013f2013de013c9013b30139e0138901372013600134e0133a013230130e012f9012eb012d5012be012ad012990128701274012630124f0123d012290121301204011ed011d7011c7011b3011a301194011800116801154011400112c0111401100010ed010d9010c3010af010a00108c0107f0106b0105701044010340101f0100b00ff900fe400fd400fc200fb200fa000f9200f7b00f6900f5900f4400f2f00f1c00f0a00efa00ee600ed300ec700eb500ea500e9300e8300e6f00e5c00e4800e3a00e2900e1700e0100ded00ddf00dcb00db800da900d9400d8000d6c00d5f00d4f00d3d00d3100d1b00d0a00cf700ce600cd800cca00cb600ca900c9900c8b00c7c00c6a00c5900c4900c3a00c2300c1000c0400bf400be300bce00bc200bb100ba400b9600b8700b7700b6300b5400b4300b3200b2300b1400b0200af400ae400ad500ac500ab700aa900a9d00a8e00a8300a7000a5e00a4d00a3c00a2f00a2100a1400a00009f3009e2009d3009c6009b9009a700998009880097a00966009580094c0093e0092c0091e0091100906008f5008e9008d8008c8008ba008af0089e0088e0087f00873008660085d008510084600837008280081900809007fb007f0007e2007d4007c3007b8007ac0079c0079200784007780076c007610075500747007380072d0071d0071200704006f3006e6006da006cf006c1006b3006a4006960068b00683006780066e0066000651006450063a0063100624006180060b005fc005f3005e8005da005cb005bf005b3005a70059e0058f005810057800570005650055a0054d00544005380052f005230051a0050e00505004fa004ef004e4004d8004cd004c4004b8004ad004a1004990048b00480004760046a00461004560044c00442004350042a00422004180040e00403003fa003f0003e8003de003d6003cb003c0003b3003ab003a40039b003920038a00380003760036c00363003580034f0034800342003360032b00322003190030f0030b00301002f5002ee002e3002dc002d2002c8002c1002b9002b2002ab002a3002990028e00289002810027a00270002690026100259002520024d002420023d002340022d002250021b002140020e00207001ff001f7001ef001e7001e0001da001d0001c9001c4001bd001b8001b2001ac001a5001a00019900192001890017f0017a001750016f0016b001650015d001560014f00149001460013f00138001320012b00127001220011b00117001120010c0010700103000fb000f6000f0000ea000e4000de000db000d9000d2000cd000c8000c3000bf000bb000b5000b1000ac000a7000a20009e0009a00096000920008d0008900085000810007e0007a00076000720006d000690006500063000600005c0005900055000510004e0004b0004800044000420003e0003d0003a0003600034000300002e0002c0002a000270002400022000200001e0001d0001900018000160001400012000100000f0000d0000b0000a000090000800006000050000400003000020000100000000000000000000

private def row (k : ℕ) : ℕ := (counts >>> (20*k)) % 1048576

private def wheel : ℕ := 0x3cb5f8128d3598af618b6d8a1e061cfa8bbd6f7b90c948845999ce189fd9d0bcbc14e42d5c886f00664d169edecea478960c1f1469f09c694b1dfde72d7f068bfd01513b13208d4ac3e39dd323ff23a2f17af030f5d4cf9480d21536d73e88a2e090a059e80cc6f77f3faf7ef5fcd59a51924f90721685879fa7bcfeecd74a69e9324268bcf4f3b4be02df87adb994e63ce236c12482744f7273d835afb51cb2bd0046d7f2b1ee3b7a67a33729204be0808acdaa09060793b10a02c31670f49bd8eb65bd6286072066daeee5a1f7838d0930f4a6c2d9c9e13dfc1c727f1653497848c3e924fc6eb299bd55141e6de8a0df68016acebf32d27d6eef69aa13bdcdd6e4d9a7d135f43bd39e4dc6fac5fa2a3079fa4cd6dbdb4c9c515d5a604e0a1be13575c308ded5c49dda81adce2ebcc11fcd2f410e23af50b085f959287940cedcb7c501cb8e0f52eac26bacc7d491fdcccc8a5de

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1200000 in
private theorem wheel_spec : wheel = sieve 1950 := by decide +kernel

private def valid (k : ℕ) : Bool :=
  let w := if k < 45 then sieve (k+1) else wheel
  (row (2*(k+1)) == row (2*k+1) + tally w (k^2+1) k) &&
  (row (2*(k+1)+1) == row (2*(k+1)) + tally w ((k+1)*k+1) (k+1))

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
private theorem valid_2 : Band valid 2 32 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_32 : Band valid 32 62 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_62 : Band valid 62 92 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_92 : Band valid 92 122 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_122 : Band valid 122 152 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_152 : Band valid 152 182 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_182 : Band valid 182 212 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_212 : Band valid 212 242 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_242 : Band valid 242 272 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_272 : Band valid 272 302 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_302 : Band valid 302 332 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_332 : Band valid 332 362 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_362 : Band valid 362 392 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_392 : Band valid 392 422 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_422 : Band valid 422 452 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_452 : Band valid 452 482 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_482 : Band valid 482 512 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_512 : Band valid 512 542 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_542 : Band valid 542 572 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_572 : Band valid 572 602 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_602 : Band valid 602 632 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_632 : Band valid 632 662 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_662 : Band valid 662 692 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_692 : Band valid 692 722 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_722 : Band valid 722 752 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_752 : Band valid 752 782 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_782 : Band valid 782 812 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_812 : Band valid 812 842 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_842 : Band valid 842 872 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_872 : Band valid 872 902 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_902 : Band valid 902 932 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_932 : Band valid 932 962 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_962 : Band valid 962 992 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_992 : Band valid 992 1022 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1022 : Band valid 1022 1052 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1052 : Band valid 1052 1082 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1082 : Band valid 1082 1112 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1112 : Band valid 1112 1142 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1142 : Band valid 1142 1172 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1172 : Band valid 1172 1202 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1202 : Band valid 1202 1232 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1232 : Band valid 1232 1262 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1262 : Band valid 1262 1292 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1292 : Band valid 1292 1322 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1322 : Band valid 1322 1352 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1352 : Band valid 1352 1382 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1382 : Band valid 1382 1412 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1412 : Band valid 1412 1442 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1442 : Band valid 1442 1472 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1472 : Band valid 1472 1502 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1502 : Band valid 1502 1532 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1532 : Band valid 1532 1562 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1562 : Band valid 1562 1592 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1592 : Band valid 1592 1622 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1622 : Band valid 1622 1652 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1652 : Band valid 1652 1682 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1682 : Band valid 1682 1712 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1712 : Band valid 1712 1742 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1742 : Band valid 1742 1772 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1772 : Band valid 1772 1802 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1802 : Band valid 1802 1832 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1832 : Band valid 1832 1862 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1862 : Band valid 1862 1892 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1892 : Band valid 1892 1922 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem valid_1922 : Band valid 1922 1950 :=
  Band.pack (by decide +kernel)

private theorem valid_all : Band valid 2 1950 :=
  (Band.join (Band.join (Band.join (Band.join (Band.join (Band.join (Band.join valid_2 valid_32) (Band.join valid_62 valid_92)) (Band.join (Band.join valid_122 valid_152) (Band.join valid_182 valid_212))) (Band.join (Band.join (Band.join valid_242 valid_272) (Band.join valid_302 valid_332)) (Band.join (Band.join valid_362 valid_392) (Band.join valid_422 valid_452)))) (Band.join (Band.join (Band.join (Band.join valid_482 valid_512) (Band.join valid_542 valid_572)) (Band.join (Band.join valid_602 valid_632) (Band.join valid_662 valid_692))) (Band.join (Band.join (Band.join valid_722 valid_752) (Band.join valid_782 valid_812)) (Band.join (Band.join valid_842 valid_872) (Band.join valid_902 valid_932))))) (Band.join (Band.join (Band.join (Band.join (Band.join valid_962 valid_992) (Band.join valid_1022 valid_1052)) (Band.join (Band.join valid_1082 valid_1112) (Band.join valid_1142 valid_1172))) (Band.join (Band.join (Band.join valid_1202 valid_1232) (Band.join valid_1262 valid_1292)) (Band.join (Band.join valid_1322 valid_1352) (Band.join valid_1382 valid_1412)))) (Band.join (Band.join (Band.join (Band.join valid_1442 valid_1472) (Band.join valid_1502 valid_1532)) (Band.join (Band.join valid_1562 valid_1592) (Band.join valid_1622 valid_1652))) (Band.join (Band.join (Band.join valid_1682 valid_1712) (Band.join valid_1742 valid_1772)) (Band.join (Band.join valid_1802 valid_1832) (Band.join valid_1862 valid_1892)))))) valid_1922)

private theorem row_spec (k : ℕ) (hk : k ≤ 1950) :
    row (2*k) = Nat.primeCounting (k*(k-1)) ∧
    row (2*k+1) = Nat.primeCounting (k^2) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    by_cases hs : 2 ≤ k
    · let m := if k < 45 then k+1 else 1950
      have hl : k+1 ≤ m := by unfold m; split <;> omega
      have hu : m ≤ k^2 := by unfold m; split <;> nlinarith
      have hw : (if k < 45 then sieve (k+1) else wheel) = sieve m := by
        unfold m
        rw [wheel_spec]
        split <;> rfl
      have h := valid_all k hs hk
      simp only [valid, Bool.and_eq_true, beq_iff_eq, hw, (ih (by omega)).2] at h
      rw [Nat.add_sub_cancel]
      have h₀ : row (2*(k+1)) = Nat.primeCounting ((k+1)*k) := by
        rw [h.1]
        change Nat.count Nat.Prime (k^2+1) + _ = Nat.count Nat.Prime ((k+1)*k+1)
        rw [show (k+1)*k+1 = k^2+1+k by ring]
        exact (tally_spec hs hl hu le_rfl k (by nlinarith)).symm
      refine ⟨h₀, ?_⟩
      rw [h.2, h₀]
      change Nat.count Nat.Prime ((k+1)*k+1) + _ = Nat.count Nat.Prime ((k+1)^2+1)
      rw [show (k+1)^2+1 = (k+1)*k+1+(k+1) by ring]
      exact (tally_spec hs hl hu (by nlinarith : k^2 ≤ (k+1)*k) (k+1) (by nlinarith)).symm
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

/- Each code fits in twelve bits. The two numerical arrays just propose
   a lookup function. The proof only uses its checked behaviour. -/
private def displacement : ℕ := 0x74200e04507700b00000103967b000000000008bb600f12a9935350000010000cb68b000a4b00300007ea668c400101898a0360080018af0017ca00d0cd1c201d28711600000f00000813800045aa750041e698900000100000563321793000053400606a00000b9d20030010001a95290012f5b3402400048e9676540000816ec0005095dc1e41061851fabb90002750002100001fd00000007600100000000600f00101800705ec6700000000759102800b00000202312700303b2a201a161001000014005010000482000010870c480075f400e6bc0002c20090000420000ea6366ff008003434039c451d40000301f8a8300000000d78a00017800075f2760008710001826d401400001a00092d0000000030000005b5b431bc3593b100000600025149300061d1b80820006d10000017df00b013c0b0df0000002b41ab1b900204a4e0328a6c04b3f500000100000006b1b40080001740004163895fc000006baa01a0010100154f5002bd373f0696b029607411708ca08004c8a0001d11f04c20150042bc78a004012001005001004b9e2545510004c16710021e90000f70000083571555973100041f10f7655a480059e812400000754e0a25de05575f65f5600000080030038e20003a78fb00200986d0c3bb4005b9919200000100099b62a0010040002f68670004f0429267b923649b500a0101c091a3cf20d963000b69ba200010a05411400300695971f20d00200015d0010000000000330027c61420015145080120004497561790040068360050000051c06e70148ce0010ed0685d900114b00001d01000100203000000000000e0020027d8a7418b00000000006200052100027b0000060023370001180171b51d1009b07021073746af000332f1aa17e01cb1300094c0009312df2dd00800000108d00000000b1a700849100023601412e000000b0c12000047900802223fa101aa0020030000000001fa7bf61026a00050115c00000052ab450020d400050500012d00001355d8ed0000010005c019700e0100081d5000000014001123b111bc38c0030020000051b39025311530002960000024c100401b00054c00039d3185f100104e00200200096e00d5fb16a00000000000200000a000000000b404561c200000098d00200900002465d90b00255800e48e00099e0080000020000031a70057431cc0a000000b21e0522b792a00360d0160000042020ff0000050014a70020000090000730000000816d600218f3aca8800500400451700000050790150429f00100a00d9c215b00079d0000000010004350018ef48700001400000317b0030897ea02400202724a16a00218a11fa0600a002000933a4e70000200100804d25f29d0473f80001310001830010e20001ec000a4f0001789f200422b01e00000000c65d00047e58a000004000a350020014e60000003e30003ed00024800f0160008970030020000050004740010012f102e0480182514a70003e10010180cb0031790134c100000002517a28f0151c71e00270053ee31e00000000300000200c0001934f200e9370200000000020003d800000000035c5304081490120030000c20000220007d193a17c00100100200000000000a633041a0c00017715a0095e500469100000300000d00133933500100031443a00841100025d1240000000000040fc00000200000051000200000000000000000800200601300100008c2d20088321780040011f800000c0010000110790000e000400202600a46200000001c3c816f2f200e12c17d00a43000002800a0070030022f13dd36700000000a3011150780050083d50010000021590050101510000e36349bb0000000071511470ef02200f0010020042b01ec00557d4070037ed0e81a89a527b0050010001550080fe4bb00289e01b35b73703b0002e03110000000000110060109a93b60080340000164733cd70f00000100096202c2db0000010004350009040014590010081cf0ba1b300229e0003be95300000000b00000233000000000482400100004b3f075a0010000000a700000200000000000062f0000713b100013c12c0010020003710011fb0020000f523635f01e00111c0020040ec93f0030000a300827600039e10700703a1315eb00176300030200900400005800200744e0f000100200b5aa0210000116130000540033324020010960000002ce7a53338f828100000100000d19600c0001070005140080136660030000b804400700100832d00100013a0000013a319c34b37e0067e700300528c0000012fd0040ed00200a31f66b0080be01000000a0016f726e1201340310f200030e0027e300000012901b0050000fe3e600e5e30150060013930a500302e34d0000040004cc00000e48502228f0020001058a601300700000b0040fd30802a49b12c00b0000000010000010004e705900200100000600000700000189b0030000040000050ad0051f40003ae00701e67c0360030450010000db00202966200189200b00233600401a0020fb0001ee84c11410600012400301000036b00104702123f0440080004f10010fa2af0000030000060285082663311b700217a01882e0000010000000000020005d100005836f1d60150630002070010010050040007d51a04bb30e0170010010000030000660040ef0ef00532e00700b16400a0032e200d0000022f500000004d00100080206100103700200131c00284f00045300100905f2990010ee09f5d203d00200200c0050050130f10000000000121f100200300200000084b0eb32d0031742d57512ef00234553e00100100000102f3ac0090080060000020000bf0090023c900201501d1c30010060023790060360012fb0000080e60010002d70030031f20000000250002e70002e100f2ae0050007ca00821d00022f2920000070000010040000e20e40003090770630007ab00100024c2660090bd00b00000001203000000600100a0bb0000ca8027df0010cb07d00606d01c45f7550000000020e203902300000900100202c00200300000100400600000c00000000100000217112d2b202d0037f200622b00323300700029600100100400400000000900111b00600109200080b5fc00c00c00200e00000200022800800400245d00000257d11b0050002422c00e53120f60000037fa00026a1fd0001842280000000000080000000480130000020000002350b370f00000101103b0140000007ca02713002d0057e800000000000c00100130a0080001b100000228808500300000074e0002240002770000005860c300700400100770800c00000000003c0aa00100d00200000000401a00162800400500b00000650d19d00000000000221000500000000002b0070000070ab17a0000000000db75f0000004cc0902540000020030000000002000040001f90f64aa00100709822d38900000003400000600300000000069000000000500002a00007f0000c900200279f02b00000017103200200700c0020000000000a000600b00001a1f60010310d400b0010a20000e800b1be00024e06c0000a806e00000626800424a00000b00102800200200000100300400100b00259e69600500300100139b0000220030040c00f300068400027679000000000700200c00009d0030000e40010060000055d00065dc00000078500000000400000000102100115608023f67300121f0010000046760000197920002000080803233ab04b00000077a00476f00075400074c0063a900007900121b
private def slots : ℕ := 0x49f8e4458000cdd5d96d7a253eb5d800060ea16bacd8b99d387000000c35000000aee363dac6be3620006d6ee699ca7ca24822905817e8e673c6f000d4591fc6b00087be2581ae06d73ca7dadc610006790009048d754131ac65816967678000540c27000000ee98ffe735db000000d1f56884535f00091e3b78d5d51bf4d5a00035e0000000008020009668d6844e76d10bf5ca582496575c8d4ea4825000000d82c64000000000e24a1175b000d50ef5000000d010000004fe000e81f0f963000c780009640004f9000a7fd8ac6ec55c07d75ca6332000dcf4ffd677110004f8000d74d34b3d0000000007a3000a5d93444896d449000b1ad72c5400085ed003f600090300096fd1e0003f76b300096cc6000056b6c80006c956aee8e80b3c0003e17a2b79430000000b7f4e0000000000000afdc060000006eb565cc4000000829e72bc2f2bca2000bf9b54c2b000000000000dae9020000006ea8cbaea0009ea8905f0ca4648e95afc991c79000f0b7d749d000e3fbbde7549ce63cdfec58caf1de6a990e1382348b4f3434ec448a5f28af7c2849ee143c81bcdee5779d4f2438a12ed6f0eb7e65be948486b47d657e6b5000000bbc3d279cb3763a8a3b9eadf81d36bd1be714478aef2a65a36ab9b70547c41de74e7052faf5aad757c7141700081c52e9150005cd446aaf5757e37e2803f0a4780005cc34b479a1300000034a681756435000000b36a63aac000000ee08e89e5b9a000441bc78197040005740006b7e3eadea3f9e487ae58962d1ad158e9914d87ac18189f16dfef9a265b3637e56000000720347000a62e129f048d3465926b66360006deaaeac0000d14b2db295f3a0dbf078a000000b3b4d5c2a4efb4a9efa3e8d14d44315b2bcaa7eb287a1440bc6b2c8d085bdcd613a933baaaaa6198e88ca047ce64d612644ef855b95d97fdf397eaeb83fdcba9f7cfce18add699cc56c97355af0948869b7a0e23a9b6ba79ea3764956db4b794b3a9b96bb95cb3957ba5cb38f2998f79f972645c5ab0bdcccb9e596adbd14896514eebcb4293f9a9e57a6619b8df28fe43a3af45e65075381fbeb660897000000000bd0000f25f0860d69a96e000828f03795a0ccb86acd81d68b0f83eb0ab35657000f28e22000000000000cf3891a9a43b5694bb656000d62000000b34f24ea50000000009350004ba000dca54685a954896c26d80bea6b2653b6b41c000000000000acb0003bbebe000000e50000000f1c000000000bc3b550000008935f10006ccc874bd81e955a67aff9df00037adfb0000004bc00041833364f4190006cd997b6a617000cd5a1900000000062f000000d6c766000e62616000892e27f02de2cf20002c35810000007fdafe000000752000b78a18000000c5b000000acf000000d8f0000003ae593cc78acd116f9000000cd4789000000a66000c86dbca1fcf98a2c9d4c94c80009580006f8c69bf17f90000004c39319bf5eb959f21d867f89db000b5a420ace9cdb019305ef0000009b7c9c00000075fcf8b45cc6ecc000a1e5ead276528f75ee000e26b00c0f5a7754000cfbdfa0009b65a6d8ec6874b404e039be000000000bd8000000ef400000094e000b44a3be6da6b000000a699da74af20000357b75000a5f90b834000abd0000005e600040500065dbf79e7356a688f6add513d0b000981a59000000000d02ae9d4a000eed323322b74561b0e00012040156044f9a3a3acfae6c400e9ca2e912ac900048052998030aa6a00044eac8a58a9d528a5e9e67e9de38c681179339768a797ae1289d1dbe39a2544eece02810512a65580a367e847eb9525ba057fca9c792c299ada60da1ae041b23d9ce8e590741aa64b998a0de92ea796df5a6fe096256aabf6c49624f0de7961c4e631bc1662e6d3750c8b742a794593df788f060e5b986abbff66fa6e3f864b9f763980ee7e7fe6d28419612eee9bde8e51372b30d0a5b1c4863864a4dd960c4ea556edf0c0392ff7bb6197b0df4840a82e5f6ec46ab821e2e78dc7b2482dedaaa90a69743746894dbb573c65c8597a73a49d26a545966356884ea45130fbfe86ac9f8ed9ac4da63448c5773963ecb233eda029de9f3854e6ba48ce9ce5611e9ac4f34f59a8bfba6de159b7558ec58eca3b31e4026d42438b7f174c7d2ce410c0c338a436801d640923a1442b22e43ded4d686b5a08be481ac60cac3b230517ce832fa72c9e5163c77719f27b74a593cd2020ca8ca1b32e643de04a4b5380965f545c2d4a730babf7b698cdeca8364261b33bbcd254808770efb33aeae0550d81e724565e9bb1c7b7706b8b0bc8f074e9abc3f2b7261a8744d78c3900301b5256732778ea1538f1b53266d9ae842810638e8c29a75b57379f6e4656637fa149506fc5df24f159b4237e1551f23e0559d35ae55b46294d2dc595175137c8bb0f37b487264c3cbccbebfb32ba7d3bd033535de09e73620b4b7efa6b988b696db3a1a44c44ded15b0352138da66b8cd8cd9bb790a0f177cda866ee21939c5db5977d9d04614cd5ffa00f314600454533de4d3423938240e1fa33b568532feef39d9e9d8e7cabdb888ae7f47f50dac233fc28d2c33e60cc7c8b9c2fc5c9d8675d5f6e1cc3c83b97d65ecb8526e0be9557a32416ce7800628ed04257d38b8da9d7bddfe4fa519ebaefbb640dca155f40c93d3d153999fb33be8a50d3a3d046954b294c2e2f7538c434686003b03db8dbac7e0bd7a4994527da7792f6cefbcc78b5bde1e3b1d216014a6b96498dd6b609a5ca0d5e78f7db41341192746b8796dd3c5422f1b30e4ca4125faa8da013f5ce6bc15d33f4d2d996eca6dc8da3c473f7789e8878b8fbbb4b04b1d9bdf79a4b917b5813a4d5e9cb65d27ff71563190673e58f3bc6159757ab630acad3df1492671431884fcee84e4f1ea36c2e0abaf53104745cdbda4c45d3bddb2812bef7aab8e4edb904ec52d80dba1bc0bb1e424cbe4997778cbba875ba02eb286e415cb6f79471e41163fa49a23be4e52c1693735ca16deebd59df1a78a1dd4b6f606fa0e3d4e69a9063212594f2d409a530bee8a173bc567093ccc47c7dc82857df697678d945d23d9a887d077732a7f1a9c6d93e37e4d94dc034ab73ac0b8bc760e48e364aab277ba93e83c5e1bae83dd7f94c743ef194417b2baa7a3ddea2a075f409d3c83dce4b886e4cbe23a33a24505f54e72de8f1ecf9a9c17cbfccadf9d13724e7b36876a2df3c9d70d58a5b9f4843e2065c29f3eed3ca8772df38aa14eb54872c42ad2595b1099abeef80544b5498b2ae4ac3f33a45d22ef06c320daa0410804a5af15af9d063a59839b10b7a06be442b360842a4457f34e62b82b59c88995a3a4385d41913d24d7e317cd75fe6043ce88862aaf8316e457030e7cbe20a674614040a2f2f3a57474733e4a50a8f880b50bd0f80f9a0f30556a957029822f29b03e8f396daa9193fa943e97328bd84b80acc2199ba98508f9591edb6f07ea7f542c83b9d342de44de7b8ba8b343721be5aa3f3d342cc9ad5dc117758ded8ddde7a49e655cd64212b070f7f458c58b475ef22cf63bba82ce83acb7f3280c4bf3a084af3c9539a6e8b262e0541f7bc395605555d0e1b3c9371dc0e3945cf4bee35554949b94e2edeacc871c41ee396d1e2a345df089a676b8a3da519de65a351855e521b933d8d2b9d25ce337909e046d0aa22d3969ea13fb5a2d376efeee336520952e3c229e38a8e38d8ba55d9086fd9e238c700097f2d61055c2d27ec987c97a4051f18b6eec9565469db491c08518b7d332c2244ea7994895d316bd389c94ea0b858d9662388576968e8ad9c3adbb51f82db8f0894a392cab1d92e6636678b69fa2bbd4d986deb37db92bbfa386a0d2a6267d5b1cd398cd8e1b0454eda2c42c9b7cb9cbd3635a8d87d4415d30dd32cbc1cd9d2e7ee2b2540b35bdc38e041460951e2e6d32aa5f37608c76d386cfd4c297cb1ab9f1e2ef0297cae9929a5c04ae2fac998710288703381578699bdc63cda6ce3356c52e30dec91ca94084092b7c8c4cfaf0cb02b699968d781e8c3b89180a1868a866a46a5dc2e9e780eea6c4496a56c983b9b5ec9ad407f0e9870dc905c3defa8f2b375ed578d35fc571af19bc5c670c0d7059998db436763d3ef6fa01b36663c3bead8485a0a2a89a144554a4e528faa8856c625588fb15498d7f22da132390a4b443ece39dc46cdbda3aa45734b3d715fbcc16e67bdbbee555c757271aaf3d5b1218fa4b25f9a4a859ad989dd56b1ea2bf11444a47369093c0a02e77b313339839a53c4a4877b9202a973129dd32b06c70619575977a486791b89e549d77687b899587f062c2513e26c7584393e5af27c642f8cc1b91ae28574dbcf5fd038a46b8871b379175b4d2a33ac2d676d2a2df8a2a11bc23514d174afa523e4a8476c67c3e7e0db4fe927be8a45d16bc6f387e3d56919aa7d85d0e0f6908339d653c6953e66f2d4f21c6af67d201bad860cc0c53b6dad294b523c5918f3595d72aead3358ce331f1ac07218edd807a53f686af700d602118799307e0c5c58f33066e7c4b807a98a2dc5839a381e9f3d9380bce9ba876cf50097c9f17dd191987d6f16a329640a5c4008d16b625f868f7c8350351b6387c9e3c7fb4edfc8f2dd02923cd80634d2fb47b34ce5b543dd7375007d197f39c76c74f5c5247a006e0eccd4f426fb64d2954296b8c768eda0cbad6dbd632d2193996712abecd3983b5e775b92c73656c6cccb9c303eb9c967a99e92c6cf4b9de1b8737a86ae2aa761877c8570e73430213fee524a32ab08a272afb5bd4e437b479ff6c0d28b5daab77751c5b86a2659c6d09be474c2eb88aa3f13f02e23d7547658c8d50497bdc4d95e8d1be178570aecc41f10c6ce5a77642eb2ed53b5cf16adb9169c4c210d4e7d91c334310b6c4f032831edb9a89c8422cee482e44aa219fe4dc300c4061e61f9a86e3c8aa207c58ab97ab2be1a0e98fd3b4f003d3b14c385ec5c92b9f1fdbf7c4d5c7ed2705ed4cc39c4a389c249c20c13e7ca88e2b6e2cf7d666cb96a364c8e27b4a25ba3d65874e80f956fc007104a927a790552ad6d89d613411363404a88c80b96cab2194ad5d1a25645bbe3d38645a7dd956329f2c0e4c89c123fc5794e47a651d4ad7dcb190bcac5a4f8c96d8bd26d5b206b1ce0d7dcf6ed3b872a1b2a693273c159f5d88ab72728853fdb11821d6071384dc2cb18d044ceb0572392d1a5820861640b07c3ac8862788431dbfb31cb1026e293c7b6b0d05287b84b65a99a8579b4b6e83344786c2461dab67221cf9d5eb36ff4723cfa4e92c370e68c14adc35d4df989dc03a9e193156073a879a35c94129e371c374c7314c5f586a42606e10267b15b06b83b61266ee37129884c6553dc99401ee5e888150c7d972fbf8233bd9db5de51d4f36ed227f7a5be77c37bf7482d0e8527ed2fa35e1888030954c2d7daf28e391d5505439e6697c79d4735c1d5dd72eab5ab3e82cfe668525308524bd790d8e3c7e917dd276ba34ab4c4d2007efbb330552bacdd1270730469790cad1b5f7453c1c099ed563be04de3c09f9cb3afbb488dc8ddd54c5191dc7ab6ebc47eec5ec31ae3bfdcbbbc52fd9ecacc4fb562497bb28e653dad02fcc08cb22429f8378c4c9fb7e4727b69a7772632cc506c13ff7017493fee152bf7e555151bb6f4fa33dbb0550b71afaec79eeb682be84736dd0924636cb26970b58243b439291f5be1a30bfc103b2fb702f1e876a9946d636d4cffbd51103e2e144f72a624b7e7de492836127cdc86db28ba764f60ac7871bc8462f028a08dbaba0b320ae2578c1a865864283ab22e990eb86a8a311234eadf3ba313bf4a0d2e97d57dd3f0e3cdc4fcbd4b8170a321db1716b675895e008b764c34191a23da570b63e2ed1922d9044dc6dd9354eac82abf25d55d489b3551976a18551a929b901b80e117a425726a5882567b10d2268ced17debd71ed3ec67e865afc33a294fdbaa8ef25d2322e15ab5ac69faa762020f8372632e07e69dc5ad2c9b7dd6b237dbb5ae25a5aae342d5236c45c30a220468eec3d0b8f23bdbcec7fb46f1043849b5c02db0ebcbc96182eccf0d99a28b3eccf9934b9b7c4d0281c66c73b02cf1d082cc2cd9b4c32c3c738621aa662ce2d407c44cce785490164d79f3a835d98692bb4e914067cd78410f2822c852a22b86722aa75b138997cc6809b3dee33cb12d9f5118eab8d7fad6ae67bedf19eb70ecdba72b0fac72f2f91169932590f19e6a87d0ddb79821e7728cf1f71b646573dd9e0e069848f9b2ec8910cbd6706a77d1e90caec77ec6d9173cc36b4c2b2330948d4821b21ff222f824e3244b8dfd331b036a6af68ce2b523e2b423fd522f953b623d90641eafc226e9ad721a1b425fa7b9375278df694261bfa53a8a762288f45f6e8a41c11ec926b88d2b14825dc5265092c02dd2c150843fc3fd0c1a4933d0d43ed7788e0762d1c80be62e5eb59362e41fb20ec8176231962d8364e367b3c20aaedf8a6b0cda7d44f35377a7018d3e34e29afabb25ec10ebb2d81bdf2eeb69e129c6657ae193932bd356e67a29d1ec37bbf3483a2c9cae2fd42495143b7a4c11d3744146eba0319e029986d4c0ddcc922988831453a6348eb4f01c3e2a5d1c4e13a785820420309c0787f72a497cab85f7349aba8b528de658638b4b1bceb8820a354d160ce2e5247d2910bf2900ae28c8661151e825cec399eca8274cbc731827e5e23acb4a0f783bb93f37f669c8c54c446e5b73ea68c862f34247f2748e216efd2061f6730207eaa433ede2e88c41bf8eb1aa54f8267395e7252432815e9325340e82f075dd5194ab181464e8a9e644771bb5bc50022243d8f53c35e327950169e6772dc63f8f4227278ab022678257c27539feb19cf0ffdd41a7037957a718e20cfb510c96032130e85a5d94a1092f18621294322f2395371832f52f4e29b735f6d4771f0731e3da41df22e1fad85ae704cd6e4022a92bc30d36e6fedff0a5eb02bde33b661deb5027639b277217218ec22c5e282c4d4908f666e6f75a19def630c67fdbe598020b09832e16051e081efaed4630e6d8415ff0546298b49b67e942984284830ae6215cea16c1cb5334a10a21d2d7ca6d260ba525538351a2b859f016532ada0d55e21b7a1c921b8c280abe7e1476e17d8d17e75d251180ba4e61d46920dfe3b307149425016a1ca59e6fb1421c8c18f04a091ad9c02484270992ad2ac124ec01c6cafa6c741ea6a74426158a0812a51518576e12e9c13933ab1b29231a19243928de740e606f56460b6010dda19c74f1f30af0bd8b1cadbec17fe6e1d1985014259473502492238e5d2691f41d960a1e97631984937af8b3288a967de68b978c1f99b1ba99ae324915e4223ef7ed90efd761d722ddabc0dc0c46d60b00a1819222251d68d26332a084c1eb1ea27db7b76f6e51a6196182bdd224e665dac395c1590b9f5e57293b286c0f6bdc220173e5ce3b00218ce3a0421e62957c072823cefc10705c271a43e307196e4b3fcb512d22110e52285fed408e72500cdaab1fc04ed77b39d1466838585053c055a9f13af41db6471da2645077dfc70265d18b0d767e895065a15a8a3d1560fc1fdbda7b268285ddce536ec14702316f4edd0ceb461478c11ff85c1fea03e88ed5caa1a3a3c1797e01c31901fcc8f03586f1afcc502711718a067112079d83b1736fd9707c14ae8f2414546850525050eb7081f103d50e684edc214a929c911391b40f5951f00f066ce075948a8f12ea81b1925382ba395f03ce2c23519a72a25824d5a419b24c03e09608c1400d60850570664acd9650f1673ca02a02b8c015091a535c575340410b02281ab15a1ce1d81e52090b516e208e84cfcc745d611416b46715b1721d00cb2101c205693b02ce971660da02d06e9c3176584c751c419f1f95030c41c582c14f98acacc1b89809597910d03004989e7172116871dd205a8066b59d9711dc13d8fc04b063e1c0be14b1e1484f188a5e531b8d78dde21dbde14e13b66ab1693a95e37699289f53e1531301c11cc0871ed05e1a815277ee017ac1cd92b4d94d84d10c183158207b1a0583082d6f6bf1197477c10eed92bdf133161033a8113a16fcd34b4036069c6a9c847192a17a05802546ce31c015997461d5ba216215ee96163e0018712f1c918412677f3aa86e1b01e006512b01e0240197750feb411707ad0613b6db7eab06d18801f18977474e127171d435beac409001d137108cd245711a04e9fd0c84557eb0151657659c50b3089456064012ea9510cfd11fc1911e0d917cc1edb6f2612312210a14111c1290df4640235c214d14c9c21511495bfeff14804305a0ed4c510b0dc07d9fc17400514413c0d01050884030c6718e1dcd00700bb07e0fb0f2d8c03413115c15d66d0cd0c51280db5b60e245b168135ee710211d1340a06727690ab0260f40c20f7b4010105f11108a04a1390b40a70b2a7d1000ea12c0f803b0c00c704fa170f504d7a70a901a091b7609401803206805005b01ccd101309feb200f0e10d10fd0d30ba01100b0dd060664098bb858a0a807f0ad0cc0860b10770a4083efe074048084ad406a9ae08108002202f03a00e01705d03f00460f

private def recover (v : ℕ) : ℕ :=
  let d := (displacement >>> (12 * (v % 1801))) % 4096
  (slots >>> (12 * ((v / 1801 + d) % 4093))) % 4096

private def readA (v : ℕ) : ℕ :=
  let j := recover v
  if j % 2 = 1 then j/2 else
  if j = 2 then 1 else if j = 26 then 16 else
  if j = 886 then 602 else if j = 1606 then 833 else 0

private def valA (n : ℕ) : ℕ := phi n * row (2*n+1)
private def valB (n : ℕ) : ℕ := phi n * row (2*n)

private def good (n : ℕ) : Bool :=
  (recover (valB n) == 2*n) && ((readA (valA n) == n) &&
    (decide (1200 < n) || decide (valA n ≤ 129581128)))

private def above (n : ℕ) : Bool := decide (480 ≤ phi n)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1 : Band good 1 126 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_126 : Band good 126 251 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_251 : Band good 251 376 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_376 : Band good 376 501 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_501 : Band good 501 626 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_626 : Band good 626 751 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_751 : Band good 751 876 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_876 : Band good 876 1001 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1001 : Band good 1001 1126 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1126 : Band good 1126 1251 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1251 : Band good 1251 1376 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1376 : Band good 1376 1501 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1501 : Band good 1501 1626 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1626 : Band good 1626 1751 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1751 : Band good 1751 1876 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem good_1876 : Band good 1876 1951 :=
  Band.pack (by decide +kernel)

private theorem good_all : Band good 1 1951 :=
  (Band.join (Band.join (Band.join (Band.join good_1 good_126) (Band.join good_251 good_376)) (Band.join (Band.join good_501 good_626) (Band.join good_751 good_876))) (Band.join (Band.join (Band.join good_1001 good_1126) (Band.join good_1251 good_1376)) (Band.join (Band.join good_1501 good_1626) (Band.join good_1751 good_1876))))

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_1951 : Band above 1951 2191 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_2191 : Band above 2191 2431 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_2431 : Band above 2431 2671 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_2671 : Band above 2671 2911 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_2911 : Band above 2911 3151 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_3151 : Band above 3151 3391 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_3391 : Band above 3391 3631 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_3631 : Band above 3631 3871 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_3871 : Band above 3871 4111 :=
  Band.pack (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
private theorem above_4111 : Band above 4111 4300 :=
  Band.pack (by decide +kernel)

private theorem above_all : Band above 1951 4300 :=
  (Band.join (Band.join (Band.join (Band.join above_1951 above_2191) (Band.join above_2431 above_2671)) (Band.join (Band.join above_2911 above_3151) (Band.join above_3391 above_3631))) (Band.join above_3871 above_4111))

private lemma valA_eq (n : ℕ) (hn : 0 < n) (hb : n ≤ 1950) : valA n = A n := by
  rw [A, valA, phi_eq n hn (by omega), (row_spec n hb).2]

private lemma valB_eq (n : ℕ) (hn : 0 < n) (hb : n ≤ 1950) : valB n = B n := by
  rw [B, valB, phi_eq n hn (by omega), (row_spec n hb).1]

private lemma inverse (n : ℕ) (hn : 0 < n) (hb : n ≤ 1950) :
    recover (B n) = 2*n ∧ readA (A n) = n ∧ (1200 < n ∨ A n ≤ 129581128) := by
  have h := good_all n hn (by omega)
  simp only [good, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    valA_eq n hn hb, valB_eq n hn hb] at h
  exact h

theorem tail_height (n : ℕ) (hn : 1950 < n) : 480 ≤ n.totient := by
  by_cases h : n < 4300
  · have hh := above_all n hn h
    rwa [above, decide_eq_true_eq, phi_eq n (by omega) (by omega)] at hh
  by_contra! hm
  have he := height n
  have hu := Nat.pow_le_pow_left (show n.totient ≤ 479 by omega) 6
  have hv := Nat.pow_le_pow_left (show 4300 ≤ n by omega) 5
  omega

private theorem large (n : ℕ) (hn : 1950 < n) : 129581128 < B n := by
  have hp : 270024 ≤ Nat.primeCounting (n*(n-1)) := by
    have he : Nat.primeCounting (1950*(1950-1)) = 270024 := by
      rw [← (row_spec _ le_rfl).1]
      decide +kernel
    rw [← he]
    exact Nat.monotone_primeCounting (Nat.mul_le_mul hn.le (by omega))
  exact lt_of_lt_of_le (by decide : 129581128 < 480 * 270024)
    (Nat.mul_le_mul (tail_height n hn) hp)

private theorem monotone_cut (n : ℕ) : B n ≤ A n := by
  unfold A B
  rw [sq]
  exact Nat.mul_le_mul_left _ (Nat.monotone_primeCounting
    (Nat.mul_le_mul_left _ (Nat.sub_le ..)))

private theorem cutoff {m n : ℕ} (hm : 0 < m) (hm' : m ≤ 1200) (h : B n ≤ A m) :
    n ≤ 1950 := by
  have hu := (inverse m hm (by omega)).2.2.resolve_left (not_lt.mpr hm')
  exact le_of_not_gt fun hn => (large n hn).not_ge (h.trans hu)

/-- Clause (i), with the common factor of one half removed. -/
theorem separateA (m n : ℕ) (hm : 0 < m) (hm' : m ≤ 1200) (hn : 0 < n)
    (h : A m = A n) : m = n := by
  have hn' := cutoff hm hm' ((monotone_cut n).trans h.ge)
  exact (inverse m hm (by omega)).2.1.symm.trans
    ((congrArg readA h).trans (inverse n hn hn').2.1)

/-- Clause (ii) against every positive index. -/
theorem separateB (m n : ℕ) (hm : 0 < m) (hm' : m ≤ 1200) (hn : 0 < n)
    (h : B m = B n) : m = n := by
  have hn' := cutoff hm hm' (h.ge.trans (monotone_cut m))
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((inverse m hm (by omega)).1.symm.trans ((congrArg recover h).trans (inverse n hn hn').1))

/-- The complete list of coincidences between the two products when either
    index is at most 1200. -/
theorem cross (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmin : min m n ≤ 1200) :
    A m = B n ↔ (m = 1 ∧ n = 1) ∨ (m = 16 ∧ n = 13) ∨
      (m = 602 ∧ n = 443) ∨ (m = 833 ∧ n = 803) := by
  constructor
  · intro h
    have bounds : m ≤ 1950 ∧ n ≤ 1950 := by
      rcases min_le_iff.mp hmin with hx | hx
      · exact ⟨by omega, cutoff hm hx h.ge⟩
      · exact ⟨cutoff hn hx ((monotone_cut m).trans (h.le.trans (monotone_cut n))), by omega⟩
    have hd := (inverse m hm bounds.1).2.1
    simp only [readA, h, (inverse n hn bounds.2).1] at hd
    split_ifs at hd <;> omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      rw [← valA_eq _ (by decide) (by decide), ← valB_eq _ (by decide) (by decide)] <;>
      decide +kernel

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

/-- Cancel φ(g) before comparing the prime counts. The prime factors of a
    and b need not be disjoint from those of g. -/
theorem comparison (g a b : ℕ) (hg : 0 < g) (ha : 0 < a) (hab : a < b)
    (hc : a < b.totient) : B (g*a) < B (g*b) ∧ A (g*a) < A (g*b) := by
  have hlo : 2 ≤ g*b := by nlinarith
  have hle := Nat.mul_le_mul_left g hab.le
  have ht : (g*a).totient < (g*b).totient := by
    calc
      _ ≤ a * g.totient := totient_upper a g ha
      _ < b.totient * g.totient := Nat.mul_lt_mul_of_pos_right hc (Nat.totient_pos.mpr hg)
      _ = _ := Nat.mul_comm _ _
      _ ≤ _ := totient_lower b g hg
  have strict (x y : ℕ) (h : x ≤ y) (hy : 2 ≤ y) :
      (g*a).totient * Nat.primeCounting x < (g*b).totient * Nat.primeCounting y :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.monotone_primeCounting h))
      (Nat.mul_lt_mul_of_pos_right ht
        ((by decide : 0 < Nat.primeCounting 2).trans_le (Nat.monotone_primeCounting hy)))
  exact ⟨strict _ _ (Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1))
    (le_trans (by decide : 2 ≤ 2*1) (Nat.mul_le_mul hlo (by omega))),
    strict _ _ (Nat.pow_le_pow_left hle 2) (by nlinarith)⟩

/-- Any common scaling preserves this necessary restriction for collisions
    of either type, even beyond the checked initial segment. -/
theorem collision_window (g a b : ℕ) (hg : 0 < g) (ha : 0 < a) (hab : a < b)
    (h : B (g*a) = B (g*b) ∨ A (g*a) = A (g*b)) :
    1200 < g*a ∧ b.totient ≤ a ∧ 2*b^5 ≤ 243*a^6 := by
  have hφ : b.totient ≤ a := by
    by_contra! hn
    have hs := comparison g a b hg ha hab hn
    exact h.elim hs.1.ne hs.2.ne
  have hs : 1200 < g*a := by
    by_contra! hx
    have hb := Nat.mul_pos hg (ha.trans hab)
    have hl := (Nat.mul_lt_mul_of_pos_left hab hg).ne
    exact hl (h.elim (separateB _ _ (Nat.mul_pos hg ha) hx hb)
      (separateA _ _ (Nat.mul_pos hg ha) hx hb))
  exact ⟨hs, hφ, (height b).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hφ 6))⟩

end OMA.Paired

theorem OMA.solution : OMA.R_oeis_a263319_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m n _ hm hpos hn h
  exact OMA.Paired.separateB m n hpos hm hn h
