import OMAReductions.R_oeis_a227908_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a227908.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a227908.R1.H2.R1.H2.R1.H1.R1
-- Credit: @huurou

namespace OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2

private def prodPow : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => prodPow k a * prodPow k (a + 2 ^ k)

private lemma dvd_prodPow : ∀ k a d : ℕ, a ≤ d → d < a + 2 ^ k → d ∣ prodPow k a := by
  intro k
  induction k with
  | zero =>
    intro a d h1 h2
    have : d = a := by omega
    subst this
    exact dvd_refl d
  | succ k ih =>
    intro a d h1 h2
    simp only [prodPow]
    by_cases h : d < a + 2 ^ k
    · exact dvd_mul_of_dvd_left (ih a d h1 h) _
    · apply dvd_mul_of_dvd_right (ih (a + 2 ^ k) d (by omega) _)
      rw [pow_succ] at h2
      omega

private lemma prime_of_coprime_sieve {x : ℕ} (hx2 : 2 ≤ x) (hxlt : x < 2048 * 2048)
    (hcop : Nat.Coprime x (prodPow 11 1)) : x.Prime := by
  by_contra hn
  have hm : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hn
  have hmle : x.minFac ≤ 2048 := by nlinarith
  have hdvd : x.minFac ∣ prodPow 11 1 :=
    dvd_prodPow 11 1 x.minFac hm.pos (by omega)
  have h1 : x.minFac ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (Nat.minFac_dvd x) hdvd
  exact hm.not_dvd_one h1

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else powModAux m fuel ((b * b) % m) (e / 2)
      (if e % 2 = 1 then (acc * b) % m else acc)

private def powMod (m a e : ℕ) : ℕ :=
  powModAux m 45 (a % m) e 1

private lemma natCast_mod_zmod {m d : ℕ} (hd : d ∣ m) (u : ℕ) :
    ((u % m : ℕ) : ZMod d) = (u : ZMod d) := by
  rcases hd with ⟨t, rfl⟩
  have h : u = u % (d * t) + d * (t * (u / (d * t))) := by
    have := (Nat.mod_add_div u (d * t)).symm
    linarith
  conv_rhs => rw [h]
  push_cast
  simp

private lemma powModAux_zmod (m d : ℕ) (hd : d ∣ m) :
    ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
      ((powModAux m fuel b e acc : ℕ) : ZMod d) = (acc : ZMod d) * (b : ZMod d) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by omega
    subst this
    simp [powModAux, natCast_mod_zmod hd]
  | succ fuel ih =>
    intro b e acc he
    by_cases he0 : e = 0
    · subst he0
      simp [powModAux, natCast_mod_zmod hd]
    · simp only [powModAux, he0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ] using he
      rw [ih _ _ _ hdiv]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte, natCast_mod_zmod hd, Nat.cast_mul]
        have heq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_mul, pow_two]
        ring
      · simp only [hodd, ↓reduceIte, natCast_mod_zmod hd, Nat.cast_mul]
        have heq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [heq, pow_mul, pow_two]

private lemma powMod_zmod (m d a e : ℕ) (hd : d ∣ m) (he : e < 2 ^ 45) :
    ((powMod m a e : ℕ) : ZMod d) = (a : ZMod d) ^ e := by
  unfold powMod
  rw [powModAux_zmod m d hd 45 (a % m) e 1 he]
  simp [natCast_mod_zmod hd]

private lemma prime_dvd_order {M : Type*} [Monoid M] (α : M) (N ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓN : ℓ ∣ N) (hpow : α ^ N = 1) (hne : α ^ (N / ℓ) ≠ 1) :
    ℓ ∣ orderOf α := by
  by_contra hnd
  have hcop : Nat.Coprime (orderOf α) ℓ := (hℓ.coprime_iff_not_dvd.mpr hnd).symm
  have hdN : orderOf α ∣ N := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hmul : N = ℓ * (N / ℓ) := (Nat.mul_div_cancel' hℓN).symm
  rw [hmul] at hdN
  have hdk : orderOf α ∣ N / ℓ := hcop.dvd_of_dvd_mul_left hdN
  exact hne (orderOf_dvd_iff_pow_eq_one.mp hdk)

private lemma prime_of_pocklington {N ℓ : ℕ} (hN1 : 1 < N) (hNlt : N < 2 ^ 45)
    (hℓ : ℓ.Prime) (hℓdvd : ℓ ∣ N - 1) (hsq : N < ℓ * ℓ)
    (hfermat : powMod N 2 (N - 1) = 1)
    (hcop : Nat.Coprime (powMod N 2 ((N - 1) / ℓ) - 1) N) : N.Prime := by
  by_contra hnotp
  have hd : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hddvd : N.minFac ∣ N := Nat.minFac_dvd N
  have hdsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotp
  have : Fact N.minFac.Prime := ⟨hd⟩
  have h2pow : ((2 : ℕ) : ZMod N.minFac) ^ (N - 1) = 1 := by
    have h := powMod_zmod N N.minFac 2 (N - 1) hddvd (by omega)
    rw [hfermat] at h
    simpa using h.symm
  have h2sub : ((2 : ℕ) : ZMod N.minFac) ^ ((N - 1) / ℓ) ≠ 1 := by
    intro heq
    set x := powMod N 2 ((N - 1) / ℓ)
    have hx_ne0 : x ≠ 0 := by
      intro hx0
      rw [hx0] at hcop
      simp at hcop
      omega
    have hx_cast : (x : ZMod N.minFac) = 1 := by
      dsimp only [x]
      rw [powMod_zmod N N.minFac 2 ((N - 1) / ℓ) hddvd
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
      exact heq
    have hsub_zero : ((x - 1 : ℕ) : ZMod N.minFac) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hx_ne0), hx_cast, Nat.cast_one, sub_self]
    have hd_sub : N.minFac ∣ x - 1 := (ZMod.natCast_eq_zero_iff (x - 1) N.minFac).mp hsub_zero
    have hd_one : N.minFac ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hd_sub hddvd
    exact hd.not_dvd_one hd_one
  have hℓord : ℓ ∣ orderOf (((2 : ℕ) : ZMod N.minFac)) :=
    prime_dvd_order _ (N - 1) ℓ hℓ hℓdvd h2pow h2sub
  have h2ne0 : ((2 : ℕ) : ZMod N.minFac) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod N.minFac) ^ (N - 1) = 0 := by
      rw [h0, zero_pow (by omega)]
    rw [h2pow] at this
    exact one_ne_zero this
  have hord_dvd : orderOf (((2 : ℕ) : ZMod N.minFac)) ∣ N.minFac - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one h2ne0)
  have hℓ_dvd_d : ℓ ∣ N.minFac - 1 := dvd_trans hℓord hord_dvd
  have hℓ_le : ℓ ≤ N.minFac - 1 := Nat.le_of_dvd (by have := hd.two_le; omega) hℓ_dvd_d
  have hℓ_lt : ℓ < N.minFac := by have := hd.two_le; omega
  nlinarith

private def checkOne (n p ℓ : ℕ) : Bool :=
  let q := 2 * n - p
  let r := (p - 1) ^ 2 + q ^ 2
  decide (2 ≤ p) && decide (p + 2 ≤ 2 * n) && decide (ℓ < 2048 * 2048) &&
  decide (r < 2 ^ 45) && decide (r < ℓ * ℓ) && ((r - 1) % ℓ == 0) &&
  (powMod r 2 (r - 1) == 1) &&
  (Nat.gcd (powMod r 2 ((r - 1) / ℓ) - 1) r == 1)

private def checkList : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | a, (p, ℓ) :: rest => checkOne a p ℓ && checkList (a + 1) rest

private def prodPQL : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 1
  | n, (p, ℓ) :: rest => (p * (2 * n - p) * ℓ) * prodPQL (n + 1) rest

private lemma sound_one (n p ℓ : ℕ) (hn : n ≤ 1001000)
    (hchk : checkOne n p ℓ = true)
    (hcop : Nat.Coprime (p * (2 * n - p) * ℓ) (prodPow 11 1)) :
    ∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ p' + q' = 2 * n ∧ ((p' - 1) ^ 2 + q' ^ 2).Prime := by
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hp2, hpn⟩, hℓlt⟩, hrlt⟩, hrsq⟩, hmod⟩, hfermat⟩, hgcd⟩
  set q := 2 * n - p
  set r := (p - 1) ^ 2 + q ^ 2
  have hcop_p : Nat.Coprime p (prodPow 11 1) :=
    Nat.Coprime.of_dvd_left (dvd_trans (dvd_mul_right p q) (dvd_mul_right (p * q) ℓ)) hcop
  have hcop_q : Nat.Coprime q (prodPow 11 1) :=
    Nat.Coprime.of_dvd_left (dvd_trans (dvd_mul_left q p) (dvd_mul_right (p * q) ℓ)) hcop
  have hcop_ℓ : Nat.Coprime ℓ (prodPow 11 1) :=
    Nat.Coprime.of_dvd_left (dvd_mul_left ℓ (p * q)) hcop
  have hp : p.Prime := prime_of_coprime_sieve hp2 (by omega) hcop_p
  have hq : q.Prime := prime_of_coprime_sieve (by omega) (by omega) hcop_q
  have hr1 : 1 < r := by
    have hq2 : 2 ≤ q := hq.two_le
    dsimp only [r]
    nlinarith
  have hℓ2 : 2 ≤ ℓ := by
    by_contra h
    have : ℓ ≤ 1 := by omega
    nlinarith
  have hℓ : ℓ.Prime := prime_of_coprime_sieve hℓ2 hℓlt hcop_ℓ
  have hr : r.Prime :=
    prime_of_pocklington hr1 hrlt hℓ (Nat.dvd_of_mod_eq_zero hmod) hrsq hfermat
      (Nat.coprime_iff_gcd_eq_one.mpr hgcd)
  exact ⟨p, q, hp, hq, by omega, hr⟩

private lemma sound_list (a : ℕ) (L : List (ℕ × ℕ))
    (ha : a + L.length ≤ 1001001)
    (hchk : checkList a L = true)
    (hcop : Nat.Coprime (prodPQL a L) (prodPow 11 1)) :
    ∀ n, a ≤ n → n < a + L.length →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime := by
  induction L generalizing a with
  | nil => intro n _ h2; simp at h2; omega
  | cons x rest ih =>
    rcases x with ⟨p, ℓ⟩
    simp only [checkList, Bool.and_eq_true, prodPQL, List.length_cons] at hchk hcop ha ⊢
    obtain ⟨h1, hrest⟩ := hchk
    have hcop_head : Nat.Coprime (p * (2 * a - p) * ℓ) (prodPow 11 1) :=
      Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hcop
    have hcop_rest : Nat.Coprime (prodPQL (a + 1) rest) (prodPow 11 1) :=
      Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hcop
    intro n hnlo hnhi
    by_cases hna : n = a
    · rw [hna]
      exact sound_one a p ℓ (by omega) h1 hcop_head
    · exact ih (a + 1) (by omega) hrest hcop_rest n (by omega) (by omega)

private def chunk0 : List (ℕ × ℕ) := [
  (82231, 3134353), (18911, 2248991), (2389, 3683527), (5347, 3904921), (7481, 2403487),
  (22349, 3166409), (18211, 2346431), (2687, 3531779), (3881, 2010401), (5413, 2404459),
  (5711, 2684299), (34721, 3480419), (17467, 3503627), (27941, 3975721), (8803, 3303343),
  (31741, 2001731), (247421, 2327641), (2339, 2148437), (68791, 2750999), (7211, 2005937),
  (12409, 2570011), (12721, 2959469), (7589, 2640863), (2677, 3948731), (6073, 2759453),
  (20639, 3061811), (9161, 2382169), (9403, 2180747), (9221, 2186837), (18143, 2243909),
  (13171, 3979021), (22751, 3742919), (6397, 2176547), (46831, 3138571), (13241, 2163101),
  (11719, 3262717), (11491, 3591793), (15887, 3674777), (9931, 3099497), (24373, 3954053),
  (10559, 3975827), (20641, 3219431), (3019, 3136603), (2591, 4173473), (5981, 2333069),
  (10141, 3176273), (143501, 2005331), (8837, 2500097), (57787, 4040161), (5783, 2633227),
  (24469, 2657329), (11071, 3466223), (33347, 2711549), (18541, 2017493), (2683, 2263381),
  (3449, 2501573), (59791, 1978981), (3499, 2571713), (10631, 3170543), (13033, 2176709),
  (2179, 2219773), (222311, 2804059), (3407, 2791123), (3967, 2380379), (7823, 2018671),
  (7499, 2047043), (46021, 2319077), (23813, 2297657), (18457, 2814841), (6841, 2700119),
  (3299, 3108199), (14771, 2402173), (4969, 3883951), (43961, 3511969), (3041, 3964381),
  (76231, 3550439), (8171, 2289349), (6829, 2034827), (18061, 4140767), (40283, 2235199),
  (6959, 2224567), (57241, 3148801), (18593, 2811623), (3511, 3525019), (14281, 2928559),
  (11909, 2289961), (33721, 3084833), (3109, 2424113), (3137, 2681387), (52313, 1973287),
  (5101, 3870721), (9431, 3153763), (10357, 3393809), (10321, 3730319), (3251, 2243551),
  (2861, 4006637), (16411, 3530099), (3257, 4155013), (20707, 3098939), (9241, 3860209)
]

private def chunk1 : List (ℕ × ℕ) := [
  (6581, 3776011), (4441, 2022331), (10069, 3896707), (30677, 2576113), (25541, 2375977),
  (2251, 2216887), (6131, 2502341), (2267, 2418421), (10597, 3320099), (10391, 3025163),
  (2111, 3581497), (75571, 2201489), (3767, 2319409), (10091, 2959097), (32083, 2938123),
  (15329, 3247133), (6691, 3665357), (2287, 3030953), (16187, 3028141), (42683, 2065897),
  (44281, 2842813), (9311, 2287529), (14323, 2948423), (34651, 3414121), (15401, 2479151),
  (3821, 2000153), (33331, 2587253), (7703, 2780243), (10331, 3159803), (9733, 3311587),
  (8111, 3854387), (70061, 2518501), (56437, 2022893), (16217, 2763287), (4493, 2676823),
  (4219, 3638917), (101771, 3764329), (2633, 2394913), (23917, 2353993), (38261, 2311151),
  (11171, 2012677), (45691, 2133433), (4493, 4026371), (5867, 3255683), (10711, 3916849),
  (25541, 2986723), (28181, 3514717), (23893, 2141569), (2927, 3803749), (3191, 3062963),
  (33619, 2573353), (149351, 2162057), (7547, 2065729), (13297, 2369489), (19181, 4113143),
  (3271, 2820889), (61561, 2687329), (30983, 3580901), (2617, 3085331), (4201, 2015861),
  (11969, 2092021), (6701, 3852631), (9337, 3061301), (17891, 2851973), (3911, 2403809),
  (9151, 3257069), (2111, 2535671), (24077, 2326319), (10267, 2751109), (8081, 3344287),
  (2069, 3252761), (182641, 3941837), (7793, 2665007), (2707, 4001119), (9421, 3091397),
  (8369, 2320709), (6271, 2907427), (2767, 3534449), (23741, 4150819), (5711, 2424157),
  (23539, 2178619), (60611, 2480281), (3089, 2727437), (4651, 2807969), (16823, 2302009),
  (2251, 4155997), (12241, 3034151), (7823, 2115433), (21481, 2144687), (15391, 2045357),
  (9521, 4027367), (2851, 2326141), (2143, 2285779), (2801, 2267141), (4441, 3791429),
  (6121, 2929207), (22511, 2207281), (3319, 2055199), (11437, 2937881), (4211, 2344439)
]

private def chunk2 : List (ℕ × ℕ) := [
  (18059, 3407609), (6451, 3628747), (10847, 3754973), (7901, 3424819), (6451, 3382373),
  (3491, 2381143), (30271, 2979421), (12829, 2502191), (30851, 2652941), (2851, 2170501),
  (6679, 2550689), (103841, 2755637), (10037, 2422939), (3697, 3546143), (68633, 3349777),
  (8521, 2567333), (34501, 2976697), (8117, 3763589), (8191, 2712377), (10513, 2617141),
  (29411, 2614691), (9281, 2778073), (10903, 2018167), (25307, 3746143), (5903, 2309023),
  (105211, 4020151), (33071, 3365111), (10267, 2530009), (13921, 2307059), (2153, 2002967),
  (4111, 3715589), (2161, 3266597), (6203, 2810909), (2741, 2398301), (22153, 2981387),
  (10589, 2022863), (21031, 3423899), (11197, 4071829), (12401, 2247373), (6521, 3063727),
  (3259, 2159023), (60821, 3857641), (2789, 2933279), (10831, 2086681), (5861, 2448883),
  (6971, 2000303), (5581, 2815447), (5507, 3021929), (2551, 3820759), (7873, 3288433),
  (17489, 3191759), (15271, 3861317), (10267, 3754823), (5651, 2337233), (3083, 3406181),
  (29131, 2752993), (23561, 2381147), (14827, 3656437), (15451, 2756119), (76031, 2809309),
  (11909, 3600941), (27961, 2971247), (10499, 2957399), (3881, 2248139), (23311, 2027021),
  (21179, 3069233), (47161, 2075539), (3019, 3880927), (43691, 2122451), (24611, 2306299),
  (14251, 2592677), (35201, 3952679), (6073, 3642631), (18121, 2956297), (3023, 2820889),
  (4079, 2880281), (4261, 2698277), (7919, 3090449), (6337, 2406709), (40693, 3167473),
  (15971, 3146659), (9811, 2129497), (3217, 2193959), (29537, 3354553), (16673, 2565593),
  (6829, 3946339), (184511, 4081601), (2153, 2859943), (29287, 2380439), (5591, 3014941),
  (21059, 1994977), (62011, 4184377), (17573, 3294769), (8147, 3616913), (11083, 3265393),
  (6449, 2319697), (3361, 2594143), (2083, 3282509), (3491, 2308609), (7603, 2538791)
]

private def chunk3 : List (ℕ × ℕ) := [
  (20521, 3465691), (131441, 3277471), (6827, 4007741), (71527, 3691801), (8501, 2098639),
  (8581, 2165231), (24391, 2135173), (48029, 2425429), (23581, 3972649), (6793, 2220151),
  (11069, 2760763), (5741, 2372999), (17569, 3551573), (2621, 2336251), (8291, 4042433),
  (10501, 2200711), (71711, 3185279), (21269, 3662311), (13297, 3777581), (16451, 3119407),
  (5651, 3130559), (8761, 2737067), (5849, 3046949), (2347, 3754391), (7963, 2188279),
  (10079, 4050703), (7561, 3751183), (8887, 3084797), (49031, 2091317), (67801, 2355151),
  (41911, 2133589), (6581, 2826073), (10069, 3576029), (17317, 3474677), (3671, 3206179),
  (2971, 2745011), (6691, 2620153), (5807, 2145617), (7351, 2388877), (27823, 3094859),
  (24659, 3354973), (13121, 2762533), (12073, 3066311), (33797, 2566327), (8011, 2546101),
  (11251, 3033073), (57131, 2573591), (4483, 2012159), (6427, 3713771), (2861, 2207677),
  (3889, 2710151), (8221, 4108913), (25097, 2200867), (29411, 2356091), (5923, 4101133),
  (50111, 2048953), (3881, 3820031), (7753, 2431987), (19181, 2860493), (5623, 2978411),
  (57349, 3472643), (87281, 3105539), (19139, 2867857), (2767, 3358661), (3761, 2338489),
  (7759, 2448311), (2221, 2601601), (3407, 2845363), (10711, 2028121), (55441, 3912439),
  (106949, 3434933), (34781, 2499311), (21169, 2947207), (8681, 2226547), (2143, 3799217),
  (10459, 3199613), (2531, 2799239), (3467, 3222763), (4051, 3764711), (13841, 2605769),
  (10639, 3890561), (132331, 3565879), (4523, 2009989), (5387, 2490599), (17341, 2266337),
  (11411, 3560537), (5441, 2902609), (18013, 3933343), (13487, 2989799), (6091, 3887111),
  (19231, 3207571), (45131, 3357791), (6427, 2710339), (6007, 3661561), (3923, 2211983),
  (3259, 2139563), (2281, 2678141), (2969, 2343889), (12491, 2688233), (16381, 2235239)
]

private def chunk4 : List (ℕ × ℕ) := [
  (3371, 3764339), (16091, 3311851), (12919, 3040997), (53717, 3065053), (26293, 3387697),
  (3019, 3085531), (6791, 2526401), (6047, 3649253), (8581, 3066263), (13553, 2238947),
  (13499, 2461021), (58411, 1980661), (5717, 3055567), (5347, 3472591), (15733, 2838137),
  (16091, 2859503), (34511, 4138943), (19543, 2173883), (40847, 2943797), (18743, 2398379),
  (6781, 2217643), (9041, 2150011), (3779, 2347183), (48271, 3458563), (14633, 2167933),
  (5279, 2265749), (28621, 2263741), (7529, 3978479), (3221, 3633083), (3463, 2981039),
  (25229, 2065493), (31151, 2140513), (11587, 2156369), (25031, 3127079), (14821, 4082489),
  (2269, 2019623), (21521, 3474619), (7757, 2234149), (11257, 4193971), (31643, 4079071),
  (11059, 3574313), (89821, 2256479), (28517, 2104913), (4297, 2902793), (3331, 2713079),
  (6359, 2748971), (67901, 3422011), (3169, 2617793), (15401, 2253833), (17791, 2132699),
  (17539, 1993591), (51971, 3727687), (11443, 2201431), (18307, 2183539), (38891, 2381749),
  (22229, 1983647), (98041, 2085367), (6653, 2209631), (13681, 2029843), (5953, 2104847),
  (18191, 2800643), (11681, 2067529), (5563, 2469457), (11981, 2434139), (9413, 3348853),
  (11239, 2420309), (52361, 2497109), (2069, 2841067), (8377, 2121367), (25841, 2565109),
  (2311, 2991523), (9601, 2537461), (5333, 3458503), (4861, 2888021), (83443, 2208697),
  (39821, 2423147), (6691, 2510537), (3733, 3431891), (17387, 3777611), (18973, 2673883),
  (13399, 2283493), (28151, 3349859), (8803, 3379487), (29761, 3446959), (26783, 2877191),
  (8941, 3439537), (25411, 2497301), (3533, 2544293), (5657, 2413783), (51631, 3242633),
  (23459, 3288113), (6271, 3415441), (4483, 2405591), (3347, 2931421), (22483, 2160017),
  (19471, 3250127), (165611, 3756059), (5179, 3818687), (25087, 2381287), (5351, 2254757)
]

private lemma chk0 : checkList 1000501 chunk0 = true := by decide +kernel
private lemma chk1 : checkList 1000601 chunk1 = true := by decide +kernel
private lemma chk2 : checkList 1000701 chunk2 = true := by decide +kernel
private lemma chk3 : checkList 1000801 chunk3 = true := by decide +kernel
private lemma chk4 : checkList 1000901 chunk4 = true := by decide +kernel

private lemma cop_all :
    Nat.gcd (prodPQL 1000501 chunk0 * prodPQL 1000601 chunk1 *
      prodPQL 1000701 chunk2 * prodPQL 1000801 chunk3 *
      prodPQL 1000901 chunk4) (prodPow 11 1) = 1 := by
  decide +kernel

end OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a227908_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hlo hhi _
  have hcop_all : Nat.Coprime
      (OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.prodPQL 1000501 OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.chunk0 *
       OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.prodPQL 1000601 OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.chunk1 *
       OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.prodPQL 1000701 OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.chunk2 *
       OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.prodPQL 1000801 OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.chunk3 *
       OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.prodPQL 1000901 OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.chunk4)
      (OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.prodPow 11 1) :=
    Nat.coprime_iff_gcd_eq_one.mpr OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.cop_all
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left] at hcop_all
  rcases hcop_all with ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩
  by_cases h0 : n < 1000601
  · exact OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.sound_list 1000501 _ (by decide)
      OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.chk0 hc0 n (by omega) (by change n < 1000501 + 100; omega)
  · by_cases h1 : n < 1000701
    · exact OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.sound_list 1000601 _ (by decide)
        OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.chk1 hc1 n (by omega) (by change n < 1000601 + 100; omega)
    · by_cases h2 : n < 1000801
      · exact OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.sound_list 1000701 _ (by decide)
          OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.chk2 hc2 n (by omega) (by change n < 1000701 + 100; omega)
      · by_cases h3 : n < 1000901
        · exact OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.sound_list 1000801 _ (by decide)
            OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.chk3 hc3 n (by omega) (by change n < 1000801 + 100; omega)
        · exact OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.sound_list 1000901 _ (by decide)
            OMA.Proof_oeis_a227908_R1_H2_R1_H2_R1_H1_R1_H2.chk4 hc4 n (by omega) (by change n < 1000901 + 100; omega)
