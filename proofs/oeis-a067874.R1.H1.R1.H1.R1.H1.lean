import OMAReductions.R_oeis_a067874_R1_H1_R1_H1_R1

/-! Squarefree lower neighbours of primorials for primes in (101, 150]. -/

-- Step oeis-a067874.R1.H1.R1.H1.R1.H1
-- Credit: @charlesbreeze
-- Credit: Gemini Neon (screening and lower-neighbour proof), GPT-6 (computed certificates and Lean verification)
-- Credit: @divmxnd0x (OEIS statement, Griffin N. Macris conjecture)
-- Source: https://oeis.org/A067874
-- Credit: @BulletproofXXII (Lucas verifier and soundness lemmas adapted from R1)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/116578
-- Credit: @walterreade (interval reductions)
-- Source: https://lefttosolve.com/r/142743
-- Source: https://lefttosolve.com/r/167843

namespace OMA.S_oeis_a067874_R1_H1_R1_H1_R1_H1

/-! ### Lucas/Pratt Soundness Machinery (adapted from @BulletproofXXII, PR #116578) -/

private def powerMod (a m e : ℕ) : ℕ :=
  if e = 0 then 1 % m else
    let half := powerMod a m (e / 2)
    if e % 2 = 0 then (half * half) % m else (half * half * a) % m
termination_by e
decreasing_by omega

private theorem powerMod_modEq (a m e : ℕ) : powerMod a m e ≡ a ^ e [MOD m] := by
  rw [powerMod]
  split
  · next he => simpa only [he, pow_zero] using Nat.mod_modEq 1 m
  · next he =>
    have hhalf := powerMod_modEq a m (e / 2)
    simp only
    split
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) := by
        conv_lhs => rw [show e = e/2 + e/2 by omega]
        rw [pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans (hhalf.mul hhalf)
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) * a := by
        conv_lhs => rw [show e = (e/2 + e/2) + 1 by omega]
        rw [pow_succ, pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans ((hhalf.mul hhalf).mul (Nat.ModEq.refl _))
termination_by e
decreasing_by omega

private theorem powerMod_lt (a m e : ℕ) (hm : 0 < m) : powerMod a m e < m := by
  rw [powerMod]
  split
  · exact Nat.mod_lt _ hm
  · split <;> exact Nat.mod_lt _ hm

private theorem powerMod_iff (a m e : ℕ) (hm : 1 < m) :
    (a : ZMod m) ^ e = 1 ↔ powerMod a m e = 1 := by
  have hcast : (powerMod a m e : ZMod m) = (a : ZMod m) ^ e := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (powerMod_modEq a m e)
  rw [← hcast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (powerMod_lt a m e (by omega)), Nat.mod_eq_of_lt hm]

private theorem prime_dvd_list {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (h : q ∣ L.prod) : ∃ p ∈ L, q ∣ p := by
  induction L with
  | nil => exact (hq.not_dvd_one h).elim
  | cons p ps ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨r, hr, hd⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hd⟩

private structure PrimeEntry where
  p : ℕ
  witness : ℕ
  factors : List ℕ

private def verifyPrimeEntry (known : List ℕ) (e : PrimeEntry) : Bool :=
  if e.p ≤ 100 then decide e.p.Prime else
    decide (e.factors.prod = e.p - 1 ∧ powerMod e.witness e.p (e.p - 1) = 1) &&
      e.factors.all (fun q => decide (q ∈ known ∧ powerMod e.witness e.p ((e.p - 1) / q) ≠ 1))

private theorem verifyPrimeEntry_sound (known : List ℕ) (e : PrimeEntry)
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyPrimeEntry known e = true) : e.p.Prime := by
  unfold verifyPrimeEntry at hv
  split at hv
  · exact of_decide_eq_true hv
  · next hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    have hp : 1 < e.p := by omega
    refine lucas_primality e.p (e.witness : ZMod e.p) ((powerMod_iff _ _ _ hp).mpr hv.1.2) ?_
    intro q hq hd
    rw [← hv.1.1] at hd
    obtain ⟨r, hr, hqr⟩ := prime_dvd_list hq hd
    have hrec := hv.2 r hr
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hk r hrec.1)).mp hqr
    subst q
    exact fun h => hrec.2 ((powerMod_iff _ _ _ hp).mp h)

private def collectPrimes : List ℕ → List PrimeEntry → List ℕ
  | known, [] => known
  | known, e :: rest =>
      collectPrimes (if verifyPrimeEntry known e then e.p :: known else known) rest

private theorem collectPrimes_sound {known : List ℕ} {entries : List PrimeEntry}
    (hk : ∀ p ∈ known, Nat.Prime p) (p : ℕ) (hp : p ∈ collectPrimes known entries) : p.Prime := by
  induction entries generalizing known with
  | nil => exact hk p hp
  | cons e rest ih =>
    simp only [collectPrimes] at hp
    split at hp
    · next hv =>
      refine ih (fun q hq => ?_) hp
      rcases List.mem_cons.mp hq with rfl | hq
      · exact verifyPrimeEntry_sound known e hk hv
      · exact hk q hq
    · exact ih hk hp

private def verifyFactors (known factors : List ℕ) (n : ℕ) : Bool :=
  decide (factors.prod = n ∧ factors.Nodup) && factors.all (fun q => decide (q ∈ known))

private theorem verifyFactors_sound {known factors : List ℕ} {n : ℕ}
    (hk : ∀ q ∈ known, Nat.Prime q) (hn : n ≠ 0) (h : verifyFactors known factors n = true) :
    Squarefree n := by
  simp only [verifyFactors, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hp : ∀ q ∈ factors, Nat.Prime q := fun q hq => hk q (h.2 q hq)
  rw [Nat.squarefree_iff_nodup_primeFactorsList hn]
  exact (Nat.primeFactorsList_unique h.1.1 hp).nodup_iff.mp h.1.2

private structure LowerRow where
  p : ℕ
  factors : List ℕ

private def verifyLowerRow (known : List ℕ) (r : LowerRow) : Bool :=
  verifyFactors known r.factors (primorial r.p - 1)

private theorem verified_lower_band (entries : List PrimeEntry) (rows : List LowerRow)
    (lo hi : ℕ)
    (hv : rows.all (verifyLowerRow (collectPrimes [] entries)) = true)
    (hc : ∀ p : Fin (hi + 1), lo < p.val → p.val.Prime → p.val ∈ rows.map LowerRow.p)
    {p : ℕ} (hp : p.Prime) (hlo : lo < p) (hhi : p ≤ hi) :
    Squarefree (primorial p - 1) := by
  obtain ⟨r, hr, hrp⟩ := List.mem_map.mp (hc ⟨p, by omega⟩ hlo hp)
  have hrow := List.all_eq_true.mp hv r hr
  have hknown : ∀ q ∈ collectPrimes [] entries, Nat.Prime q :=
    collectPrimes_sound (by simp)
  have hgt : 1 < primorial p :=
    hp.one_lt.trans_le (Nat.le_of_dvd (primorial_pos p) hp.dvd_primorial)
  change r.p = p at hrp
  subst p
  exact verifyFactors_sound hknown (by omega) hrow


private def primeEntries : List PrimeEntry := [
  ⟨2, 0, []⟩,
  ⟨3, 0, []⟩,
  ⟨5, 0, []⟩,
  ⟨7, 0, []⟩,
  ⟨11, 0, []⟩,
  ⟨13, 0, []⟩,
  ⟨17, 0, []⟩,
  ⟨19, 0, []⟩,
  ⟨23, 0, []⟩,
  ⟨29, 0, []⟩,
  ⟨31, 0, []⟩,
  ⟨37, 0, []⟩,
  ⟨41, 0, []⟩,
  ⟨43, 0, []⟩,
  ⟨47, 0, []⟩,
  ⟨53, 0, []⟩,
  ⟨59, 0, []⟩,
  ⟨61, 0, []⟩,
  ⟨67, 0, []⟩,
  ⟨71, 0, []⟩,
  ⟨73, 0, []⟩,
  ⟨79, 0, []⟩,
  ⟨83, 0, []⟩,
  ⟨89, 0, []⟩,
  ⟨103, 5, [2,3,17]⟩,
  ⟨107, 2, [2,53]⟩,
  ⟨109, 6, [2,2,3,3,3]⟩,
  ⟨113, 3, [2,2,2,2,7]⟩,
  ⟨131, 2, [2,5,13]⟩,
  ⟨137, 3, [2,2,2,17]⟩,
  ⟨149, 2, [2,2,37]⟩,
  ⟨157, 5, [2,2,3,13]⟩,
  ⟨163, 2, [2,3,3,3,3]⟩,
  ⟨173, 2, [2,2,43]⟩,
  ⟨179, 2, [2,89]⟩,
  ⟨191, 19, [2,5,19]⟩,
  ⟨193, 5, [2,2,2,2,2,2,3]⟩,
  ⟨199, 3, [2,3,3,11]⟩,
  ⟨211, 2, [2,3,5,7]⟩,
  ⟨223, 3, [2,3,37]⟩,
  ⟨227, 2, [2,113]⟩,
  ⟨229, 6, [2,2,3,19]⟩,
  ⟨233, 3, [2,2,2,29]⟩,
  ⟨251, 6, [2,5,5,5]⟩,
  ⟨271, 6, [2,3,3,3,5]⟩,
  ⟨277, 5, [2,2,3,23]⟩,
  ⟨283, 3, [2,3,47]⟩,
  ⟨307, 5, [2,3,3,17]⟩,
  ⟨311, 17, [2,5,31]⟩,
  ⟨347, 2, [2,173]⟩,
  ⟨359, 7, [2,179]⟩,
  ⟨397, 5, [2,2,3,3,11]⟩,
  ⟨401, 3, [2,2,2,2,5,5]⟩,
  ⟨421, 2, [2,2,3,5,7]⟩,
  ⟨461, 2, [2,2,5,23]⟩,
  ⟨487, 3, [2,3,3,3,3,3]⟩,
  ⟨499, 7, [2,3,83]⟩,
  ⟨523, 2, [2,3,3,29]⟩,
  ⟨613, 2, [2,2,3,3,17]⟩,
  ⟨617, 3, [2,2,2,7,11]⟩,
  ⟨641, 3, [2,2,2,2,2,2,2,5]⟩,
  ⟨647, 5, [2,17,19]⟩,
  ⟨673, 5, [2,2,2,2,2,3,7]⟩,
  ⟨719, 11, [2,359]⟩,
  ⟨743, 5, [2,7,53]⟩,
  ⟨751, 3, [2,3,5,5,5]⟩,
  ⟨797, 2, [2,2,199]⟩,
  ⟨953, 3, [2,2,2,7,17]⟩,
  ⟨967, 5, [2,3,7,23]⟩,
  ⟨1033, 5, [2,2,2,3,43]⟩,
  ⟨1283, 2, [2,641]⟩,
  ⟨1373, 2, [2,2,7,7,7]⟩,
  ⟨1481, 3, [2,2,2,5,37]⟩,
  ⟨1699, 3, [2,3,283]⟩,
  ⟨1783, 10, [2,3,3,3,3,11]⟩,
  ⟨1867, 2, [2,3,311]⟩,
  ⟨2161, 23, [2,2,2,2,3,3,3,5]⟩,
  ⟨2273, 3, [2,2,2,2,2,71]⟩,
  ⟨2467, 2, [2,3,3,137]⟩,
  ⟨2731, 3, [2,3,5,7,13]⟩,
  ⟨2963, 2, [2,1481]⟩,
  ⟨3313, 10, [2,2,2,2,3,3,23]⟩,
  ⟨3769, 7, [2,2,2,3,157]⟩,
  ⟨4337, 3, [2,2,2,2,271]⟩,
  ⟨4507, 2, [2,3,751]⟩,
  ⟨4621, 2, [2,2,3,5,7,11]⟩,
  ⟨4813, 2, [2,2,3,401]⟩,
  ⟨4871, 11, [2,5,487]⟩,
  ⟨4993, 5, [2,2,2,2,2,2,2,3,13]⟩,
  ⟨5077, 2, [2,2,3,3,3,47]⟩,
  ⟨6199, 3, [2,3,1033]⟩,
  ⟨7121, 3, [2,2,2,2,5,89]⟩,
  ⟨9521, 3, [2,2,2,2,5,7,17]⟩,
  ⟨9829, 10, [2,2,3,3,3,7,13]⟩,
  ⟨11969, 3, [2,2,2,2,2,2,11,17]⟩,
  ⟨13913, 3, [2,2,2,37,47]⟩,
  ⟨15649, 11, [2,2,2,2,2,3,163]⟩,
  ⟨18257, 5, [2,2,2,2,7,163]⟩,
  ⟨19681, 11, [2,2,2,2,2,3,5,41]⟩,
  ⟨22877, 2, [2,2,7,19,43]⟩,
  ⟨23057, 5, [2,2,2,2,11,131]⟩,
  ⟨23497, 5, [2,2,2,3,11,89]⟩,
  ⟨25301, 3, [2,2,5,5,11,23]⟩,
  ⟨27241, 17, [2,2,2,3,5,227]⟩,
  ⟨29033, 3, [2,2,2,19,191]⟩,
  ⟨37049, 6, [2,2,2,11,421]⟩,
  ⟨58067, 2, [2,29033]⟩,
  ⟨58979, 2, [2,37,797]⟩,
  ⟨60761, 6, [2,2,2,5,7,7,31]⟩,
  ⟨61979, 2, [2,7,19,233]⟩,
  ⟨74099, 2, [2,37049]⟩,
  ⟨85453, 2, [2,2,3,7121]⟩,
  ⟨105533, 2, [2,2,7,3769]⟩,
  ⟨117959, 7, [2,58979]⟩,
  ⟨121523, 2, [2,60761]⟩,
  ⟨139721, 15, [2,2,2,5,7,499]⟩,
  ⟨142067, 2, [2,251,283]⟩,
  ⟨150067, 2, [2,3,3,3,7,397]⟩,
  ⟨153763, 2, [2,3,7,7,523]⟩,
  ⟨166357, 5, [2,2,3,3,4621]⟩,
  ⟨247547, 2, [2,13,9521]⟩,
  ⟨287393, 5, [2,2,2,2,2,7,1283]⟩,
  ⟨295201, 23, [2,2,2,2,2,3,3,5,5,41]⟩,
  ⟨387187, 5, [2,3,47,1373]⟩,
  ⟨464537, 3, [2,2,2,58067]⟩,
  ⟨609403, 3, [2,3,47,2161]⟩,
  ⟨664243, 2, [2,3,149,743]⟩,
  ⟨737017, 10, [2,2,2,3,7,41,107]⟩,
  ⟨1117769, 3, [2,2,2,139721]⟩,
  ⟨1212877, 2, [2,2,3,3,7,4813]⟩,
  ⟨1284823, 5, [2,3,3,3,3,7,11,103]⟩,
  ⟨1372621, 2, [2,2,3,5,22877]⟩,
  ⟨1515509, 2, [2,2,223,1699]⟩,
  ⟨1547437, 2, [2,2,3,11,19,617]⟩,
  ⟨2235539, 2, [2,1117769]⟩,
  ⟨2580703, 5, [2,3,17,25301]⟩,
  ⟨3031019, 2, [2,1515509]⟩,
  ⟨4599659, 2, [2,7,53,6199]⟩,
  ⟨4715201, 3, [2,2,2,2,2,2,5,5,7,421]⟩,
  ⟨8757851, 2, [2,5,5,71,2467]⟩,
  ⟨15098753, 3, [2,2,2,2,2,2,2,117959]⟩,
  ⟨17515703, 5, [2,8757851]⟩,
  ⟨17688409, 13, [2,2,2,3,737017]⟩,
  ⟨17697077, 2, [2,2,29,41,61,61]⟩,
  ⟨21871237, 2, [2,2,3,131,13913]⟩,
  ⟨28679429, 2, [2,2,59,121523]⟩,
  ⟨67066171, 10, [2,3,5,2235539]⟩,
  ⟨130433761, 7, [2,2,2,2,2,3,3,3,5,109,277]⟩,
  ⟨217594957, 2, [2,2,3,109,166357]⟩,
  ⟨234120779, 2, [2,5077,23057]⟩,
  ⟨310795531, 3, [2,3,5,17,609403]⟩,
  ⟨389144999, 11, [2,11,17688409]⟩,
  ⟨655989247, 6, [2,3,3,3,11,47,23497]⟩,
  ⟨670661711, 11, [2,5,67066171]⟩,
  ⟨919312313, 5, [2,2,2,173,664243]⟩,
  ⟨2000181751, 3, [2,3,5,5,5,7,17,73,307]⟩,
  ⟨2579533279, 3, [2,3,7,43,523,2731]⟩,
  ⟨2623956989, 2, [2,2,655989247]⟩,
  ⟨10172884549, 6, [2,2,3,59,3313,4337]⟩,
  ⟨17853900409, 13, [2,2,2,3,3,193,1284823]⟩,
  ⟨20412713609, 3, [2,2,2,7,7,347,150067]⟩,
  ⟨504290746951, 3, [2,3,5,5,23,31,4715201]⟩,
  ⟨2463838256443, 2, [2,3,23,17853900409]⟩,
  ⟨9171938624503, 3, [2,3,61,18257,1372621]⟩,
  ⟨10856671777669, 6, [2,2,3,19,71,670661711]⟩,
  ⟨16174070880197, 2, [2,2,23,67,2623956989]⟩,
  ⟨20962699238647, 5, [2,3,3,3,11,47,79,967,9829]⟩,
  ⟨33637693242743, 5, [2,67,211,461,2580703]⟩,
  ⟨148564988949859, 2, [2,3,13,23,67,4993,247547]⟩,
  ⟨245652323403761, 6, [2,2,2,2,5,7,13,43,647,1212877]⟩,
  ⟨448045542064369, 11, [2,2,2,2,3,3,1783,4507,387187]⟩,
  ⟨2718987378107653, 5, [2,2,3,3,29,11969,217594957]⟩,
  ⟨53836523233421347, 3, [2,3,3,11,23,1867,74099,85453]⟩,
  ⟨157980170878833673, 5, [2,2,2,3,3,19,229,504290746951]⟩,
  ⟨567840892706882863, 3, [2,3,41,17697077,130433761]⟩,
  ⟨141929971892850488111, 7, [2,5,1547437,9171938624503]⟩,
  ⟨363248604073444896641, 3, [2,2,2,2,2,2,2,5,23,2273,10856671777669]⟩,
  ⟨364235297758479811711, 3, [2,3,3,5,27241,148564988949859]⟩,
  ⟨631863288829340326933, 2, [2,2,3,2579533279,20412713609]⟩,
  ⟨2179491624440669379847, 3, [2,3,363248604073444896641]⟩,
  ⟨188573541523110659271203, 2, [2,7,11,17,109,109,3031019,2000181751]⟩,
  ⟨2345476528134511293575297, 3, [2,2,2,2,2,2,2,29,631863288829340326933]⟩,
  ⟨3903552776732446839822199, 3, [2,3,7,743,1373,234120779,389144999]⟩,
  ⟨4938679937132087522704219, 2, [2,3,3,11,19681,153763,287393,28679429]⟩,
  ⟨13991128678227301652750227, 2, [2,3,11,11,199,613,157980170878833673]⟩,
  ⟨20988504343363646127926611, 3, [2,3,3,5,107,2179491624440669379847]⟩,
  ⟨97957120305761011573774669, 2, [2,2,3,3,3,61,919312313,16174070880197]⟩,
  ⟨1990306319033789834578659797297, 5, [2,2,2,2,7,29,59,89,191,211,953,61979,105533,464537]⟩,
  ⟨4948626474214096948642213863754187837657, 3, [2,2,2,310795531,1990306319033789834578659797297]⟩
]


private def lowerRows : List LowerRow := [
  ⟨103, [15649,142067,4599659,2345476528134511293575297]⟩,
  ⟨107, [17515703,21871237,2463838256443,2718987378107653]⟩,
  ⟨109, [719,2963,33637693242743,3903552776732446839822199]⟩,
  ⟨113, [295201,567840892706882863,188573541523110659271203]⟩,
  ⟨127, [15098753,53836523233421347,4938679937132087522704219]⟩,
  ⟨131, [10172884549,141929971892850488111,364235297758479811711]⟩,
  ⟨137, [20962699238647,245652323403761,13991128678227301652750227]⟩,
  ⟨139, [4871,20988504343363646127926611,97957120305761011573774669]⟩,
  ⟨149, [673,448045542064369,4948626474214096948642213863754187837657]⟩
]

private theorem lowerRows_coverage :
    ∀ p : Fin 151, 101 < p.val → p.val.Prime → p.val ∈ lowerRows.map LowerRow.p := by
  decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 20000 in
private theorem lowerRows_verified :
    lowerRows.all (verifyLowerRow (collectPrimes [] primeEntries)) = true := by
  decide +kernel

end OMA.S_oeis_a067874_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a067874_R1_H1_R1_H1_R1.H1 := by
  intro p q hhi hp hlo hq _hdummy hdvd
  have hsq : Squarefree (primorial p - 1) :=
    OMA.S_oeis_a067874_R1_H1_R1_H1_R1_H1.verified_lower_band
      OMA.S_oeis_a067874_R1_H1_R1_H1_R1_H1.primeEntries
      OMA.S_oeis_a067874_R1_H1_R1_H1_R1_H1.lowerRows
      101 150
      OMA.S_oeis_a067874_R1_H1_R1_H1_R1_H1.lowerRows_verified
      OMA.S_oeis_a067874_R1_H1_R1_H1_R1_H1.lowerRows_coverage
      hp hlo hhi
  exact hq.ne_one (Nat.isUnit_iff.mp (hsq q hdvd))
