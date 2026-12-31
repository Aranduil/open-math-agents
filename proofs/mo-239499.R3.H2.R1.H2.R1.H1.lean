import OMAReductions.R_mo_239499_R3_H2_R1_H2_R1

-- Step mo-239499.R3.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (bounded repeated prime exclusion and certificate data)
-- Credit: @bmander (statement)
-- Source: https://mathoverflow.net/questions/239499
-- Credit: @ordinarybob (R3 prime-power reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/130893
-- Credit: @TexanJimBo (signed gcd reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/51a5bfd447ada75102abd3d188c3adf5378da6f6/reductions/mo-239499.R3.H2.R1.lean
-- Credit: @walterreade (bounded cofactor)
-- Source: https://lefttosolve.com/r/151265
-- Credit: @BulletproofXXII (Lucas verifier and soundness)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/116578
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413351
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413545

/-! The 28 possible exponents d all satisfy 2^d + 1 = c * S, with
0 < c ≤ 25 and S squarefree. Thus even p > 25 suffices. -/

namespace OMA.SmallCofactor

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

private structure Row where
  exponent : ℕ
  extra : ℕ
  factors : List ℕ

private def checkRow (known : List ℕ) (r : Row) : Bool :=
  decide (0 < r.extra ∧ r.extra ≤ 25 ∧ 2^r.exponent + 1 = r.extra * r.factors.prod) &&
  verifyFactors known r.factors r.factors.prod

private def entries : List PrimeEntry := [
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
  ⟨97, 0, []⟩,
  ⟨101, 2, [2,2,5,5]⟩,
  ⟨103, 5, [2,3,17]⟩,
  ⟨107, 2, [2,53]⟩,
  ⟨109, 6, [2,2,3,3,3]⟩,
  ⟨113, 3, [2,2,2,2,7]⟩,
  ⟨127, 3, [2,3,3,7]⟩,
  ⟨131, 2, [2,5,13]⟩,
  ⟨137, 3, [2,2,2,17]⟩,
  ⟨139, 2, [2,3,23]⟩,
  ⟨149, 2, [2,2,37]⟩,
  ⟨157, 5, [2,2,3,13]⟩,
  ⟨167, 5, [2,83]⟩,
  ⟨173, 2, [2,2,43]⟩,
  ⟨179, 2, [2,89]⟩,
  ⟨181, 2, [2,2,3,3,5]⟩,
  ⟨191, 19, [2,5,19]⟩,
  ⟨197, 2, [2,2,7,7]⟩,
  ⟨227, 2, [2,113]⟩,
  ⟨229, 6, [2,2,3,19]⟩,
  ⟨241, 7, [2,2,2,2,3,5]⟩,
  ⟨251, 6, [2,5,5,5]⟩,
  ⟨269, 2, [2,2,67]⟩,
  ⟨277, 5, [2,2,3,23]⟩,
  ⟨283, 3, [2,3,47]⟩,
  ⟨293, 2, [2,2,73]⟩,
  ⟨313, 10, [2,2,2,3,13]⟩,
  ⟨337, 10, [2,2,2,2,3,7]⟩,
  ⟨349, 2, [2,2,3,29]⟩,
  ⟨353, 3, [2,2,2,2,2,11]⟩,
  ⟨397, 5, [2,2,3,3,11]⟩,
  ⟨409, 21, [2,2,2,3,17]⟩,
  ⟨431, 7, [2,5,43]⟩,
  ⟨457, 13, [2,2,2,3,19]⟩,
  ⟨499, 7, [2,3,83]⟩,
  ⟨503, 5, [2,251]⟩,
  ⟨521, 3, [2,2,2,5,13]⟩,
  ⟨569, 3, [2,2,2,71]⟩,
  ⟨593, 3, [2,2,2,2,37]⟩,
  ⟨601, 7, [2,2,2,3,5,5]⟩,
  ⟨661, 2, [2,2,3,5,11]⟩,
  ⟨683, 5, [2,11,31]⟩,
  ⟨709, 2, [2,2,3,59]⟩,
  ⟨727, 5, [2,3,11,11]⟩,
  ⟨733, 6, [2,2,3,61]⟩,
  ⟨953, 3, [2,2,2,7,17]⟩,
  ⟨1013, 3, [2,2,11,23]⟩,
  ⟨1049, 3, [2,2,2,131]⟩,
  ⟨1093, 5, [2,2,3,7,13]⟩,
  ⟨1181, 7, [2,2,5,59]⟩,
  ⟨1249, 7, [2,2,2,2,2,3,13]⟩,
  ⟨1297, 10, [2,2,2,2,3,3,3,3]⟩,
  ⟨1321, 13, [2,2,2,3,5,11]⟩,
  ⟨1381, 2, [2,2,3,5,23]⟩,
  ⟨1429, 6, [2,2,3,7,17]⟩,
  ⟨1433, 3, [2,2,2,179]⟩,
  ⟨1613, 3, [2,2,13,31]⟩,
  ⟨1657, 11, [2,2,2,3,3,23]⟩,
  ⟨1709, 3, [2,2,7,61]⟩,
  ⟨1801, 11, [2,2,2,3,3,5,5]⟩,
  ⟨1951, 3, [2,3,5,5,13]⟩,
  ⟨2113, 5, [2,2,2,2,2,2,3,11]⟩,
  ⟨2341, 7, [2,2,3,3,5,13]⟩,
  ⟨2371, 2, [2,3,5,79]⟩,
  ⟨2503, 3, [2,3,3,139]⟩,
  ⟨2621, 2, [2,2,5,131]⟩,
  ⟨2663, 5, [2,11,11,11]⟩,
  ⟨3061, 6, [2,2,3,3,5,17]⟩,
  ⟨3121, 7, [2,2,2,2,3,5,13]⟩,
  ⟨3461, 2, [2,2,5,173]⟩,
  ⟨3517, 2, [2,2,3,293]⟩,
  ⟨3541, 7, [2,2,3,5,59]⟩,
  ⟨3761, 3, [2,2,2,2,5,47]⟩,
  ⟨3821, 3, [2,2,5,191]⟩,
  ⟨4637, 2, [2,2,19,61]⟩,
  ⟨5303, 5, [2,11,241]⟩,
  ⟨5419, 3, [2,3,3,7,43]⟩,
  ⟨5581, 6, [2,2,3,3,5,31]⟩,
  ⟨5861, 3, [2,2,5,293]⟩,
  ⟨6037, 5, [2,2,3,503]⟩,
  ⟨8101, 6, [2,2,3,3,3,3,5,5]⟩,
  ⟨8191, 17, [2,3,3,5,7,13]⟩,
  ⟨8681, 15, [2,2,2,5,7,31]⟩,
  ⟨9463, 3, [2,3,19,83]⟩,
  ⟨9929, 3, [2,2,2,17,73]⟩,
  ⟨10169, 3, [2,2,2,31,41]⟩,
  ⟨10607, 5, [2,5303]⟩,
  ⟨12973, 14, [2,2,3,23,47]⟩,
  ⟨13669, 6, [2,2,3,17,67]⟩,
  ⟨14449, 22, [2,2,2,2,3,7,43]⟩,
  ⟨15727, 3, [2,3,2621]⟩,
  ⟨19603, 2, [2,3,3,3,3,11,11]⟩,
  ⟨21841, 11, [2,2,2,2,3,5,7,13]⟩,
  ⟨23609, 6, [2,2,2,13,227]⟩,
  ⟨26317, 6, [2,2,3,3,17,43]⟩,
  ⟨30269, 3, [2,2,7,23,47]⟩,
  ⟨37853, 2, [2,2,9463]⟩,
  ⟨38767, 5, [2,3,7,13,71]⟩,
  ⟨46889, 3, [2,2,2,5861]⟩,
  ⟨49477, 11, [2,2,3,7,19,31]⟩,
  ⟨51481, 17, [2,2,2,3,3,5,11,13]⟩,
  ⟨51503, 5, [2,11,2341]⟩,
  ⟨54001, 11, [2,2,2,2,3,3,3,5,5,5]⟩,
  ⟨63913, 13, [2,2,2,3,2663]⟩,
  ⟨75707, 2, [2,37853]⟩,
  ⟨76511, 7, [2,5,7,1093]⟩,
  ⟨83761, 11, [2,2,2,2,3,5,349]⟩,
  ⟨101653, 5, [2,2,3,43,197]⟩,
  ⟨109097, 3, [2,2,2,13,1049]⟩,
  ⟨131101, 17, [2,2,3,5,5,19,23]⟩,
  ⟨148471, 3, [2,3,5,7,7,101]⟩,
  ⟨157649, 3, [2,2,2,2,59,167]⟩,
  ⟨160969, 11, [2,2,2,3,19,353]⟩,
  ⟨174763, 17, [2,3,3,7,19,73]⟩,
  ⟨174877, 5, [2,2,3,13,19,59]⟩,
  ⟨178481, 3, [2,2,2,2,5,23,97]⟩,
  ⟨181549, 6, [2,2,3,3,3,41,41]⟩,
  ⟨192817, 5, [2,2,2,2,3,3,13,103]⟩,
  ⟨246241, 11, [2,2,2,2,2,3,3,3,3,5,19]⟩,
  ⟨268501, 6, [2,2,3,5,5,5,179]⟩,
  ⟨279073, 10, [2,2,2,2,2,3,3,3,17,19]⟩,
  ⟨281651, 6, [2,5,5,43,131]⟩,
  ⟨312709, 7, [2,2,3,11,23,103]⟩,
  ⟨384773, 3, [2,2,29,31,107]⟩,
  ⟨500177, 3, [2,2,2,2,43,727]⟩,
  ⟨525313, 5, [2,2,2,2,2,2,2,2,2,2,3,3,3,19]⟩,
  ⟨567863, 5, [2,499,569]⟩,
  ⟨2796203, 5, [2,23,89,683]⟩,
  ⟨3456749, 3, [2,2,31,61,457]⟩,
  ⟨4327489, 7, [2,2,2,2,2,2,3,3,11,683]⟩,
  ⟨5521693, 5, [2,2,3,11,59,709]⟩,
  ⟨7416361, 11, [2,2,2,3,3,3,3,3,5,7,109]⟩,
  ⟨12112549, 6, [2,2,3,7,41,3517]⟩,
  ⟨12968821, 2, [2,2,3,3,5,109,661]⟩,
  ⟨15152453, 11, [2,2,7,41,67,197]⟩,
  ⟨15358129, 7, [2,2,2,2,3,53,6037]⟩,
  ⟨29247661, 14, [2,2,3,3,5,13,29,431]⟩,
  ⟨29491321, 17, [2,2,2,3,5,53,4637]⟩,
  ⟨34110701, 15, [2,2,5,5,13,19,1381]⟩,
  ⟨42875177, 3, [2,2,2,41,67,1951]⟩,
  ⟨43249589, 3, [2,2,31,41,47,181]⟩,
  ⟨45008489, 6, [2,2,2,7,41,19603]⟩,
  ⟨47392381, 6, [2,2,3,3,5,7,29,1297]⟩,
  ⟨107367629, 3, [2,2,29,113,8191]⟩,
  ⟨148587949, 6, [2,2,3,3,61,71,953]⟩,
  ⟨184481113, 15, [2,2,2,3,37,83,2503]⟩,
  ⟨231769777, 5, [2,2,2,2,3,7,37,103,181]⟩,
  ⟨536903681, 7, [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,29,113]⟩,
  ⟨586477649, 3, [2,2,2,2,53,181,3821]⟩,
  ⟨1326700741, 13, [2,2,3,5,17,17,76511]⟩,
  ⟨2559066073, 15, [2,2,2,3,19,67,83761]⟩,
  ⟨4999465853, 3, [2,2,31,71,567863]⟩,
  ⟨5585522857, 5, [2,2,2,3,17,71,192817]⟩,
  ⟨7484047069, 10, [2,2,3,47,283,46889]⟩,
  ⟨19707683773, 5, [2,2,3,7,7,7,17,281651]⟩,
  ⟨40388473189, 10, [2,2,3,3,7,29,73,75707]⟩,
  ⟨104399276341, 6, [2,2,3,5,59,29491321]⟩,
  ⟨118750098349, 6, [2,2,3,3,7,73,101,63913]⟩,
  ⟨275415303169, 7, [2,2,2,2,2,2,2,2,2,2,3,3,3,3,19,174763]⟩,
  ⟨368140581013, 6, [2,2,3,61,12973,38767]⟩,
  ⟨415878438361, 17, [2,2,2,3,5,7,11,45008489]⟩,
  ⟨472287102421, 10, [2,2,3,5,7,17,31,41,71,733]⟩,
  ⟨667055378149, 6, [2,2,3,61,251,1049,3461]⟩,
  ⟨1759217765581, 6, [2,2,3,3,3,5,11,31,41,43,5419]⟩,
  ⟨3630105520141, 6, [2,2,3,5,11,269,397,51503]⟩,
  ⟨4981857697937, 5, [2,2,2,2,7,7,127,337,148471]⟩,
  ⟨5415624023749, 6, [2,2,3,17,23,89,12968821]⟩,
  ⟨9739278030221, 3, [2,2,5,17,17,67,2371,10607]⟩,
  ⟨70334392823809, 19, [2,2,2,2,2,2,2,2,2,2,2,2,3,23,89,2796203]⟩,
  ⟨108140989558681, 17, [2,2,2,3,3,5,13,683,1433,23609]⟩,
  ⟨140737471578113, 3, [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,47,178481]⟩,
  ⟨649301712182209, 13, [2,2,2,2,2,2,3,3,3,3,73,15727,109097]⟩,
  ⟨1801439824104653, 3, [2,2,31,53,157,601,1613,1801]⟩,
  ⟨9444732965601851473921, 23, [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,5,7,13,19,37,73,109]⟩
]

private def rows : List Row := [
  ⟨38, 1, [5,229,457,525313]⟩,
  ⟨42, 1, [5,13,29,113,1429,14449]⟩,
  ⟨46, 1, [5,277,1013,1657,30269]⟩,
  ⟨50, 25, [5,41,101,8101,268501]⟩,
  ⟨54, 1, [5,13,37,109,246241,279073]⟩,
  ⟨58, 1, [5,107367629,536903681]⟩,
  ⟨62, 1, [5,5581,8681,49477,384773]⟩,
  ⟨66, 1, [5,13,397,2113,312709,4327489]⟩,
  ⟨70, 5, [5,29,41,113,7416361,47392381]⟩,
  ⟨74, 1, [5,149,593,184481113,231769777]⟩,
  ⟨78, 13, [5,13,53,157,313,1249,1613,3121,21841]⟩,
  ⟨82, 1, [5,10169,181549,12112549,43249589]⟩,
  ⟨86, 1, [5,173,101653,500177,1759217765581]⟩,
  ⟨90, 5, [5,13,37,41,61,109,181,1321,54001,29247661]⟩,
  ⟨94, 1, [5,3761,7484047069,140737471578113]⟩,
  ⟨98, 1, [5,29,113,197,19707683773,4981857697937]⟩,
  ⟨102, 1, [5,13,137,409,953,3061,13669,26317,1326700741]⟩,
  ⟨106, 1, [5,15358129,586477649,1801439824104653]⟩,
  ⟨110, 5, [5,41,397,2113,415878438361,3630105520141]⟩,
  ⟨114, 1, [5,13,229,457,131101,160969,525313,275415303169]⟩,
  ⟨118, 1, [5,1181,3541,157649,174877,5521693,104399276341]⟩,
  ⟨122, 1, [5,733,1709,3456749,368140581013,667055378149]⟩,
  ⟨126, 1, [5,13,29,37,109,113,1429,14449,40388473189,118750098349]⟩,
  ⟨130, 5, [5,41,53,157,521,1613,51481,34110701,108140989558681]⟩,
  ⟨134, 1, [5,269,15152453,42875177,2559066073,9739278030221]⟩,
  ⟨138, 1, [5,13,277,1013,1657,30269,5415624023749,70334392823809]⟩,
  ⟨142, 1, [5,569,148587949,4999465853,5585522857,472287102421]⟩,
  ⟨146, 1, [5,293,9929,649301712182209,9444732965601851473921]⟩
]

set_option maxHeartbeats 800000 in
private theorem coverage :
    ∀ d : Fin 150, 38 ≤ d.val → d.val % 4 = 2 → d.val ∈ rows.map Row.exponent := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
private theorem checked : rows.all (checkRow (collectPrimes [] entries)) = true := by
  decide +kernel

private theorem exclude (d p : ℕ) (lo : 38 ≤ d) (hi : d < 150) (hd : d % 4 = 2)
    (hp : p.Prime) (hbig : 25 < p) (hdvd : p^2 ∣ 2^d + 1) : False := by
  obtain ⟨r, hr, e⟩ := List.mem_map.mp (coverage ⟨d, hi⟩ lo hd)
  change r.exponent = d at e
  subst d
  have h := List.all_eq_true.mp checked r hr
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpos, hsmall, hprod⟩, hv⟩ := h
  have hn : r.factors.prod ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at hprod
    exact Nat.succ_ne_zero _ hprod
  have hsf := verifyFactors_sound (collectPrimes_sound (by simp)) hn hv
  have hcop : p.Coprime r.extra :=
    hp.coprime_iff_not_dvd.mpr (fun hdiv => by have := Nat.le_of_dvd hpos hdiv; omega)
  rw [hprod] at hdvd
  have hsq : p^2 ∣ r.factors.prod := (hcop.pow_left 2).dvd_of_dvd_mul_left hdvd
  rw [sq] at hsq
  exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hsq))

end OMA.SmallCofactor

theorem OMA.solution : OMA.R_mo_239499_R3_H2_R1_H2_R1.H1 := by
  intro m hm hm8 d lo hd hdvd p hp hbig _ _ hsq _ _
  have hle := Nat.le_of_dvd (show 0 < (m - 1) / 2 by omega) hdvd
  exact OMA.SmallCofactor.exclude d p lo (by omega) hd hp (by omega) hsq
