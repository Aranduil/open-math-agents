import OMAReductions.R_mo_273976_R1_H2_R2_H2_R1_H2_R1_H1_R1

-- Step mo-273976.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (finite Mersenne certificates and collision argument)
-- Credit: @nokiexow (statement)
-- Source: https://mathoverflow.net/questions/273976
-- Credit: @mfkrause (nilpotent-number reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/7691
-- Credit: @ordinarybob (collision condition), @josephabickel (odd prime exponents)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/144274
-- Source: https://lefttosolve.com/r/14515
-- Credit: @walterreade (exponent bound)
-- Source: https://lefttosolve.com/r/144651
-- Source: https://lefttosolve.com/r/168024
-- Credit: @BulletproofXXII (Lucas verifier and soundness), adapted via our A067874 certificate
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/116578
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/413351

/-! For each odd prime exponent in the interval we certify the stronger
squarefreeness statement. A collision of order at least three would supply
a square divisor. All numerical data are checked in the kernel. -/

namespace OMA.MersenneInterval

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
  factors : List ℕ

private def checkRow (known : List ℕ) (r : Row) : Bool :=
  verifyFactors known r.factors (2 ^ r.exponent - 1)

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
  ⟨151, 6, [2,3,5,5]⟩,
  ⟨157, 5, [2,2,3,13]⟩,
  ⟨163, 2, [2,3,3,3,3]⟩,
  ⟨167, 5, [2,83]⟩,
  ⟨173, 2, [2,2,43]⟩,
  ⟨179, 2, [2,89]⟩,
  ⟨181, 2, [2,2,3,3,5]⟩,
  ⟨191, 19, [2,5,19]⟩,
  ⟨193, 5, [2,2,2,2,2,2,3]⟩,
  ⟨223, 3, [2,3,37]⟩,
  ⟨227, 2, [2,113]⟩,
  ⟨233, 3, [2,2,2,29]⟩,
  ⟨239, 7, [2,7,17]⟩,
  ⟨257, 3, [2,2,2,2,2,2,2,2]⟩,
  ⟨263, 5, [2,131]⟩,
  ⟨271, 6, [2,3,3,3,5]⟩,
  ⟨283, 3, [2,3,47]⟩,
  ⟨307, 5, [2,3,3,17]⟩,
  ⟨311, 17, [2,5,31]⟩,
  ⟨317, 2, [2,2,79]⟩,
  ⟨331, 3, [2,3,5,11]⟩,
  ⟨337, 10, [2,2,2,2,3,7]⟩,
  ⟨353, 3, [2,2,2,2,2,11]⟩,
  ⟨379, 2, [2,3,3,3,7]⟩,
  ⟨383, 5, [2,191]⟩,
  ⟨397, 5, [2,2,3,3,11]⟩,
  ⟨421, 2, [2,2,3,5,7]⟩,
  ⟨431, 7, [2,5,43]⟩,
  ⟨439, 15, [2,3,73]⟩,
  ⟨457, 13, [2,2,2,3,19]⟩,
  ⟨569, 3, [2,2,2,71]⟩,
  ⟨599, 7, [2,13,23]⟩,
  ⟨617, 3, [2,2,2,7,11]⟩,
  ⟨683, 5, [2,11,31]⟩,
  ⟨787, 2, [2,3,131]⟩,
  ⟨821, 2, [2,2,5,41]⟩,
  ⟨877, 2, [2,2,3,73]⟩,
  ⟨1039, 3, [2,3,173]⟩,
  ⟨1097, 3, [2,2,2,137]⟩,
  ⟨1103, 5, [2,19,29]⟩,
  ⟨1223, 5, [2,13,47]⟩,
  ⟨1289, 6, [2,2,2,7,23]⟩,
  ⟨1297, 10, [2,2,2,2,3,3,3,3]⟩,
  ⟨1321, 13, [2,2,2,3,5,11]⟩,
  ⟨1423, 3, [2,3,3,79]⟩,
  ⟨1451, 2, [2,5,5,29]⟩,
  ⟨1571, 2, [2,5,157]⟩,
  ⟨1609, 7, [2,2,2,3,67]⟩,
  ⟨1627, 3, [2,3,271]⟩,
  ⟨1777, 5, [2,2,2,2,3,37]⟩,
  ⟨1913, 3, [2,2,2,239]⟩,
  ⟨1973, 2, [2,2,17,29]⟩,
  ⟨2089, 7, [2,2,2,3,3,29]⟩,
  ⟨2113, 5, [2,2,2,2,2,2,3,11]⟩,
  ⟨2351, 13, [2,5,5,47]⟩,
  ⟨2551, 6, [2,3,5,5,17]⟩,
  ⟨2677, 2, [2,2,3,223]⟩,
  ⟨2687, 5, [2,17,79]⟩,
  ⟨2713, 5, [2,2,2,3,113]⟩,
  ⟨2857, 11, [2,2,2,3,7,17]⟩,
  ⟨3391, 3, [2,3,5,113]⟩,
  ⟨3581, 2, [2,2,5,179]⟩,
  ⟨4049, 3, [2,2,2,2,11,23]⟩,
  ⟨4273, 5, [2,2,2,2,3,89]⟩,
  ⟨4481, 3, [2,2,2,2,2,2,2,5,7]⟩,
  ⟨4513, 7, [2,2,2,2,2,3,47]⟩,
  ⟨4657, 15, [2,2,2,2,3,97]⟩,
  ⟨5077, 2, [2,2,3,3,3,47]⟩,
  ⟨5419, 3, [2,3,3,7,43]⟩,
  ⟨6361, 19, [2,2,2,3,5,53]⟩,
  ⟨6451, 3, [2,3,5,5,43]⟩,
  ⟨7109, 2, [2,2,1777]⟩,
  ⟨7349, 2, [2,2,11,167]⟩,
  ⟨7451, 2, [2,5,5,149]⟩,
  ⟨7673, 3, [2,2,2,7,137]⟩,
  ⟨8191, 17, [2,3,3,5,7,13]⟩,
  ⟨8501, 7, [2,2,5,5,5,17]⟩,
  ⟨8539, 2, [2,3,1423]⟩,
  ⟨8707, 5, [2,3,1451]⟩,
  ⟨8779, 11, [2,3,7,11,19]⟩,
  ⟨8963, 2, [2,4481]⟩,
  ⟨9719, 17, [2,43,113]⟩,
  ⟨11177, 3, [2,2,2,11,127]⟩,
  ⟨11447, 5, [2,59,97]⟩,
  ⟨12329, 3, [2,2,2,23,67]⟩,
  ⟨12959, 7, [2,11,19,31]⟩,
  ⟨13049, 3, [2,2,2,7,233]⟩,
  ⟨13367, 5, [2,41,163]⟩,
  ⟨17093, 2, [2,2,4273]⟩,
  ⟨21487, 3, [2,3,3581]⟩,
  ⟨22247, 5, [2,7,7,227]⟩,
  ⟨23279, 7, [2,103,113]⟩,
  ⟨26099, 2, [2,13049]⟩,
  ⟨28571, 2, [2,5,2857]⟩,
  ⟨31981, 6, [2,2,3,5,13,41]⟩,
  ⟨44029, 6, [2,2,3,3,1223]⟩,
  ⟨59497, 15, [2,2,2,3,37,67]⟩,
  ⟨60889, 21, [2,2,2,3,43,59]⟩,
  ⟨65993, 3, [2,2,2,73,113]⟩,
  ⟨69431, 13, [2,5,53,131]⟩,
  ⟨71429, 2, [2,2,7,2551]⟩,
  ⟨79241, 3, [2,2,2,5,7,283]⟩,
  ⟨92737, 5, [2,2,2,2,2,2,3,3,7,23]⟩,
  ⟨131071, 3, [2,3,5,17,257]⟩,
  ⟨174763, 17, [2,3,3,7,19,73]⟩,
  ⟨178481, 3, [2,2,2,2,5,23,97]⟩,
  ⟨179951, 7, [2,5,5,59,61]⟩,
  ⟨195241, 11, [2,2,2,3,5,1627]⟩,
  ⟨195677, 2, [2,2,13,53,71]⟩,
  ⟨227489, 3, [2,2,2,2,2,7109]⟩,
  ⟨228479, 11, [2,71,1609]⟩,
  ⟨278557, 2, [2,2,3,139,167]⟩,
  ⟨344263, 6, [2,3,181,317]⟩,
  ⟨397073, 3, [2,2,2,2,13,23,83]⟩,
  ⟨483869, 2, [2,2,7,11,1571]⟩,
  ⟨521981, 2, [2,2,5,26099]⟩,
  ⟨524287, 3, [2,3,3,3,7,19,73]⟩,
  ⟨649657, 5, [2,2,2,3,3,7,1289]⟩,
  ⟨699053, 2, [2,2,174763]⟩,
  ⟨838631, 31, [2,5,13,6451]⟩,
  ⟨1238789, 2, [2,2,61,5077]⟩,
  ⟨1868569, 11, [2,2,2,3,13,53,113]⟩,
  ⟨2099863, 3, [2,3,3,43,2713]⟩,
  ⟨2298041, 13, [2,2,2,5,73,787]⟩,
  ⟨3415403, 2, [2,17,17,19,311]⟩,
  ⟨4285651, 2, [2,3,5,5,28571]⟩,
  ⟨5409427, 3, [2,3,11,11,7451]⟩,
  ⟨6994333, 6, [2,2,3,3,37,59,89]⟩,
  ⟨8060489, 3, [2,2,2,23,71,617]⟩,
  ⟨8583937, 7, [2,2,2,2,2,2,2,2,3,11177]⟩,
  ⟨13264529, 3, [2,2,2,2,31,47,569]⟩,
  ⟨19628971, 2, [2,3,5,73,8963]⟩,
  ⟨20394401, 3, [2,2,2,2,2,5,5,13,37,53]⟩,
  ⟨27977333, 2, [2,2,6994333]⟩,
  ⟨32456563, 3, [2,3,5409427]⟩,
  ⟨48544121, 3, [2,2,2,5,71,17093]⟩,
  ⟨64875199, 3, [2,3,877,12329]⟩,
  ⟨67254877, 2, [2,2,3,3,13,131,1097]⟩,
  ⟨88736771, 2, [2,5,17,521981]⟩,
  ⟨104827273, 5, [2,2,2,3,11,397073]⟩,
  ⟨105465631, 3, [2,3,5,263,13367]⟩,
  ⟨122440127, 5, [2,73,838631]⟩,
  ⟨164511353, 3, [2,2,2,41,59,8501]⟩,
  ⟨168513931, 2, [2,3,3,5,13,73,1973]⟩,
  ⟨174775259, 2, [2,7,7,83,21487]⟩,
  ⟨193707721, 59, [2,2,2,3,3,3,5,67,2677]⟩,
  ⟨202029703, 3, [2,3,7,79,60889]⟩,
  ⟨212885833, 11, [2,2,2,3,17,71,7349]⟩,
  ⟨224968241, 6, [2,2,2,2,5,7,31,12959]⟩,
  ⟨295985357, 2, [2,2,379,195241]⟩,
  ⟨616318177, 5, [2,2,2,2,2,3,37,167,1039]⟩,
  ⟨745988807, 5, [2,107,109,31981]⟩,
  ⟨2147483647, 7, [2,3,3,7,11,31,151,331]⟩,
  ⟨2550183799, 11, [2,3,83,83,103,599]⟩,
  ⟨2931542417, 3, [2,2,2,2,11,1913,8707]⟩,
  ⟨3145954663, 3, [2,3,3,174775259]⟩,
  ⟨6113571371, 2, [2,5,179,3415403]⟩,
  ⟨7175817973, 2, [2,2,3,3,3,193,344263]⟩,
  ⟨77158673929, 11, [2,2,2,3,3,3,7,73,699053]⟩,
  ⟨761838257287, 3, [2,3,3,29,67,2551,8539]⟩,
  ⟨1113491139767, 5, [2,79,821,8583937]⟩,
  ⟨2812085643403, 3, [2,3,3,3,7,379,19628971]⟩,
  ⟨3203431780337, 3, [2,2,2,2,59,421,8060489]⟩,
  ⟨5625767248687, 3, [2,3,3,13,37,53,139,193,457]⟩,
  ⟨5895671065241, 6, [2,2,2,5,11,151,88736771]⟩,
  ⟨7432339208719, 3, [2,3,101,278557,44029]⟩,
  ⟨9361973132609, 3, [2,2,2,2,2,2,19,73,105465631]⟩,
  ⟨11248342573613, 2, [2,2,2812085643403]⟩,
  ⟨11791342130483, 2, [2,5895671065241]⟩,
  ⟨28059810762433, 5, [2,2,2,2,2,2,3,41,53,67254877]⟩,
  ⟨37888318897441, 14, [2,2,2,2,2,3,5,11,7175817973]⟩,
  ⟨41024572597643, 2, [2,195677,104827273]⟩,
  ⟨114282372716711, 11, [2,5,11,23,29,41,167,227489]⟩,
  ⟨1066818132868207, 5, [2,3,71,113,181,122440127]⟩,
  ⟨19254501516307153, 5, [2,2,2,2,3,107,22247,168513931]⟩,
  ⟨341117531003194129, 13, [2,2,2,2,3,3,101,79241,295985357]⟩,
  ⟨572381836983566689, 11, [2,2,2,2,2,3,13,19,7673,3145954663]⟩,
  ⟨2305843009213693951, 37, [2,3,3,5,5,7,11,13,31,41,61,151,331,1321]⟩,
  ⟨13753593975618284111, 11, [2,5,224968241,6113571371]⟩,
  ⟨16910977804748891839, 3, [2,3,3,3,3,3,13,227,11791342130483]⟩,
  ⟨32032215596496435569, 3, [2,2,2,2,137,8779,59497,27977333]⟩,
  ⟨86656268566282183151, 11, [2,5,5,149,307,37888318897441]⟩,
  ⟨3976656429941438590393, 5, [2,2,2,3,103,149,4657,71429,32456563]⟩,
  ⟨5439042183600204290159, 11, [2,137,483869,41024572597643]⟩,
  ⟨57912614113275649087721, 6, [2,2,2,5,83,383,4049,11248342573613]⟩,
  ⟨870035986098720987332873, 3, [2,2,2,59,109,16910977804748891839]⟩,
  ⟨4114641232003272535381657, 10, [2,2,2,3,7,173,1238789,114282372716711]⟩,
  ⟨8235109336690846723986161, 15, [2,2,2,2,5,17,71,149,572381836983566689]⟩,
  ⟨13842607235828485645766393, 3, [2,2,2,97,1297,13753593975618284111]⟩,
  ⟨618970019642690137449562111, 3, [2,3,5,17,23,89,353,397,683,2113,2931542417]⟩,
  ⟨123876132205208335762278423601, 7, [2,2,2,2,3,3,3,5,5,139,4285651,19254501516307153]⟩,
  ⟨162259276829213363391578010288127, 3, [2,3,107,6361,69431,20394401,28059810762433]⟩,
  ⟨10350794431055162386718619237468234569, 3, [2,2,2,37,131,64875199,4114641232003272535381657]⟩,
  ⟨170141183460469231731687303715884105727, 43, [2,3,3,3,7,7,19,43,73,127,337,5419,92737,649657,77158673929]⟩
]

private def rows : List Row := [
  ⟨3, [7]⟩,
  ⟨5, [31]⟩,
  ⟨7, [127]⟩,
  ⟨11, [23,89]⟩,
  ⟨13, [8191]⟩,
  ⟨17, [131071]⟩,
  ⟨19, [524287]⟩,
  ⟨23, [47,178481]⟩,
  ⟨29, [233,1103,2089]⟩,
  ⟨31, [2147483647]⟩,
  ⟨37, [223,616318177]⟩,
  ⟨41, [13367,164511353]⟩,
  ⟨43, [431,9719,2099863]⟩,
  ⟨47, [2351,4513,13264529]⟩,
  ⟨53, [6361,69431,20394401]⟩,
  ⟨59, [179951,3203431780337]⟩,
  ⟨61, [2305843009213693951]⟩,
  ⟨67, [193707721,761838257287]⟩,
  ⟨71, [228479,48544121,212885833]⟩,
  ⟨73, [439,2298041,9361973132609]⟩,
  ⟨79, [2687,202029703,1113491139767]⟩,
  ⟨83, [167,57912614113275649087721]⟩,
  ⟨89, [618970019642690137449562111]⟩,
  ⟨97, [11447,13842607235828485645766393]⟩,
  ⟨101, [7432339208719,341117531003194129]⟩,
  ⟨103, [2550183799,3976656429941438590393]⟩,
  ⟨107, [162259276829213363391578010288127]⟩,
  ⟨109, [745988807,870035986098720987332873]⟩,
  ⟨113, [3391,23279,65993,1868569,1066818132868207]⟩,
  ⟨127, [170141183460469231731687303715884105727]⟩,
  ⟨131, [263,10350794431055162386718619237468234569]⟩,
  ⟨137, [32032215596496435569,5439042183600204290159]⟩,
  ⟨139, [5625767248687,123876132205208335762278423601]⟩,
  ⟨149, [86656268566282183151,8235109336690846723986161]⟩
]

set_option maxHeartbeats 800000 in
private theorem coverage :
    ∀ p : Fin 151, 3 ≤ p.val → p.val.Prime → p.val ∈ rows.map Row.exponent := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
private theorem checked : rows.all (checkRow (collectPrimes [] entries)) = true := by
  decide +kernel

private theorem interval {p : ℕ} (hi : p ≤ 150) (prime : p.Prime) (lo : 3 ≤ p) :
    Squarefree (2 ^ p - 1 : ℕ) := by
  obtain ⟨r, hr, e⟩ := List.mem_map.mp (coverage ⟨p, by omega⟩ lo prime)
  change r.exponent = p at e
  subst p
  have nz : 1 < (2 : ℕ) ^ r.exponent := one_lt_pow₀ (by decide) (by omega)
  exact verifyFactors_sound (collectPrimes_sound (by simp)) (by omega)
    (List.all_eq_true.mp checked r hr)

end OMA.MersenneInterval

theorem OMA.solution : OMA.R_mo_273976_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro p d q hi hp lo _hd hq _hne _hdvd _hb _hw hord hdvd
  have h := OMA.MersenneInterval.interval hi hp lo
  have hsq : q * q ∣ 2 ^ p - 1 := by
    rw [← sq]
    exact (pow_dvd_pow q (show 2 ≤ orderOf (q : ZMod d) by omega)).trans hdvd
  exact hq.ne_one (Nat.isUnit_iff.mp (h q hsq))
