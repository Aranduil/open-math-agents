import OMAReductions.R_oeis_a095223_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Qnia28. Source: https://oeis.org/A095223
/-!
The greedy path cannot visit ANY index in [386,1228]. From F(385),
the far-jump sieve forces a multiple of 6 coprime to 385. Eliminate
the remaining 87 indices by proper factors and failed Fermat tests.
No primality assertion about a subsequent jump is needed.
-/
namespace FibGap1228

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9035b9a44376ff040f9373a0eab04887623308fa/proofs/oeis-a095223.R1.H2.R1.H2.R1.H1.lean
-- Adapted from @BAIPIAOKER's finite path, using only the Lucas rows needed
-- to reach 385. See also @ErwinTxp #387964, @jdehorty, #384582 and
-- @chrisneeley #368139. Reductions by @perturbedmuffin and @walterreade.
open Nat (fib)

private def walk (n b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, t => ((walk n b h (t/16))^16 * b^(t%16)) % n

private lemma unfold_walk (n b h t : ℕ) (ht : t < 16^h) :
    (walk n b h t : ZMod n) = (b : ZMod n)^t := by
  induction h generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [this,walk]
  | succ h ih =>
    rw [pow_succ] at ht
    rw [walk, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ (by omega),
        ← pow_mul, ← pow_add, show t/16*16+t%16=t by omega]

private lemma walk_lt (n b h t : ℕ) (hn : 1 < n) : walk n b h t < n := by
  cases h with
  | zero => exact hn
  | succ h => exact Nat.mod_lt _ (by omega)

-- A row records the witness and a complete factorization of the return time.
private def table : List (ℕ × List ℕ) := [
  (2, [2, 5, 13]),
  (13, [2, 5, 5, 47]),
  (11, [2, 2, 3, 7, 19]),
  (13, [2, 3, 79, 89]),
  (3, [2, 3, 3, 11]),
  (5, [2, 2, 2, 2, 3, 3, 199]),
  (2, [2, 3, 3, 5, 11, 11]),
  (5, [2, 11, 31, 10891]),
  (5, [2, 7427663]),
  (11, [2, 2, 2, 2, 2, 2, 2, 2, 3]),
  (6, [2, 3, 3, 5, 19, 41]),
  (7, [2, 2, 2, 2, 3, 3, 769, 70111]),
  (5, [2, 2, 2, 2, 2, 2, 3]),
  (2, [2, 2, 5, 5]),
  (2, [2, 2, 3, 3, 3, 7]),
  (3, [2, 2, 2, 2, 757]),
  (3, [2, 3, 13, 17]),
  (5, [2, 3, 1327]),
  (7, [2, 7963, 12113]),
  (19, [2, 2, 2, 2, 2, 3, 7, 192911639]),
  (2, [2, 3, 37, 43]),
  (5, [2, 2, 2, 2, 2, 2, 2, 3, 17, 17]),
  (3, [2, 3, 3, 5, 110977]),
  (10, [2, 2, 2, 2, 3, 7]),
  (3, [2, 3, 3, 7, 337]),
  (10, [2, 2, 2, 3, 7, 9547, 42463, 9987931, 129636621409]),
  (17, [2, 5, 13, 83, 101, 193, 88184065169146226689917197593]),
  (3, [2, 2, 2, 29]),
  (2, [2, 5, 7, 7]),
  (7, [2, 5, 5, 491]),
  (5, [2, 24551]),
  (13, [2, 2, 2, 3, 5, 11]),
  (3, [2, 3, 1321]),
  (3, [2, 2, 2, 2, 2, 2, 7927]),
  (5, [2, 3, 7, 17, 29]),
  (2, [2, 7, 20707, 507329]),
  (11, [2, 2, 2, 2, 3, 3, 7]),
  (2, [2, 2, 3, 59]),
  (2, [2, 13, 17]),
  (5, [2, 443]),
  (3, [2, 3, 19, 887]),
  (5, [2, 17, 101119]),
  (3, [2, 2, 2, 2, 23, 3438047]),
  (13, [2, 2, 2, 2, 3, 37, 709, 1265201297]),
  (2, [2, 7, 1009, 147073662443, 1593121229961649]),
  (2, [2, 2, 11, 23, 31, 47, 233, 49103, 3309809014010967324463646809883]),
  (2, [2, 2, 3, 3, 71]),
  (2, [2, 3, 3, 2557]),
  (13, [2, 2, 2, 3, 3, 3, 59, 61, 46027]),
  (2, [2, 2, 73]),
  (2, [2, 293]),
  (5, [2, 587, 35780653369]),
  (6, [2, 2, 3, 47, 42006487055207]),
  (2, [2, 3, 23]),
  (7, [2, 3, 3, 3, 3, 5, 59]),
  (3, [2, 2, 2, 7, 23, 139, 47791]),
  (2, [2, 5, 5, 8556118313]),
  (5, [2, 2, 2, 2, 2, 3, 7]),
  (2, [2, 2, 673]),
  (6, [2, 3, 3, 3, 5]),
  (2, [2, 2, 31, 53, 271, 2693]),
  (5, [2, 3, 4796265317]),
  (3, [2, 2, 2, 2, 28777591903]),
  (11, [2, 2, 2, 2, 3, 5, 5, 5, 31, 1321, 427805915651, 460441470449]),
  (5, [2, 3, 17]),
  (3, [2, 3, 19, 103]),
  (13, [2, 5, 11743]),
  (2, [2, 3, 3, 3, 7]),
  (2, [2, 3, 7, 379, 117431, 23691658699136749, 48399065879853793134824948094001]),
  (3, [2, 2, 2, 13, 5483, 65380237500626931684447493766238298396130976116662136393356231]),
  (2, [2, 2741]),
  (2, [2, 2, 5, 137]),
  (3, [2, 2, 2, 17]),
  (3, [2, 3, 5, 641, 35339, 13861136777, 6940873106131487721794912784891536605920367]),
  (3, [2, 2, 2, 2, 2, 2, 2, 5]),
  (2, [2, 17669]),
  (2, [2, 2, 7, 631]),
  (3, [2, 3, 3, 5, 7]),
  (3, [2, 2, 2, 1732642097]),
  (3, [2, 2, 2, 2, 419, 258449]),
  (2, [2, 11, 19]),
  (3, [2, 2, 2, 2, 29, 557]),
  (2, [2, 2, 139]),
  (2, [2, 3, 23]),
  (3, [2, 3, 3, 3, 17, 17, 19, 22075972199, 1060349565233931434396571281]),
  (7, [2, 7, 12149, 129793]),
  (2, [2, 2, 3037]),
  (2, [2, 2, 3, 11, 23]),
  (7, [2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 13]),
  (11, [2, 2, 2, 2, 5, 7, 7, 31, 61, 61, 4813, 37699, 12923969957]),
  (2, [2, 2, 3, 401]),
  (3, [2, 2, 2, 2, 5, 5]),
  (3, [2, 3, 61, 103]),
  (5, [2, 3, 17]),
  (2, [2, 2, 11867, 272267]),
  (2, [2, 17, 349]),
  (2, [2, 2, 3, 29]),
  (2, [2, 136133]),
  (2, [2, 2, 34033]),
  (7, [2, 2, 2, 2, 3, 709]),
  (2, [2, 2, 3, 59]),
  (6, [2, 3, 3, 139, 461, 1513568410787, 141881863810472010275909397587800087889596582349135235393167]),
  (2, [2, 2, 5, 23]),
  (2, [2, 245681, 3080353]),
  (3, [2, 2, 2, 2, 5, 37, 83]),
  (10, [2, 2, 2, 2, 2, 3, 11, 2917]),
  (5, [2, 2, 3, 3, 3, 3, 3, 3]),
  (5, [2, 73, 106759, 2001933625897, 40623158341191817991, 111929914494958091047]),
  (6, [2, 3, 3, 3, 3, 659]),
  (2, [2, 7, 47]),
  (5, [2, 2, 2, 3, 3, 3, 38453, 241027]),
  (2, [2, 2, 9613]),
  (2, [2, 2, 3, 3, 3, 89]),
  (2, [2, 3, 17, 17, 139]),
  (23, [2, 5, 4062315834119181799]),
  (3, [2, 3, 3, 89, 854957, 2965971007]),
  (2, [2, 2, 23, 9293]),
  (2, [2, 2, 23, 101]),
  (2, [2, 2, 5, 5]),
  (5, [2, 3, 3, 3, 3, 3, 6102821]),
  (3, [2, 2, 5, 23, 13267]),
  (3, [2, 3, 3, 11, 67]),
  (5, [2, 3, 23, 16151419, 50217651893]),
  (7, [2, 3, 3, 897301]),
  (7, [2, 2, 3, 3, 5, 5, 997]),
  (7, [2, 2, 3, 83]),
  (2, [2, 2, 12554412973]),
  (2, [2, 2, 3, 1046201081]),
  (3, [2, 2, 2, 5, 17, 1538531]),
  (6, [2, 5, 7, 31, 709]),
  (21, [2, 2, 2, 2, 3, 3, 5, 733, 62459, 245987179021379, 15884668200357589534393472747563726051828556695568348657]),
  (6, [2, 2, 3, 61]),
  (6, [2, 11, 17, 167]),
  (5, [2, 83]),
  (2, [2, 2381, 51656274469]),
  (3, [2, 2, 5, 7, 17]),
  (2, [2, 2, 3, 3, 79, 18163247]),
  (5, [2, 41, 359, 617]),
  (7, [2, 179]),
  (2, [2, 89]),
  (3, [2, 2, 2, 7, 11]),
  (3, [2, 2, 2, 2, 14939, 181039, 22540586388529541, 16285432086311177202816597031]),
  (2, [2, 7, 11, 97]),
  (5, [2, 2, 2, 2, 2, 3]),
  (3, [2, 3, 11, 13, 211]),
  (2, [2, 3, 5, 7]),
  (2, [2, 2, 5, 16183, 247391, 281509]),
  (3, [2, 3, 3, 29, 31]),
  (7, [2, 5, 11, 13, 173]),
  (2, [2, 2, 43]),
  (6, [2, 2, 3, 23459]),
  (2, [2, 37, 317]),
  (2, [2, 2, 79]),
  (13, [2, 3, 3, 5, 2231357, 6190199, 13100356249069]),
  (2, [2, 2, 43, 12973]),
  (14, [2, 2, 3, 23, 47]),
  (7, [2, 7, 442157]),
  (2, [2, 2, 11, 13, 773]),
  (2, [2, 2, 193]),
  (5, [2, 2, 2, 2, 2, 2, 3]),
  (2, [2, 2, 3, 11, 79, 4957, 253433]),
  (2, [2, 2, 3, 7, 59]),
  (3, [2, 2, 2, 79, 401]),
  (2, [2, 5, 13])]

private def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
private def book := small ++ table.map (fun r => r.2.prod + 1)

private def certificateDepth (k : ℕ) : ℕ :=
  if k < 16 ^ 48 then 48 else 72

set_option maxRecDepth 4096 in
private lemma checks : ∀ r ∈ table,
    let k := r.2.prod
    0 < k ∧ k < 16 ^ certificateDepth k ∧ walk (k+1) r.1 (certificateDepth k) k = 1 ∧
    ∀ q ∈ r.2, q ∈ book ∧ walk (k+1) r.1 (certificateDepth k) (k/q) ≠ 1 := by
  decide +kernel

private lemma prime (p : ℕ) (h : p ∈ book) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases List.mem_append.mp h with hm|hm
    · exact (by decide +kernel : ∀ n ∈ small, Nat.Prime n) _ hm
    obtain ⟨⟨a,L⟩,hr,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hp,hs,he,hq⟩ := checks (a,L) hr
    change 0 < L.prod at hp
    apply lucas_primality (L.prod+1) (a : ZMod (L.prod+1))
    · rw [Nat.add_sub_cancel, ← unfold_walk _ _ (certificateDepth L.prod) _ hs,he,Nat.cast_one]
    intro q primeq dvd
    rw [Nat.add_sub_cancel] at dvd ⊢
    obtain ⟨r,hr',hqr⟩ := (Prime.dvd_prod_iff primeq.prime).mp dvd
    have rp := ih r (Nat.lt_succ_of_le (Nat.le_of_dvd hp (List.dvd_prod hr'))) (hq r hr').1
    have hmem : q ∈ L := ((Nat.prime_dvd_prime_iff_eq primeq rp).mp hqr).symm ▸ hr'
    intro eq
    rw [← unfold_walk _ _ (certificateDepth L.prod) _ ((Nat.div_le_self _ _).trans_lt hs),
      ← Nat.cast_one (R := ZMod (L.prod+1)),ZMod.natCast_eq_natCast_iff'] at eq
    apply (hq q hmem).2
    have hn := Nat.succ_lt_succ hp
    simpa only [Nat.mod_eq_of_lt (walk_lt _ _ _ _ hn), Nat.mod_eq_of_lt hn] using eq

private def gaps : List (ℕ × ℕ) := [(2, 4), (4, 5), (5, 6), (6, 7), (7, 12), (12, 13), (13, 18), (18, 19), (19, 24), (24, 25), (25, 36), (36, 49), (49, 180), (180, 211), (211, 276), (276, 325), (325, 372), (372, 385)]
private def factors : List ℕ := [2,3,5,7,11,13,29,37,43,53,59,73,89,101,103,149,179,181,199,227,233,277,331,359,521,607,787,1361,1597,1907,6257,6709,8689,10369,21481,99251,239441,36823771,429718981,4405291409,1030142028151,184236592132584877,505471005740691524853293621]

-- A single base suffices for the differences with no divisor in the pool.
private lemma fermatTwo (n : ℕ) (hn : 2 < n) (bound : n - 1 < 16 ^ 214)
    (fails : walk n 2 214 (n - 1) ≠ 1) : ¬ n.Prime := by
  intro hp
  let : Fact n.Prime := ⟨hp⟩
  have baseNonzero : (2 : ZMod n) ≠ 0 := by
    intro eq
    have dvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa only [Nat.cast_two] using eq)
    exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) dvd)
  have power : ((2 : ℕ) : ZMod n) ^ (n - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one baseNonzero
  rw [← unfold_walk n 2 214 _ bound, ← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff'] at power
  exact fails (by
    have h₁ : 1 < n := by omega
    simpa only [Nat.mod_eq_of_lt (walk_lt _ _ _ _ h₁), Nat.mod_eq_of_lt h₁] using power)

set_option maxRecDepth 4096 in
private theorem path : ∀ e ∈ gaps,
    2 ≤ e.1 ∧
    (∀ k ∈ List.range' (e.1+1) (e.2-e.1-1),
      let n := fib k - fib e.1
      n < 2 ∨ (∃ d ∈ factors, 2 ≤ d ∧ d < n ∧ d ∣ n) ∨
        (2 < n ∧ n - 1 < 16 ^ 214 ∧ walk n 2 214 (n - 1) ≠ 1)) ∧
    (fib e.2 - fib e.1) ∈ book ∧ e.2 ≤ 385 ∧
    (e.2 < 385 → ∃ s ∈ gaps, s.1 = e.2) := by
  decide +kernel

private def Step (x y : ℕ) := IsLeast {z : ℕ | (∃ k, fib k = z) ∧ (z-x).Prime} y

private theorem nextIndex (e : ℕ × ℕ) (he : e ∈ gaps) {y : ℕ}
    (h : Step (fib e.1) y) :
    y = fib 385 ∨ ∃ s ∈ gaps, y = fib s.1 := by
  obtain ⟨lo, skip, hp, hi, link⟩ := path e he
  obtain ⟨k, rfl⟩ := h.1.1
  have hk := (Nat.fib_lt_fib lo).mp (Nat.lt_of_sub_pos h.1.2.pos)
  have hj : e.2 ≤ k := by
    by_contra! hlt
    have mem : k ∈ List.range' (e.1+1) (e.2-e.1-1) := by
      rw [List.mem_range']
      exact ⟨k-(e.1+1),by omega,by rw [one_mul]; omega⟩
    rcases skip k mem with bad | ⟨d, _, hd, hs, dv⟩ | ⟨hn, bound, fails⟩
    · exact bad.not_ge h.1.2.two_le
    · exact Nat.not_prime_of_dvd_of_lt dv hd hs h.1.2
    · exact fermatTwo _ hn bound fails h.1.2
  have eq := le_antisymm (h.2 ⟨⟨_,rfl⟩,prime _ hp⟩) (Nat.fib_mono hj)
  rw [eq]
  rcases hi.eq_or_lt with last | prev
  · exact .inl (congrArg fib last)
  obtain ⟨s, hs, es⟩ := link prev
  exact .inr ⟨s, hs, congrArg fib es.symm⟩

private def divisors : List ℕ := [3, 7, 43, 47, 53, 71, 79, 97, 103, 863, 1087, 2207, 2729, 3911, 4967, 5059, 5479, 11927, 34963, 40123]

set_option maxRecDepth 4096 in
private theorem checkFar : ∀ t : Fin 140,
    let k := 390 + 6*t.val
    let n := fib k - fib 385
    Nat.gcd 385 k ≤ 2 →
      (∃ p ∈ divisors, 2 ≤ p ∧ p < n ∧ p ∣ n) ∨
      (2 < n ∧ n - 1 < 16 ^ 214 ∧ walk n 2 214 (n - 1) ≠ 1) := by
  decide +kernel

private theorem skip385 {k : ℕ} (hp : (fib k - fib 385).Prime) : 1228 < k := by
  have localBad : ∀ d ∈ ([1,2,4] : List ℕ), ¬ (fib (385+d) - fib 385).Prime := by
    have cert : ∀ d ∈ ([1,2,4] : List ℕ),
        let n := fib (385+d) - fib 385
        ∃ p ∈ [2, fib 193], 2 ≤ p ∧ p < n ∧ p ∣ n := by decide +kernel
    intro d hd
    obtain ⟨p, _, h₁, h₂, h₃⟩ := cert d hd
    exact Nat.not_prime_of_dvd_of_lt h₃ h₁ h₂
  obtain ⟨lo, odd, mod3, cop⟩ :=
    OMA.R_oeis_a095223_R1.far_jump_sieve (by decide) hp localBad
  have h3 : 3 ∣ k := by by_contra h; exact (by decide : ¬ 3 ∣ 385) (mod3.mpr h)
  by_contra! hi
  obtain ⟨t, rfl⟩ : ∃ t : Fin 140, k = 390 + 6*t.val :=
    ⟨⟨(k-390)/6, by omega⟩, by simp only; omega⟩
  rcases checkFar t cop with ⟨p, _, h₁, h₂, h₃⟩ | ⟨hn, bound, fails⟩
  · exact Nat.not_prime_of_dvd_of_lt h₃ h₁ h₂ hp
  · exact fermatTwo _ hn bound fails hp

private theorem after385 {y : ℕ} (h : Step (fib 385) y) : fib 1228 < y := by
  obtain ⟨k, eq⟩ := h.1.1
  have hp := h.1.2
  rw [← eq] at hp ⊢
  exact (Nat.fib_lt_fib (by decide : 2 ≤ 1228)).mpr (skip385 hp)

private theorem reach {x : ℕ} (r : Relation.ReflTransGen Step 1 x) :
    fib 1228 < x ∨ x = fib 385 ∨ ∃ e ∈ gaps, x = fib e.1 := by
  induction r with
  | refl => exact .inr (.inr ⟨(2,4),by decide,rfl⟩)
  | @tail x y _ h ih =>
    rcases ih with high | eq | ⟨e, he, eq⟩
    · exact .inl (high.trans (Nat.lt_of_sub_pos h.1.2.pos))
    · exact .inl (after385 (eq ▸ h))
    · exact .inr (nextIndex e he (eq ▸ h))

end FibGap1228

open FibGap1228 in
theorem OMA.solution : OMA.R_oeis_a095223_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro i lo hi _ hr _
  have low := Nat.fib_mono hi
  have high := (Nat.fib_lt_fib (by decide : 2 ≤ 385)).mpr (show 385 < i by omega)
  rcases reach hr with gt | eq | ⟨e, he, eq⟩
  · exact (gt.not_ge low).elim
  · exact (high.ne eq.symm).elim
  · have bound : ∀ e ∈ gaps, e.1 ≤ 385 := by decide
    exact (high.not_ge (eq.trans_le (Nat.fib_mono (bound e he)))).elim
