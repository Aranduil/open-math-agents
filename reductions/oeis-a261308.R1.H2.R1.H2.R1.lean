import OMAReductions.R_oeis_a261308_R1_H2_R1

-- Reduction oeis-a261308.R1.H2.R1.H2.R1 of step oeis-a261308.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

open OMA.S_oeis_a261308

namespace OMA.R_oeis_a261308_R1_H2_R1_H2_R1

-- Let T = i + a i. Until the next zero a unit drop preserves T, and
-- a drop by g > 1 subtracts g - 1 from T. The corresponding candidate
-- 8*T+7 is the one studied in M. F. Hasler, Rowland-Cloitre type prime
-- generating sequences, OEIS Wiki, Proposition 1.
--
-- If the next output is composite, every intervening candidate is composite.
-- A small factor then bounds the length of each run of unit drops.
-- Counting the runs puts the next zero at most at 2*z. Bounding their total
-- excess drop puts it at least at 3*z+8. Here z is the preceding zero.

private lemma resetVal {i : ℕ} (hi : 0 < i) (hz : a i = 0) :
    a (i + 1) = 8 * i + 7 := by
  rw [a, if_neg (by omega), hz]
  rw [Nat.gcd_zero_left]
  omega

private lemma downVal {i : ℕ} (hi : 0 < i) (hp : 0 < a i) :
    a (i + 1) + (a i).gcd (8 * i + 7) = a i := by
  have hd : (a i).gcd (8 * i + 7) ≤ a i := Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _)
  rw [a, if_neg (by omega)]
  omega

-- Evaluate a short initial walk. After a reset, a walk with zero absorbing
-- also certifies the absence of earlier zeros if its final value is positive.
private lemma walkEq {i v : ℕ} (hi : 0 < i) (hv : a i = v) (k : ℕ) :
    a (i+k) = Nat.rec (motive := fun _ => ℕ) v
      (fun j b => if b = 0 then 8*(i+j)+7 else b - b.gcd (8*(i+j)+7)) k := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [show i + k.succ = i + k + 1 by rfl]
    simp only [← ih]
    split
    · exact resetVal (by omega) (by assumption)
    · have := downVal (show 0 < i+k by omega) (by omega)
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private lemma firstPoint : a 1706 = 13314 := by
  rw [show 1706 = 1+1705 by rfl, walkEq (by decide : 0 < 1) (by rfl : a 1 = 1)]
  decide +kernel

private lemma walkPos {i v : ℕ} (hi : 0 < i) (hv : a i = v) (k w : ℕ)
    (hw : 0 < w)
    (hc : Nat.rec (motive := fun _ => ℕ) v
      (fun j b => b - b.gcd (8*(i+j)+7)) k = w) :
    a (i+k) = w ∧ ∀ j, i ≤ j → j ≤ i+k → 0 < a j := by
  induction k generalizing w with
  | zero =>
    change v = w at hc
    refine ⟨hv.trans hc, ?_⟩
    intro j hj hj'
    rw [show j = i by omega]
    omega
  | succ k ih =>
    let u := Nat.rec (motive := fun _ => ℕ) v (fun j b => b - b.gcd (8*(i+j)+7)) k
    change u - u.gcd (8*(i+k)+7) = w at hc
    obtain ⟨he, hp⟩ := ih u (by omega) rfl
    have ht := downVal (show 0 < i+k by omega) (by omega)
    rw [show i + k.succ = i + k + 1 by rfl]
    rw [he] at ht
    refine ⟨by omega, ?_⟩
    intro j hj hj'
    by_cases h : j = i+k+1
    · rw [h]
      omega
    exact hp j hj (by omega)

-- A prime candidate forces unit drops all the way down to zero.
private lemma primeRun {k n : ℕ} (hk : 0 < k) (he : k + a k = n)
    (hp : (8*n+7).Prime) :
    ∀ i, k ≤ i → i ≤ n → i + a i = n := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => he
  | succ i hi ih =>
    intro hin
    have h := ih (by omega)
    have ha : 0 < a i := by omega
    have hg := Nat.gcd_pos_of_pos_right (a i) (show 0 < 8*i+7 by omega)
    have hd : (a i).gcd (8*i+7) ∣ 8*n+7 := by
      rw [show 8*n+7 = 8*i+7 + 8*a i by omega]
      exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
    have hu := Nat.le_of_dvd ha (Nat.gcd_dvd_left (a i) (8*i+7))
    have ht := downVal (show 0 < i by omega) ha
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1 <;> omega

private lemma firstRange : a 15020 = 0 ∧
    ∀ n : ℕ, 3001 < n → n ≤ 15020 → a n = 0 → (8*n+7).Prime := by
  have h1 : (8*15020+7).Prime := by norm_num
  have f := primeRun (by decide : 0 < 1706) (show 1706 + a 1706 = 15020 by rw [firstPoint]) h1
  have hf := f 15020 (by decide) le_rfl
  refine ⟨by omega, ?_⟩
  intro n hn hle hz
  have := f n (by omega) hle
  rw [show n = 15020 by omega]
  exact h1

private lemma advance {z i v n : ℕ} (hbase : a z = 0 ∧
    ∀ j : ℕ, 3001 < j → j ≤ z → a j = 0 → (8*j+7).Prime)
    (hz : 0 < z) (hi : z+1 ≤ i) (he : i+v = n) (hv : 0 < v)
    (hwalk : Nat.rec (motive := fun _ => ℕ) (8*z+7)
      (fun j b => b - b.gcd (8*(z+1+j)+7)) (i-(z+1)) = v)
    (hprime : (8*n+7).Prime) :
    a n = 0 ∧ ∀ j : ℕ, 3001 < j → j ≤ n → a j = 0 → (8*j+7).Prime := by
  obtain ⟨h0, hsmall⟩ := hbase
  obtain ⟨ha, hpos⟩ := walkPos (show 0 < z+1 by omega) (resetVal hz h0) _ v hv hwalk
  rw [show z+1+(i-(z+1)) = i by omega] at ha hpos
  have hrun := primeRun (by omega : 0 < i) (show i + a i = n by omega) hprime
  have hlast := hrun n (by omega) le_rfl
  refine ⟨by omega, ?_⟩
  intro j hj hjn hj0
  by_cases h : j ≤ z
  · exact hsmall j hj h hj0
  by_cases h' : j ≤ i
  · have := hpos j (by omega) h'
    omega
  have := hrun j (by omega) hjn
  rw [show j = n by omega]
  exact hprime

-- Trial division for the two largest endpoints.
private lemma checkedPrime (p b : ℕ) (h : 2 ≤ p) (hs : p < (b+2)^2)
    (ht : Nat.rec (motive := fun _ => Bool) true
      (fun i ok => (p % (i+2) != 0) && ok) b = true) : p.Prime := by
  have ht' : ∀ d : ℕ, 2 ≤ d → d ≤ b+1 → p % d ≠ 0 := by
    clear hs
    induction b with
    | zero => intro d h1 h2; omega
    | succ b ih =>
      change ((p % (b+2) != 0) && Nat.rec (motive := fun _ => Bool) true
        (fun i ok => (p % (i+2) != 0) && ok) b) = true at ht
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ht
      intro d hd hd'
      by_cases he : d = b+2
      · subst d
        simpa using h1
      exact ih h2 d hd (by omega)
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h, ?_⟩
  intro d hd hd' hm
  have hlt : p.sqrt < b+2 := Nat.sqrt_lt.mpr (by simpa [sq] using hs)
  exact ht' d hd (by omega) (Nat.mod_eq_zero_of_dvd hm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private lemma primeA : (8*10894874+7).Prime := by
  exact checkedPrime _ 9335 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 4000000 in
private lemma primeB : (8*98053784+7).Prime := by
  exact checkedPrime _ 28007 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma largeSegment : a 98053784 = 0 ∧
    ∀ n : ℕ, 3001 < n → n ≤ 98053784 → a n = 0 → (8*n+7).Prime := by
  have h1 := advance (i := 15398) (v := 119106) (n := 134504)
    firstRange (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by norm_num)
  have h2 := advance (i := 134505) (v := 1076039) (n := 1210544)
    h1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by norm_num)
  have h3 := advance (i := 1210559) (v := 9684315) (n := 10894874)
    h2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) primeA
  exact advance (i := 10894904) (v := 87158880) h3
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) primeB

private lemma previousZero (i : ℕ) (hi : 2 ≤ i) :
    ∃ z : ℕ, 1 ≤ z ∧ a z = 0 ∧ z ≤ i ∧ ∀ j, z < j → j ≤ i → 0 < a j := by
  induction i, hi using Nat.le_induction with
  | base =>
    exact ⟨2, by decide, by decide, le_rfl, by intros; omega⟩
  | succ i hi ih =>
    by_cases h : a (i + 1) = 0
    · exact ⟨i + 1, by omega, h, le_rfl, by intros; omega⟩
    obtain ⟨z, hz, h0, hle, hp⟩ := ih
    refine ⟨z, hz, h0, by omega, ?_⟩
    intro j hj hj'
    by_cases he : j = i + 1
    · rw [he]
      omega
    exact hp j hj (by omega)

-- The accumulated excess accounts exactly for the change in T.
private lemma descentEq {z : ℕ} (hz : 0 < z) (h0 : a z = 0)
    (k : ℕ) (hk : z + 1 ≤ k) (hp : ∀ i, z < i → i < k → 0 < a i) :
    k + a k + (∑ i ∈ Finset.Ico (z+1) k, ((a i).gcd (8*i+7) - 1)) = 9*z+8 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [resetVal hz h0]
    simp
    omega
  | succ k hk ih =>
    have h := ih (fun i hi hi' => hp i hi (by omega))
    have hv := downVal (show 0 < k by omega) (hp k hk (by omega))
    have hg := Nat.gcd_pos_of_pos_right (a k) (show 0 < 8*k+7 by omega)
    rw [Finset.sum_Ico_succ_top hk]
    omega

private lemma compositeThroughout {n z : ℕ} (hz : 0 < z) (hn : a n = 0)
    (hc : ¬(8*n+7).Prime) (hp : ∀ i, z < i → i < n → 0 < a i)
    (i : ℕ) (hi : z < i) (hin : i ≤ n) :
    ¬(8*(i + a i)+7).Prime := by
  intro h
  have hrun := primeRun (by omega : 0 < i) rfl h
  by_cases hb : n ≤ i + a i
  · have he := hrun n hin hb
    rw [show i + a i = n by omega] at h
    exact hc h
  have he := hrun (i + a i) (by omega) le_rfl
  have := hp (i + a i) (by omega) (by omega)
  omega

private lemma smallFactor {k z : ℕ} (hc : ¬(8 * (k + a k) + 7).Prime)
    (ht : 8 * (k + a k) + 7 ≤ 73*z) :
    ∃ d s : ℕ, 1 < d ∧ d ∣ 8 * (k + a k) + 7 ∧ 0 < s ∧ d ∣ a k + s ∧
      s ≤ (73*z).sqrt := by
  let d := (8 * (k + a k) + 7).minFac
  have hd : 1 < d := (Nat.minFac_prime (by omega : 8 * (k + a k) + 7 ≠ 1)).two_le
  have he : d ^ 2 ≤ 73*z := le_trans (Nat.minFac_sq_le_self (by omega) hc) ht
  have hl := Nat.mod_lt (a k) (show 0 < d by omega)
  have hm := Nat.mod_le (a k) d
  refine ⟨d, d - a k % d, hd, Nat.minFac_dvd _, by omega, ?_, ?_⟩
  · rw [show a k + (d - a k % d) = a k - a k % d + d by omega]
    exact dvd_add (Nat.dvd_sub_mod _) (dvd_refl d)
  · exact (Nat.sub_le _ _).trans (Nat.le_sqrt.mpr (by simpa [sq] using he))

-- Suppose a k + s is a multiple of a divisor of the current candidate.
-- The current run cannot have started s steps earlier: that term would
-- have dropped by more than one. Charge each completed run to its last
-- nonunit drop, using smallFactor to bound the number of steps charged.
private lemma elapsed {z : ℕ} (hz : 98053784 ≤ z) (h0 : a z = 0)
    (k : ℕ) (hk : z+1 ≤ k) (hp : ∀ i, z < i → i < k → 0 < a i)
    (hc : ∀ i, z < i → i ≤ k → ¬(8 * (i + a i) + 7).Prime) :
    ∀ d s : ℕ, 1 < d → d ∣ 8 * (k + a k) + 7 → 0 < s → d ∣ a k + s →
      k ≤ z + (∑ i ∈ Finset.Ico (z+1) k, if 0 < a i ∧ 1 < (a i).gcd (8*i+7)
        then (73*z).sqrt else 0) + s := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro d s _ _ hs _
    simp
    omega
  | succ i hi ih =>
    intro d s hd hm hs hv
    have ha := hp i hi (by omega)
    have hpi : ∀ j, z < j → j < i → 0 < a j := fun j hj hj' => hp j hj (by omega)
    have hb := ih hpi (fun j hj hj' => hc j hj (by omega))
    rw [Finset.sum_Ico_succ_top hi]
    by_cases hg : 1 < (a i).gcd (8 * i + 7)
    · rw [if_pos ⟨ha, hg⟩]
      have ht := descentEq (by omega : 0 < z) h0 i hi hpi
      obtain ⟨q, t, hq, hqm, htp, htq, hle⟩ :=
        smallFactor (hc i hi (by omega)) (by omega : 8*(i + a i)+7 ≤ 73*z)
      have := hb q t hq hqm htp htq
      omega
    rw [if_neg (by simp [hg])]
    have hg' : (a i).gcd (8 * i + 7) = 1 := by
      have := Nat.gcd_pos_of_pos_right (a i) (show 0 < 8 * i + 7 by omega)
      omega
    have he := downVal (by omega : 0 < i) ha
    rw [show i + 1 + a (i + 1) = i + a i by omega] at hm
    have hs' : 1 < s := by
      by_contra! h
      rw [show a (i + 1) + s = a i by omega] at hv
      rw [show 8 * (i + a i) + 7 = 8 * i + 7 + 8 * a i by omega] at hm
      have ht := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv 8)).mpr hm
      have hu := Nat.dvd_gcd hv ht
      rw [hg'] at hu
      have := Nat.le_of_dvd (by decide : 0 < 1) hu
      omega
    rw [show a (i + 1) + s = a i + (s - 1) by omega] at hv
    have := hb d (s-1) hd hm (by omega) hv
    omega

private lemma clockBound {r z : ℕ} (hz : 98053784 ≤ z) (hr : (3*r)^3 ≤ z) :
    (r+1)*(73*z).sqrt ≤ z := by
  have h : (r+1)^3 ≤ z := by
    by_cases h : r = 0
    · subst r
      simpa using (show 1 ≤ z by omega)
    exact le_trans (Nat.pow_le_pow_left (by omega : r+1 ≤ 3*r) 3) hr
  have hs := Nat.sqrt_le' (73*z)
  have hb : 73^3 ≤ z := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  calc
    _ = ((r+1)^3)^2 * ((73*z).sqrt ^ 2)^3 := by ring
    _ ≤ z^2 * (73*z)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left h 2) (Nat.pow_le_pow_left hs 3)
    _ = 73^3 * z^5 := by ring
    _ ≤ z * z^5 := Nat.mul_le_mul_right _ hb
    _ = z^6 := by ring

private lemma countBound {z k : ℕ}
    (hf : (3 * ((Finset.Ioc z (2*z)).filter
      (fun i => 0 < a i ∧ 1 < (a i).gcd (8*i+7))).card) ^ 3 ≤ z)
    (hk : k ≤ 2*z+1) :
    (3 * ((Finset.Ico (z+1) k).filter
      (fun i => 0 < a i ∧ 1 < (a i).gcd (8*i+7))).card) ^ 3 ≤ z := by
  apply le_trans _ hf
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hit, hgood⟩ := Finset.mem_filter.mp hi
  obtain ⟨hzi, hin⟩ := Finset.mem_Ico.mp hit
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hgood⟩

-- Apply the bound only up to the first index beyond the counting window.
private lemma shortInterval {z n : ℕ}
    (hf : (3 * ((Finset.Ioc z (2*z)).filter
      (fun i => 0 < a i ∧ 1 < (a i).gcd (8*i+7))).card) ^ 3 ≤ z)
    (hz : 98053784 ≤ z) (h0 : a z = 0)
    (hzn : z < n) (hp : ∀ i, z < i → i < n → 0 < a i)
    (hn : a n = 0) (hc : ¬(8*n+7).Prime) : n ≤ 2*z := by
  let k := min n (2*z+1)
  have hk : z+1 ≤ k := by unfold k; omega
  have hkn : k ≤ n := min_le_left _ _
  have hkt : k ≤ 2*z+1 := min_le_right _ _
  have hpos : ∀ i, z < i → i < k → 0 < a i := fun i hi hi' => hp i hi (by omega)
  have hbad : ∀ i, z < i → i ≤ k → ¬(8 * (i + a i) + 7).Prime :=
    fun i hi hi' => compositeThroughout (by omega : 0 < z) hn hc hp i hi (by omega)
  have ht := descentEq (by omega : 0 < z) h0 k hk hpos
  obtain ⟨d, s, hd, hm, hs, hv, hle⟩ :=
    smallFactor (hbad k hk le_rfl) (by omega : 8*(k + a k)+7 ≤ 73*z)
  have htime := elapsed hz h0 k hk hpos hbad d s hd hm hs hv
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at htime
  have hclock := clockBound hz (countBound hf hkt)
  rw [Nat.add_mul, one_mul] at hclock
  have hlimit : k ≤ 2*z := by omega
  unfold k at hlimit
  omega

-- Multiply the two estimates to control the total excess.
private lemma productBound {r g z : ℕ} (h1 : (3*r)^3 ≤ z)
    (h2 : g ^ 3 ≤ (73*z) ^ 2) : r * g ≤ 6*z := by
  have h : (3 * (r * g)) ^ 3 ≤ (3 * (6*z)) ^ 3 := calc
    _ = (3*r) ^ 3 * g ^ 3 := by ring
    _ ≤ z * (73*z) ^ 2 := Nat.mul_le_mul h1 h2
    _ = 5329 * z ^ 3 := by ring
    _ ≤ 5832 * z ^ 3 := Nat.mul_le_mul_right _ (by decide)
    _ = (3 * (6*z)) ^ 3 := by ring
  have := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp h
  omega

private lemma gcdBound {k z : ℕ}
    (hm : ∀ d m : ℕ, d ∣ a k → 8 * (k + a k) + 7 = d * m → 9*m < d → d ≤ m ^ 2)
    (_hz : 98053784 ≤ z)
    (ha : 0 < a k) (ht : k + a k ≤ 9*z+8) :
    ((a k).gcd (8*k+7) - 1) ^ 3 ≤ (73*z) ^ 2 := by
  let g := (a k).gcd (8*k+7)
  have hd : g ∣ a k := Nat.gcd_dvd_left _ _
  have hv : g ∣ 8 * (k + a k) + 7 := by
    rw [show 8 * (k + a k) + 7 = 8*k+7 + 8*a k by omega]
    exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right hd _)
  obtain ⟨m, he⟩ := hv
  have hgm : g*m ≤ 73*z := by omega
  have h9 : 9 ≤ m := by
    have hle := Nat.le_of_dvd ha hd
    by_contra! h
    have := Nat.mul_le_mul_left g (show m ≤ 8 by omega)
    omega
  have hl : g ≤ m^2 := by
    by_cases h : 9*m < g
    · exact hm g m hd he h
    nlinarith
  calc
    _ ≤ g ^ 3 := Nat.pow_le_pow_left (Nat.sub_le g 1) 3
    _ = g * g^2 := by ring
    _ ≤ m^2*g^2 := Nat.mul_le_mul_right _ hl
    _ = (g*m)^2 := by ring
    _ ≤ (73*z)^2 := Nat.pow_le_pow_left hgm 2

private lemma extraBound {z n : ℕ}
    (hc : (3 * ((Finset.Ioc z (2*z)).filter
      (fun i => 0 < a i ∧ 1 < (a i).gcd (8*i+7))).card) ^ 3 ≤ z)
    (hm : ∀ i d m : ℕ, 98053785 ≤ i → 0 < a i → d ∣ a i →
      8 * (i + a i) + 7 = d * m → 9*m < d → d ≤ m ^ 2)
    (hz : 98053784 ≤ z) (h0 : a z = 0)
    (hzn : z+1 < n) (hn : n ≤ 2*z) (hp : ∀ i, z < i → i < n → 0 < a i) :
    (∑ i ∈ Finset.Ico (z+1) n, ((a i).gcd (8*i+7) - 1)) ≤ 6*z := by
  let f (i : ℕ) := (a i).gcd (8*i+7) - 1
  let t := Finset.Ico (z+1) n
  let s := t.filter (fun i => 0 < a i ∧ 1 < (a i).gcd (8*i+7))
  have ht : t.Nonempty := ⟨z+1, Finset.mem_Ico.mpr ⟨le_rfl, hzn⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image t f ht
  obtain ⟨hkz, hkn⟩ := Finset.mem_Ico.mp hk
  have hsum := descentEq (by omega : 0 < z) h0 k hkz (fun i hzi hik => hp i hzi (by omega))
  have hsize : f k ^ 3 ≤ (73*z) ^ 2 :=
    gcdBound (fun d m => hm k d m (by omega) (hp k hkz hkn))
      hz (hp k hkz hkn) (by omega)
  have hcount : (3*s.card) ^ 3 ≤ z := countBound hc (by omega : n ≤ 2*z+1)
  change (∑ i ∈ t, f i) ≤ 6*z
  calc
    _ = ∑ i ∈ s, f i := by
      symm
      apply Finset.sum_filter_of_ne
      intro i hi hne
      obtain ⟨hzi, hin⟩ := Finset.mem_Ico.mp hi
      exact ⟨hp i hzi hin, by unfold f at hne; omega⟩
    _ ≤ ∑ _i ∈ s, f k := Finset.sum_le_sum (fun i hi => hmax i (Finset.mem_filter.mp hi).1)
    _ = s.card * f k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 6*z := productBound hcount hsize

/-- In the first z steps after a zero, count only positive terms dropping by more than one. -/
def H1 : Prop :=
  ∀ z : ℕ, 98053784 ≤ z → a z = 0 →
    (3 * ((Finset.Ioc z (2*z)).filter
      (fun i => 0 < a i ∧ 1 < (a i).gcd (8*i+7))).card) ^ 3 ≤ z

/-- Control a common divisor only when it exceeds nine times the complementary factor.
The cofactor is at least nine, so d ≤ 9*m already implies d ≤ m^2. -/
def H2 : Prop :=
  ∀ i d m : ℕ, 98053785 ≤ i → 0 < a i → d ∣ a i →
    8 * (i + a i) + 7 = d * m → 9*m < d → d ≤ m ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a261308_R1_H2_R1.H2 := by
  intro hf hm n hn hz hne
  obtain ⟨hbase, hsmall⟩ := largeSegment
  by_cases hs : n ≤ 98053784
  · exact hsmall n (by omega) hs hz
  by_contra h
  obtain ⟨z, hz1, h0, hle, hpos⟩ := previousZero (n-1) (by omega)
  have hl : z + 1 < n := by
    have hv := resetVal hz1 h0
    by_contra! hle'
    rw [show z + 1 = n by omega] at hv
    omega
  have hp : ∀ i, z < i → i < n → 0 < a i := fun i hzi hin => hpos i hzi (by omega)
  have hlarge : 98053784 ≤ z := by
    by_contra! hlt
    have := hp 98053784 hlt (by omega)
    omega
  have hfz := hf z hlarge h0
  have hshort := shortInterval hfz hlarge h0 (by omega : z < n) hp hz h
  have htot := descentEq hz1 h0 n hl.le hp
  have hb := extraBound hfz hm hlarge h0 hl hshort hp
  omega

end OMA.R_oeis_a261308_R1_H2_R1_H2_R1
