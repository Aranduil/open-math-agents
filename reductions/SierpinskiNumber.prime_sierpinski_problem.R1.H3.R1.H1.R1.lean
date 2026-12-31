import OMAReductions.R_SierpinskiNumber_prime_sierpinski_problem_R1_H3_R1

-- Reduction SierpinskiNumber.prime_sierpinski_problem.R1.H3.R1.H1.R1
-- Credit: @kumagi
/-!
For each of the five bases, eliminate the existential Proth base and sieve exponents
by the Mersenne number of index 5040. The sieve is exact for factors dividing
this number. The final modular squaring test is exact for primality.
The existence of a successful exponent for each k remains open.
-/

namespace OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H3_R1_H1_R1

-- Source: reductions/SierpinskiNumber.prime_sierpinski_problem.R1.H3.R1.lean
-- Credit: @galkatz373, private Proth lemma from the parent.
private theorem proth_prime {k n a : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hlt : k < 2 ^ n)
    (hdvd : k * 2 ^ n + 1 ∣ a ^ (k * 2 ^ (n - 1)) + 1) :
    (k * 2 ^ n + 1).Prime := by
  set N := k * 2 ^ n + 1
  have hN2 : 2 ≤ N := by
    have : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
    have : 2 ≤ k * 2 ^ n := le_trans this (Nat.le_mul_of_pos_left _ hk)
    omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    have h2N : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h2mul : (k * 2 ^ n) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2pow k)
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd_pow : p ∣ a ^ (k * 2 ^ (n - 1)) + 1 := hp_dvd.trans hdvd
  have hneg1 : (a : ZMod p) ^ (k * 2 ^ (n - 1)) = -1 := by
    have h0 : ((a ^ (k * 2 ^ (n - 1)) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_pow
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hone : (a : ZMod p) ^ (k * 2 ^ n) = 1 := by
    have hexp : k * 2 ^ n = k * 2 ^ (n - 1) + k * 2 ^ (n - 1) := by
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [this]; ring
    rw [hexp, pow_add, hneg1]
    ring
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (mul_pos hk (pow_pos (by decide) _)).ne'] at hneg1
    exact one_ne_zero (neg_eq_zero.mp hneg1.symm)
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne0
  set d := orderOf (a : ZMod p)
  have hd_dvd_full : d ∣ k * 2 ^ n := orderOf_dvd_of_pow_eq_one hone
  have hd_dvd_p1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd_not_half : ¬ d ∣ k * 2 ^ (n - 1) := by
    intro hdvd_h
    have h1 : (a : ZMod p) ^ (k * 2 ^ (n - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_h
    rw [hneg1] at h1
    have h20 : (2 : ZMod p) = 0 := by linear_combination -h1
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have := Nat.le_of_dvd (by decide) hp2
    have := hp.two_le
    omega
  have h2n_dvd_d : 2 ^ n ∣ d := by
    obtain ⟨u, v, hu, hv, hduv⟩ := dvd_mul.mp hd_dvd_full
    obtain ⟨e, he_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
    have he_eq : e = n := by
      by_contra hne
      have hle' : e ≤ n - 1 := by omega
      have hdiv_h : d ∣ k * 2 ^ (n - 1) := by
        rw [hduv]
        exact Nat.mul_dvd_mul hu (pow_dvd_pow 2 hle')
      exact hd_not_half hdiv_h
    rw [hduv, he_eq]
    exact dvd_mul_left (2 ^ n) u
  have h2n_dvd_p1 : 2 ^ n ∣ p - 1 := h2n_dvd_d.trans hd_dvd_p1
  have hp_gt : 2 ^ n < p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) h2n_dvd_p1
    omega
  by_contra hnotp
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotp
  have hN_lt : N < (2 ^ n) ^ 2 := by
    have h1 : k + 1 ≤ 2 ^ n := by omega
    have h2 : 1 ≤ 2 ^ n := one_le_pow₀ (by decide)
    have h3 : N ≤ (k + 1) * 2 ^ n := by
      dsimp only [N]; nlinarith only [h2]
    have h4 : (k + 1) * 2 ^ n ≤ (2 ^ n) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ h1
    have hne : N ≠ (2 ^ n) ^ 2 := by
      intro heq
      have h2div : 2 ∣ N := by
        rw [heq, sq]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have h2m : N % 2 = 0 := Nat.mod_eq_zero_of_dvd h2div
      have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have h2mul : (k * 2 ^ n) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2pow k)
      omega
    omega
  have hp2_gt : (2 ^ n) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hp_gt (by decide)
  omega

private theorem base_three {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) (h3 : p % 3 = 2) :
    (3 : ZMod p) ^ (p / 2) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hns : ¬ IsSquare (3 : ZMod p) := by
    intro hs
    have hr := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := 3) h4 (by decide)).mp
      (by norm_num; exact hs)
    have he : (p : ZMod 3) = (2 : ℕ) :=
      (ZMod.natCast_eq_natCast_iff p 2 3).mpr h3
    rw [he] at hr
    exact (by decide : ¬ IsSquare ((2 : ℕ) : ZMod 3)) hr
  have hne : (3 : ZMod p) ≠ 0 := by
    intro h
    exact hns (h.symm ▸ IsSquare.zero)
  exact (ZMod.pow_div_two_eq_neg_one_or_one p hne).resolve_left
    (fun h => hns ((ZMod.euler_criterion p hne).mpr h))

private theorem periodic_gcd (k b t L : ℕ) :
    Nat.gcd (k * 2 ^ (b + L * t) + 1) (2 ^ L - 1) =
      Nat.gcd (k * 2 ^ b + 1) (2 ^ L - 1) := by
  have h : 2 ^ L ≡ 1 [MOD 2 ^ L - 1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow L 2 (by decide))).mpr dvd_rfl).symm
  have ht := h.pow t
  rw [one_pow] at ht
  rw [pow_add, pow_mul]
  have he := ht.mul_left (2 ^ b)
  rw [mul_one] at he
  exact ((he.mul_left k).add_right 1).gcd_eq

private theorem pow_mod_one {L p : ℕ} (hd : p ∣ 2 ^ L - 1) :
    (2 : ZMod p) ^ L = 1 := by
  have h := (ZMod.natCast_eq_natCast_iff 1 (2 ^ L) p).mpr
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow L 2 (by decide))).mpr hd)
  rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.symm

/-- A prime candidate cannot itself be a factor of the sieve modulus.
Its order of 2 would divide both k * 2^n and 16 * 315, hence divide 16. -/
private theorem survives {k n : ℕ} (hc : k.Coprime 315)
    (hbig : 65535 < k * 2 ^ n + 1) (hp : (k * 2 ^ n + 1).Prime) :
    (k * 2 ^ n + 1).Coprime (2 ^ 5040 - 1) := by
  set p := k * 2 ^ n + 1
  let : Fact p.Prime := ⟨hp⟩
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by norm_num; exact h)
    have := Nat.le_of_dvd (by decide : 0 < 2) h'
    omega
  have hL : (2 : ZMod p) ^ 5040 = 1 := pow_mod_one hd
  set d := orderOf (2 : ZMod p)
  have hdp : d ∣ k * 2 ^ n := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2)
    rwa [show p - 1 = k * 2 ^ n by omega] at h
  have hdc : d.Coprime 315 :=
    (hc.mul_left ((by decide : Nat.Coprime 2 315).pow_left n)).of_dvd_left hdp
  have hdL : d ∣ 16 * 315 := orderOf_dvd_of_pow_eq_one hL
  have hd16 : d ∣ 16 := hdc.dvd_of_dvd_mul_right hdL
  have he : (2 : ZMod p) ^ 16 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd16
  have hm := (ZMod.natCast_eq_natCast_iff 1 (2 ^ 16) p).mp (by rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]; exact he.symm)
  have hd' : p ∣ 65535 := (Nat.modEq_iff_dvd' (by decide)).mp hm
  exact (Nat.not_le.mpr hbig) (Nat.le_of_dvd (by decide) hd')

private theorem squares (N k t : ℕ) :
    (fun x : ℕ => x * x % N)^[t] (3 ^ k % N) = (3 ^ (k * 2 ^ t)) % N := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ (2 : ℕ), ← mul_assoc, pow_mul _ _ 2, sq]
    exact (Nat.mul_mod _ _ _).symm

private theorem last_residue (x N : ℕ) (h : 1 < N) :
    N ∣ x + 1 ↔ x % N = N - 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt h]
  have hle : x % N + 1 ≤ N := Nat.mod_lt _ (by omega)
  rcases hle.eq_or_lt with he|hlt
  · rw [he, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt hlt]
    omega

/-- Each candidate has an infinite progression avoiding *all* prime divisors
of the sieve modulus, so those primes alone cannot form a covering set. -/
theorem no_cover :
    ∀ k ∈ ({22699, 79309, 156511, 225931, 237019} : Finset ℕ),
      ∃ b : ℕ, 18 ≤ b ∧ b < 5040 ∧ Even b ∧
        ∀ t : ℕ, (k * 2 ^ (b + 5040 * t) + 1).Coprime (2 ^ 5040 - 1) := by
  intro k hk
  suffices ∃ b : ℕ, 18 ≤ b ∧ b < 5040 ∧ Even b ∧
      (k * 2 ^ b + 1).Coprime (2 ^ 5040 - 1) by
    obtain ⟨b,hb,hlt,he,hc⟩ := this
    exact ⟨b,hb,hlt,he,fun t => (periodic_gcd k b t 5040).trans hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact ⟨118, by decide +kernel⟩
  · exact ⟨38, by decide +kernel⟩
  · exact ⟨48, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨70, by decide +kernel⟩

def H1 : Prop :=
  ∀ k ∈ ({22699, 79309, 156511, 225931, 237019} : Finset ℕ),
    ∀ n : ℕ, 18 ≤ n → Even n →
      ((∃ a : ℕ, (k * 2 ^ n + 1) ∣ a ^ (k * 2 ^ (n - 1)) + 1) ↔
       (k * 2 ^ (n % 5040) + 1).Coprime (2 ^ 5040 - 1) ∧
       (fun x : ℕ => x * x % (k * 2 ^ n + 1))^[n - 1] (3 ^ k % (k * 2 ^ n + 1)) = k * 2 ^ n)

def H2 : Prop :=
  ∀ k ∈ ({22699, 79309, 156511, 225931, 237019} : Finset ℕ),
    ∃ b t : ℕ, b < 5040 ∧ Even b ∧ (k * 2 ^ b + 1).Coprime (2 ^ 5040 - 1) ∧
      let n := b + 5040 * t
      18 ≤ n ∧
        (fun x : ℕ => x * x % (k * 2 ^ n + 1))^[n - 1] (3 ^ k % (k * 2 ^ n + 1)) = k * 2 ^ n

theorem criterion : H1 := by
  intro k hk n hn he
  have hk' : 1 ≤ k ∧ k < 2 ^ 18 ∧ k % 3 = 1 ∧ k.Coprime 315 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hk1,hku,hk3,hc⟩ := hk'
  have hpow : 2 ^ 18 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hsize : 65535 < k * 2 ^ n + 1 := by
    have := Nat.le_mul_of_pos_left (2 ^ n) hk1
    omega
  rw [squares]
  have hres := last_residue (3 ^ (k * 2 ^ (n - 1))) (k * 2 ^ n + 1) (by omega)
  rw [Nat.add_sub_cancel] at hres
  constructor
  · rintro ⟨a,ha⟩
    have hp := proth_prime hk1 (by omega) (hku.trans_le hpow) ha
    constructor
    · have hs := survives hc hsize hp
      have hg := periodic_gcd k (n % 5040) (n / 5040) 5040
      rw [Nat.mod_add_div] at hg
      exact hg.symm.trans hs
    · apply hres.mp
      have h4 : (k * 2 ^ n + 1) % 4 = 1 := by
        have hd : 4 ∣ 2 ^ n := pow_dvd_pow 2 (by omega : 2 ≤ n)
        have hm := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd k)
        omega
      have h3 : (k * 2 ^ n + 1) % 3 = 2 := by
        have ht : 2 ^ n ≡ 1 [MOD 3] := by
          obtain ⟨m,rfl⟩ := he
          rw [← two_mul, pow_mul]
          simpa only [one_pow] using (by decide : 2 ^ 2 ≡ 1 [MOD 3]).pow m
        exact (((show k ≡ 1 [MOD 3] from hk3).mul ht).add_right 1)
      have hb := base_three hp h4 h3
      have hx : (k * 2 ^ n + 1) / 2 = k * 2 ^ (n - 1) := by
        have hy : k * 2 ^ n = k * 2 ^ (n - 1) * 2 := by
          conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ, ← mul_assoc]
        omega
      rw [hx] at hb
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hb, neg_add_cancel]
  · exact fun h => ⟨3, hres.mpr h.2⟩

theorem main : H1 → H2 → OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H3_R1.H1 := by
  intro h1 h2 k hk
  obtain ⟨b,t,hb',hb,hc,hn,hs⟩ := h2 k hk
  let n := b + 5040 * t
  have he : Even n := hb.add ((by decide : Even 5040).mul_right t)
  have hmod : n % 5040 = b := by unfold n; omega
  obtain ⟨a,ha⟩ := (h1 k hk n hn he).mpr ⟨by rw [hmod]; exact hc, hs⟩
  exact ⟨n,a,hn,he,ha⟩

theorem necessary (h : OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H3_R1.H1) : H2 := by
  intro k hk
  obtain ⟨n,a,hn,he,ha⟩ := h k hk
  obtain ⟨hc,hs⟩ := (criterion k hk n hn he).mp ⟨a,ha⟩
  refine ⟨n % 5040, n / 5040, Nat.mod_lt _ (by decide), ?_, hc, ?_⟩
  · rw [Nat.even_iff] at he ⊢
    omega
  · rw [Nat.mod_add_div]
    exact ⟨hn,hs⟩

end OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H3_R1_H1_R1
