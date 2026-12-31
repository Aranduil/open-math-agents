import OMAStatements.S_oeis_a232894
import Mathlib

-- Reduction oeis-a232894.R2
-- Credit: @thatoneguy006
/-!
Sun, Conjecture 1.5 and OEIS A232894. @CainMinami observed the
limitations of zero Catalan residues and tested perfect powers.
@perturbedmuffin checked the minus table. @para1lel's R1 in PR
256502 uses the Catalan recurrence for a finite table and excludes
residue two modulo four. We adapt that recurrence derivation for a
uniform block, and extend the isolated divisor argument to every prime.
-/

namespace OMA.R_oeis_a232894_R2

/-- Minus residues outside the block indexed by the least prime factor. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ r : ℤ,
    (¬ ∃ t : ℕ, 2 ≤ t ∧ 2 * t ≤ n.minFac ∧ (t : ℤ) ≡ r [ZMOD (n : ℤ)]) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ^ 2 / 2 + 7 ∧
      (catalan k : ℤ) - k ≡ r [ZMOD (n : ℤ)]

/-- Plus residues outside the reflected block. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ r : ℤ,
    (¬ ∃ t : ℕ, 2 ≤ t ∧ 2 * t ≤ n.minFac ∧ -(t : ℤ) ≡ r [ZMOD (n : ℤ)]) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ^ 2 / 2 + 23 ∧
      (catalan k : ℤ) + k ≡ r [ZMOD (n : ℤ)]

/-- A quadratic nonresidue witness is needed only if every prime divisor repeats. -/
def H3 : Prop := ∀ n : ℕ, 3 < n → ∀ z : ℤ,
    (z = (catalan n : ℤ) - n ∨ z = (catalan n : ℤ) + n) → 1 < z →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ z → (q : ℤ) ^ 2 ∣ z) →
    ∃ ℓ t : ℕ, ℓ.Prime ∧ 2 * t = ℓ - 1 ∧
      (z : ZMod ℓ) ≠ 0 ∧ (z : ZMod ℓ) ^ t ≠ 1

/-- Odd prime exponents require tests only up to twice the Catalan index. -/
def H4 : Prop := ∀ n : ℕ, 3 < n → ∀ z : ℤ,
    (z = (catalan n : ℤ) - n ∨ z = (catalan n : ℤ) + n) → 1 < z →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ z → (q : ℤ) ^ 2 ∣ z) →
    ∀ p : ℕ, p.Prime → 2 < p → p ≤ 2 * n →
    ∃ ℓ t : ℕ, ℓ.Prime ∧ p * t = ℓ - 1 ∧
      (z : ZMod ℓ) ≠ 0 ∧ (z : ZMod ℓ) ^ t ≠ 1

lemma catalan_step (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 1 by omega)
  have h := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom (k + 1),
      ← succ_mul_catalan_eq_centralBinom k] at h
  calc
    _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := h
    _ = _ := by ring

lemma step_down {n t k : ℕ} (ht : 2 ≤ t) (hb : 2 * t ≤ n.minFac)
    (hk : k + t = n) (hd : n ∣ (k + 2) * catalan (k + 1)) : n ∣ catalan k := by
  rw [catalan_step, mul_assoc] at hd
  have hc : Nat.Coprime n 2 := Nat.coprime_of_lt_minFac (by decide) (by omega)
  have hu : Nat.Coprime n (2 * k + 1) := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpk
    have hl := Nat.minFac_le_of_dvd hp.two_le hpn
    have hdt : p ∣ 2 * t - 1 := by
      rw [show 2 * t - 1 = 2 * n - (2 * k + 1) by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hpn 2) hpk
    have := Nat.le_of_dvd (by omega : 0 < 2 * t - 1) hdt
    omega
  exact hu.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left hd)

/-- For k+t=n the factors 2 and 2k+1 are units modulo n whenever
2 ≤ t and 2t ≤ minFac n. Start with the explicit factor n at t=2. -/
lemma catalan_block {n t k : ℕ} (ht : 2 ≤ t) (hb : 2 * t ≤ n.minFac)
    (hk : k + t = n) : n ∣ catalan k := by
  induction t, ht using Nat.le_induction generalizing k with
  | base =>
    apply step_down (by decide : 2 ≤ 2) hb hk
    exact dvd_mul_of_dvd_left (dvd_of_eq hk.symm) _
  | succ t ht ih =>
    have hprev : n ∣ catalan (k + 1) := ih (k := k + 1) (by omega) (by omega)
    exact step_down (by omega : 2 ≤ t + 1) hb hk (dvd_mul_of_dvd_right hprev _)

lemma block_hits {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) (hb : 2 * t ≤ n.minFac) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ^ 2 / 2 + 7 ∧
      (catalan k : ℤ) - k ≡ t [ZMOD (n : ℤ)] ∧
      (catalan k : ℤ) + k ≡ -(t : ℤ) [ZMOD (n : ℤ)] := by
  have hl := Nat.minFac_le (show 0 < n by omega)
  let k := n - t
  have hk : k + t = n := by unfold k; omega
  have hi : (k : ℤ) + t = n := by exact_mod_cast hk
  have hd : (n : ℤ) ∣ (catalan k : ℤ) := by exact_mod_cast catalan_block ht hb hk
  have hn4 : 4 ≤ n := by omega
  have hnn : 2 * n ≤ n ^ 2 := by nlinarith
  refine ⟨k, by omega, by omega, Int.modEq_iff_dvd.mpr ?_, Int.modEq_iff_dvd.mpr ?_⟩
  · rw [show (t : ℤ) - ((catalan k : ℤ) - k) = n - (catalan k : ℤ) by omega]
    exact dvd_sub (dvd_refl _) hd
  · rw [show -(t : ℤ) - ((catalan k : ℤ) + k) = -((n : ℤ) + catalan k) by omega]
    exact dvd_neg.mpr (dvd_add (dvd_refl _) hd)

lemma catalan_bound (n : ℕ) : catalan n + n ≤ 2 ^ (2 * n) := by
  have hpos := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom] at hpos
  have hc : 1 ≤ catalan n := by
    by_contra! h
    have : catalan n = 0 := by omega
    simp [this] at hpos
  calc
    _ ≤ (n + 1) * catalan n := by nlinarith [Nat.mul_le_mul_left n hc]
    _ = Nat.centralBinom n := succ_mul_catalan_eq_centralBinom n
    _ ≤ 4 ^ n := Nat.centralBinom_le_four_pow n
    _ = _ := by rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]

lemma no_power (hs : H3) (ho : H4) (n : ℕ) (hn : 3 < n) (z : ℤ)
    (hz : z = (catalan n : ℤ) - n ∨ z = (catalan n : ℤ) + n)
    (x m : ℕ) (hx : 1 < x) (hm : 1 < m) : z ≠ (x : ℤ) ^ m := by
  intro he
  have hlarge : 1 < z := by
    rw [he]
    exact one_lt_pow₀ (by exact_mod_cast hx) (by omega)
  have hrepeat : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ z → (q : ℤ) ^ 2 ∣ z := by
    intro q hq hqz
    rw [he, ← Nat.cast_pow] at hqz ⊢
    have hdiv : q ∣ x ^ m := by exact_mod_cast hqz
    have hsquare : q ^ 2 ∣ x ^ m :=
      pow_dvd_pow_of_dvd_of_le (hq.dvd_of_dvd_pow hdiv) (by omega)
    exact_mod_cast hsquare
  have hxbound : x ^ m ≤ catalan n + n := by
    have hi : (x : ℤ) ^ m ≤ (catalan n : ℤ) + n := by omega
    exact_mod_cast hi
  have hmle : m ≤ 2 * n :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left (show 2 ≤ x by omega) m).trans
        (hxbound.trans (catalan_bound n)))
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hple : p ≤ 2 * n := (Nat.le_of_dvd (by omega) hpm).trans hmle
  have hw : ∃ ℓ t : ℕ, ℓ.Prime ∧ p * t = ℓ - 1 ∧
      (z : ZMod ℓ) ≠ 0 ∧ (z : ZMod ℓ) ^ t ≠ 1 := by
    rcases hp.two_le.eq_or_lt with h | h
    · rw [← h]
      exact hs n hn z hz hlarge hrepeat
    · exact ho n hn z hz hlarge hrepeat p hp h hple
  obtain ⟨ℓ, t, hℓ, ht, hne, hpow⟩ := hw
  obtain ⟨d, hd⟩ := hpm
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  let a : ZMod ℓ := ((x : ℤ) : ZMod ℓ) ^ d
  have hcast : (z : ZMod ℓ) = a ^ p := by
    unfold a
    rw [he, Int.cast_pow, hd, mul_comm p d, pow_mul]
  have ha : a ≠ 0 := by
    intro h
    apply hne
    rw [hcast, h, zero_pow hp.ne_zero]
  apply hpow
  rw [hcast, ← pow_mul, ht]
  exact ZMod.pow_card_sub_one_eq_one ha

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a232894.main := by
  intro h₁ h₂ h₃ h₄
  constructor
  · intro n hn
    refine ⟨⟨n ^ 2 / 2 + 7, by omega, by omega, ?_⟩, ?_⟩
    · intro r
      by_cases hr : ∃ t : ℕ, 2 ≤ t ∧ 2 * t ≤ n.minFac ∧ (t : ℤ) ≡ r [ZMOD (n : ℤ)]
      · obtain ⟨t, ht, hb, htr⟩ := hr
        obtain ⟨k, hk, hu, hkm, _⟩ := block_hits hn ht hb
        exact ⟨k, hk, hu, hkm.trans htr⟩
      · exact h₁ n hn r hr
    · intro r
      by_cases hr : ∃ t : ℕ, 2 ≤ t ∧ 2 * t ≤ n.minFac ∧ -(t : ℤ) ≡ r [ZMOD (n : ℤ)]
      · obtain ⟨t, ht, hb, htr⟩ := hr
        obtain ⟨k, hk, hu, _, hkp⟩ := block_hits hn ht hb
        exact ⟨k, hk, by omega, hkp.trans htr⟩
      · exact h₂ n hn r hr
  · intro n hn x m hx hm
    exact ⟨no_power h₃ h₄ n hn _ (Or.inl rfl) x m hx hm,
           no_power h₃ h₄ n hn _ (Or.inr rfl) x m hx hm⟩

end OMA.R_oeis_a232894_R2
