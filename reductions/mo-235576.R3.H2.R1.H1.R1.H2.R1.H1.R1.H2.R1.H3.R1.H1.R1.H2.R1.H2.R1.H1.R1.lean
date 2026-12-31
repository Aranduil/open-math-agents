import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @mgv27
-- Credit: @bigdegenenergy (abundancy model and certificate method)
-- Credit: @lee-pedri
-- Credit: @mjkang-estrella
-- Credit: @Qwert-ly

/-!
Reduction of the `71 ∣ m` subcase of `omega(m) = 6` with least prime `71`.

The reduction proves unconditionally, from the target hypotheses and `71 ∣ m`:
* the second smallest prime divisor of `m` is at most `211` (abundancy bound);
* `v_71(m) ≠ 2, 3` (forbidden factors `5` and `7`);
* the exact last-prime identity for every prime-power quotient `m = a t^f`
  (with `1 ≤ f`, `t` prime, `t ∤ a`): the denominator `27 a^2 - 26 sigma(a^2)`
  is positive, `t = floor(27 a^2 / (27 a^2 - 26 sigma(a^2)))`, and
  `26 sigma(a^2) + 1 = t + t^2 r` for some `r`;
* for `v_71(m) = 1`, `5113 ∣ sigma(m^2)`; for `v_71(m) = 4`,
  `37 * 5113 * 3462179509 ∣ sigma(m^2)`.

It then splits the remaining search into the three subcases
`v_71(m) = 1`, `v_71(m) = 4`, and `5 ≤ v_71(m)`.
-/

section

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

/-- Subcase `v_71(m) = 1` with abundancy and last-prime constraints. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 71 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 73) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    71 ∣ m →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ 71 < q ∧ q ≤ 211) →
    (∀ a t f : ℕ, 1 ≤ f → t.Prime → m = a * t ^ f → ¬ t ∣ a →
      0 < 27 * a ^ 2 - 26 * sigma 1 (a ^ 2) ∧
      t = (27 * a ^ 2) / (27 * a ^ 2 - 26 * sigma 1 (a ^ 2)) ∧
      ∃ r : ℕ, 26 * sigma 1 (a ^ 2) + 1 = t + t ^ 2 * r) →
    m.factorization 71 = 1 → 5113 ∣ sigma 1 (m ^ 2) → False

/-- Subcase `v_71(m) = 4` with abundancy and last-prime constraints. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 71 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 73) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    71 ∣ m →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ 71 < q ∧ q ≤ 211) →
    (∀ a t f : ℕ, 1 ≤ f → t.Prime → m = a * t ^ f → ¬ t ∣ a →
      0 < 27 * a ^ 2 - 26 * sigma 1 (a ^ 2) ∧
      t = (27 * a ^ 2) / (27 * a ^ 2 - 26 * sigma 1 (a ^ 2)) ∧
      ∃ r : ℕ, 26 * sigma 1 (a ^ 2) + 1 = t + t ^ 2 * r) →
    m.factorization 71 = 4 → 37 * 5113 * 3462179509 ∣ sigma 1 (m ^ 2) → False

/-- Subcase `5 ≤ v_71(m)` with abundancy and last-prime constraints. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 71 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 73) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 →
    71 ∣ m →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ 71 < q ∧ q ≤ 211) →
    (∀ a t f : ℕ, 1 ≤ f → t.Prime → m = a * t ^ f → ¬ t ∣ a →
      0 < 27 * a ^ 2 - 26 * sigma 1 (a ^ 2) ∧
      t = (27 * a ^ 2) / (27 * a ^ 2 - 26 * sigma 1 (a ^ 2)) ∧
      ∃ r : ℕ, 26 * sigma 1 (a ^ 2) + 1 = t + t ^ 2 * r) →
    5 ≤ m.factorization 71 → False

section Helpers
open Classical

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma last_prime_identity {m a t f : ℕ} (hm0 : m ≠ 0) (ht : t.Prime) (hf : 1 ≤ f)
    (hm : m = a * t ^ f) (hnd : ¬ t ∣ a)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    0 < 27 * a ^ 2 - 26 * sigma 1 (a ^ 2) ∧
    t = (27 * a ^ 2) / (27 * a ^ 2 - 26 * sigma 1 (a ^ 2)) ∧
    ∃ r : ℕ, 26 * sigma 1 (a ^ 2) + 1 = t + t ^ 2 * r := by
  set A := 27 * a ^ 2
  set B := 26 * sigma 1 (a ^ 2)
  set D := A - B
  set T := t ^ (2 * f)
  set S0 := ∑ i ∈ range (2 * f), t ^ i
  set S := ∑ i ∈ range (2 * f + 1), t ^ i
  have ht2 : 2 ≤ t := ht.two_le
  have hTpos : 0 < T := pow_pos ht.pos _
  have ha_pos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    rw [ha0, zero_mul] at hm
    exact hm0 hm
  have hBpos : 0 < B := by
    have : 0 < sigma 1 (a ^ 2) := lt_of_lt_of_le (pow_pos ha_pos 2) (self_le_sigma_one (pow_ne_zero 2 ha_pos.ne'))
    dsimp [B]; positivity
  -- m^2 = a^2 * T
  have hm_sq : m ^ 2 = a ^ 2 * T := by
    rw [hm, mul_pow]
    dsimp [T]
    rw [← pow_mul]
    congr 1
    ring
  -- sigma multiplicativity
  have hcop : Nat.Coprime a t := (ht.coprime_iff_not_dvd.mpr hnd).symm
  have hcop2 : Nat.Coprime (a ^ 2) (t ^ (2 * f)) := hcop.pow 2 (2 * f)
  have hsig : sigma 1 (m ^ 2) = sigma 1 (a ^ 2) * S := by
    rw [hm_sq]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop2]
    congr 1
    exact sigma_one_apply_prime_pow ht
  have hSsplit : S = S0 + T := by
    dsimp [S, S0, T]
    rw [Finset.sum_range_succ]
  have hSgeom : (t - 1) * S = T * t - 1 := by
    dsimp [S, T]
    rw [mul_comm, geom_sum_mul_of_one_le ht.one_le]
    rw [pow_succ]
  have hS0_eq : S0 = 1 + t * ∑ i ∈ range (2 * f - 1), t ^ i := by
    have hf2 : 2 * f = (2 * f - 1) + 1 := by omega
    calc S0 = ∑ i ∈ range ((2 * f - 1) + 1), t ^ i := by
          dsimp [S0]; rw [← hf2]
      _ = t * ∑ i ∈ range (2 * f - 1), t ^ i + 1 := geom_sum_succ
      _ = 1 + t * ∑ i ∈ range (2 * f - 1), t ^ i := by ring
  have hS0ge : 1 ≤ S0 := by
    have h0 : 0 ∈ range (2 * f) := by simp; omega
    have := Finset.single_le_sum (f := fun i => t ^ i) (fun i _ => Nat.zero_le _) h0
    simpa [S0] using this
  -- equation 26 sigma(m^2) = 27 m^2 - 1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m1 : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by decide) hm1
  have h27m : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m1] at heq ⊢
    linarith only [heq]
  have hmain : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by omega
  -- B*S + 1 = A*T
  have hBS : B * S + 1 = A * T := by
    have h1 : B * S + 1 = 26 * sigma 1 (m ^ 2) + 1 := by
      rw [hsig]; dsimp [B]; ring
    rw [h1, hmain, hm_sq]; dsimp [A]; ring
  -- D*T = B*S0 + 1 in Z
  have hDTz : ((A : ℤ) - B) * T = B * S0 + 1 := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hBS
    push_cast at h
    rw [hSsplit] at h
    push_cast at h
    linarith only [h]
  have hAB : B < A := by
    have hR : (0 : ℤ) < (B : ℤ) * S0 + 1 := by
      have hBz : (0 : ℤ) < B := by exact_mod_cast hBpos
      have hS0z : (0 : ℤ) ≤ S0 := by exact_mod_cast (Nat.zero_le S0)
      nlinarith
    have hprod : (0 : ℤ) < ((A : ℤ) - B) * T := by rw [hDTz]; exact hR
    have hposT : (0 : ℤ) < T := by exact_mod_cast hTpos
    have hposD : (0 : ℤ) < (A : ℤ) - B :=
      pos_of_mul_pos_left hprod (le_of_lt hposT)
    omega
  have hDT : D * T = B * S0 + 1 := by
    have hDcast : (D : ℤ) = (A : ℤ) - B := by
      dsimp [D]
      rw [Nat.cast_sub hAB.le]
    have : ((D * T : ℕ) : ℤ) = ((B * S0 + 1 : ℕ) : ℤ) := by
      push_cast
      rw [hDcast]
      exact hDTz
    exact_mod_cast this
  -- equation 2: (A - D*t)*T = B+1-t in Z
  have hEq2z : ((A : ℤ) - (D : ℤ) * t) * T = B + 1 - t := by
    have hBSz : (B : ℤ) * S = (A : ℤ) * T - 1 := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hBS
      push_cast at h
      linarith only [h]
    have hGz : ((t : ℤ) - 1) * S = (T : ℤ) * t - 1 := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hSgeom
      have hTt1 : 1 ≤ T * t := Nat.succ_le_of_lt (Nat.mul_pos hTpos ht.pos)
      push_cast at h
      rw [Nat.cast_sub ht.one_le, Nat.cast_sub hTt1] at h
      push_cast at h
      linarith only [h]
    have hDcast : (D : ℤ) = (A : ℤ) - B := by
      dsimp [D]
      rw [Nat.cast_sub hAB.le]
    rw [hDcast]
    linear_combination ((t : ℤ) - 1) * hBSz - (B : ℤ) * hGz
  -- t | B+1
  have ht_dvd_B1 : t ∣ B + 1 := by
    have hTZ : (T : ZMod t) = 0 := by
      dsimp [T]
      rw [Nat.cast_pow]
      have htZ : (t : ZMod t) = 0 := ZMod.natCast_self t
      rw [htZ]
      rw [zero_pow]
      omega
    have hS0Z : (S0 : ZMod t) = 1 := by
      rw [hS0_eq]
      push_cast
      have htZ : (t : ZMod t) = 0 := ZMod.natCast_self t
      rw [htZ]
      ring
    have hcast : ((B : ZMod t) * (S0 : ZMod t) + 1) = (D : ZMod t) * (T : ZMod t) := by
      have h := congrArg (Nat.cast : ℕ → ZMod t) hDT
      push_cast at h
      exact h.symm
    rw [hS0Z, hTZ, mul_zero] at hcast
    have hz : ((B + 1 : ℕ) : ZMod t) = 0 := by push_cast; linear_combination hcast
    exact (ZMod.natCast_eq_zero_iff (B + 1) t).mp hz
  have hBt_le : t ≤ B + 1 := Nat.le_of_dvd (Nat.succ_pos B) ht_dvd_B1
  have hRHSz_ge : (0 : ℤ) ≤ (B : ℤ) + 1 - t := by
    have : (t : ℤ) ≤ (B : ℤ) + 1 := by exact_mod_cast hBt_le
    omega
  have hA_Dt_ge : (0 : ℤ) ≤ (A : ℤ) - (D : ℤ) * t := by
    have hTzpos : (0 : ℤ) < T := by exact_mod_cast hTpos
    by_contra hneg
    push Not at hneg
    have hlt : (A : ℤ) - (D : ℤ) * t < 0 := hneg
    have hmul := mul_neg_of_neg_of_pos hlt hTzpos
    rw [hEq2z] at hmul
    linarith only [hmul, hRHSz_ge]
  have hA_lt : (A : ℤ) < (D : ℤ) * ((t : ℤ) + 1) := by
    have hTzpos : (0 : ℤ) < T := by exact_mod_cast hTpos
    have hDT_ge : B + 1 ≤ D * T := by
      have : B * 1 + 1 ≤ B * S0 + 1 := by
        have := Nat.mul_le_mul_left B hS0ge
        omega
      omega
    have hB1t_le : B + 1 - t ≤ B := by omega
    have hRHS_lt : (B : ℤ) + 1 - t < (D : ℤ) * T := by
      have h1 : ((B + 1 - t : ℕ) : ℤ) ≤ B := by exact_mod_cast hB1t_le
      have h2 : (B : ℤ) < (D : ℤ) * T := by
        have hbz : ((B + 1 : ℕ) : ℤ) ≤ ((D * T : ℕ) : ℤ) := by exact_mod_cast hDT_ge
        push_cast at hbz
        linarith only [hbz]
      have hcastR : ((B : ℤ) + 1 - t) = ((B + 1 - t : ℕ) : ℤ) := by
        have : t ≤ B + 1 := hBt_le
        omega
      omega
    rw [← hEq2z] at hRHS_lt
    have : (A : ℤ) - (D : ℤ) * t < (D : ℤ) :=
      lt_of_mul_lt_mul_right hRHS_lt (le_of_lt hTzpos)
    linarith
  -- convert to Nat bounds
  have hDt_le_A : D * t ≤ A := by
    have : ((D * t : ℕ) : ℤ) ≤ A := by
      push_cast
      have : (D : ℤ) * t ≤ A := by linarith only [hA_Dt_ge]
      linarith only [this]
    exact_mod_cast this
  have hA_lt_nat : A < D * (t + 1) := by
    have : (A : ℤ) < ((D * (t + 1) : ℕ) : ℤ) := by
      push_cast
      have : (A : ℤ) < (D : ℤ) * ((t : ℤ) + 1) := hA_lt
      linarith only [this]
    exact_mod_cast this
  have hDpos : 0 < D := by
    dsimp [D]; omega
  -- Eq2 in Nat
  have hEq2nat : (A - D * t) * T = B + 1 - t := by
    have hcast1 : ((A - D * t : ℕ) : ℤ) = (A : ℤ) - (D : ℤ) * t := by
      rw [Nat.cast_sub (show D * t ≤ A from hDt_le_A)]; push_cast; ring
    have hcast2 : ((B + 1 - t : ℕ) : ℤ) = (B : ℤ) + 1 - t := by
      have : (t : ℤ) ≤ (B : ℤ) + 1 := by exact_mod_cast hBt_le
      omega
    have : (((A - D * t) * T : ℕ) : ℤ) = ((B + 1 - t : ℕ) : ℤ) := by
      push_cast
      rw [hcast1, hcast2]
      exact hEq2z
    exact_mod_cast this
  refine ⟨hDpos, ?_, ?_⟩
  · -- t = A / D
    exact (Nat.div_eq_of_lt_le (by rw [mul_comm]; exact hDt_le_A)
      (by rw [mul_comm]; exact hA_lt_nat)).symm
  · -- t^2 | B+1-t
    have hTdvd : t ^ 2 ∣ T := by
      dsimp [T]
      refine ⟨t ^ (2 * f - 2), ?_⟩
      rw [← pow_add]
      congr 1
      omega
    have hdvd : t ^ 2 ∣ B + 1 - t := by
      rw [← hEq2nat]
      exact dvd_mul_of_dvd_right hTdvd _
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨r, ?_⟩
    omega

private def geom (p e : ℕ) : ℕ :=
  if 1 < p then (p^(e+1)-1)/(p-1) else ∑ i ∈ range (e+1), p^i

private theorem geom_eq (p e : ℕ) : geom p e = ∑ i ∈ range (e+1), p^i := by
  unfold geom
  split
  next h =>
    rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (show 0 < p-1 by omega)]
  next => rfl

private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom_eq, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private lemma omega6_decompose {m : ℕ} (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try omega
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
     Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma geom_pred_mul_le {p k : ℕ} (hp : 2 ≤ p) :
    (p - 1) * geom p k ≤ p * p ^ k := by
  have hbase : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have hg : (p - 1) * geom p k + 1 = p ^ (k + 1) := by
    rw [geom_eq, mul_comm (p - 1)]
    simpa only [hbase] using geom_sum_mul_add (p - 1) (k + 1)
  have hlt : (p - 1) * geom p k < p ^ (k + 1) := by omega
  rw [pow_succ] at hlt
  exact le_of_lt (lt_of_lt_of_eq hlt (mul_comm _ _))

private lemma geom_71_4 : 5 ∣ geom 71 4 := by norm_num [geom]
private lemma geom_71_6 : 7 ∣ geom 71 6 := by norm_num [geom]
private lemma geom_71_2 : geom 71 2 = 5113 := by norm_num [geom]
private lemma geom_71_8 : geom 71 8 = 37 * 5113 * 3462179509 := by norm_num [geom]

private lemma geom_dvd_sigma {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpd : p ∣ n) :
    geom p (n.factorization p) ∣ sigma 1 n := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn⟩
  rw [sigma_one_apply, sigma_geom hn]
  exact Finset.dvd_prod_of_mem (fun q => geom q (n.factorization q)) hmem

private lemma not_fac71_2 {m : ℕ} (hm0 : m ≠ 0) (h71 : 71 ∣ m)
    (hs5 : ¬ 5 ∣ sigma 1 (m ^ 2)) : m.factorization 71 ≠ 2 := by
  intro he
  have hn : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hdvd : 71 ∣ m ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left h71 m
  have hgd : geom 71 ((m ^ 2).factorization 71) ∣ sigma 1 (m ^ 2) :=
    geom_dvd_sigma hn (by norm_num) hdvd
  have hfac : (m ^ 2).factorization 71 = 2 * m.factorization 71 := by
    rw [Nat.factorization_pow]
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
    ring
  rw [he] at hfac
  rw [hfac] at hgd
  exact hs5 (dvd_trans geom_71_4 hgd)

private lemma not_fac71_3 {m : ℕ} (hm0 : m ≠ 0) (h71 : 71 ∣ m)
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) : m.factorization 71 ≠ 3 := by
  intro he
  have hn : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hdvd : 71 ∣ m ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left h71 m
  have hgd : geom 71 ((m ^ 2).factorization 71) ∣ sigma 1 (m ^ 2) :=
    geom_dvd_sigma hn (by norm_num) hdvd
  have hfac : (m ^ 2).factorization 71 = 2 * m.factorization 71 := by
    rw [Nat.factorization_pow]
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
    ring
  rw [he] at hfac
  rw [hfac] at hgd
  exact hs7 (dvd_trans geom_71_6 hgd)

private lemma fac71_1_div {m : ℕ} (hm0 : m ≠ 0) (h71 : 71 ∣ m)
    (he : m.factorization 71 = 1) : 5113 ∣ sigma 1 (m ^ 2) := by
  have hn : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hdvd : 71 ∣ m ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left h71 m
  have hgd : geom 71 ((m ^ 2).factorization 71) ∣ sigma 1 (m ^ 2) :=
    geom_dvd_sigma hn (by norm_num) hdvd
  have hfac : (m ^ 2).factorization 71 = 2 * m.factorization 71 := by
    rw [Nat.factorization_pow]
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
    ring
  rw [he] at hfac
  rw [hfac, geom_71_2] at hgd
  exact hgd

private lemma fac71_4_div {m : ℕ} (hm0 : m ≠ 0) (h71 : 71 ∣ m)
    (he : m.factorization 71 = 4) : 37 * 5113 * 3462179509 ∣ sigma 1 (m ^ 2) := by
  have hn : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hdvd : 71 ∣ m ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left h71 m
  have hgd : geom 71 ((m ^ 2).factorization 71) ∣ sigma 1 (m ^ 2) :=
    geom_dvd_sigma hn (by norm_num) hdvd
  have hfac : (m ^ 2).factorization 71 = 2 * m.factorization 71 := by
    rw [Nat.factorization_pow]
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
    ring
  rw [he] at hfac
  rw [hfac, geom_71_8] at hgd
  exact hgd

private lemma second_prime_le_211 {m : ℕ} (hm0 : m ≠ 0)
    (hc6 : m.primeFactors.card = 6)
    (hge71 : ∀ p : ℕ, p.Prime → p ∣ m → 71 ≤ p)
    (h71 : 71 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ 71 < q ∧ q ≤ 211 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hc6
  have hp1_71 : p1 = 71 := by
    have hle : p1 ≤ 71 := by
      have hmem : (71 : ℕ) ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, h71, hm0⟩
      rw [hpf] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;> omega
    have hge : 71 ≤ p1 := hge71 p1 hp1 h1d
    omega
  by_contra hno
  push Not at hno
  have hge223 : ∀ q : ℕ, q.Prime → q ∣ m → 71 < q → 223 ≤ q := by
    intro q hq hqd hgt
    have hq211 : 211 < q := hno q hq hqd hgt
    by_contra hlt
    push Not at hlt
    have hqle : q ≤ 222 := by omega
    interval_cases q <;> exact absurd hq (by norm_num)
  have h2_223 : 223 ≤ p2 := hge223 p2 hp2 h2d (by omega)
  have h3_223 : 223 ≤ p3 := hge223 p3 hp3 h3d (by omega)
  have h4_223 : 223 ≤ p4 := hge223 p4 hp4 h4d (by omega)
  have h5_223 : 223 ≤ p5 := hge223 p5 hp5 h5d (by omega)
  have h6_223 : 223 ≤ p6 := hge223 p6 hp6 h6d (by omega)
  let n := m ^ 2
  let S := n.primeFactors
  let P := ∏ p ∈ S, (p - 1)
  let R := ∏ p ∈ S, p
  have hn : n ≠ 0 := pow_ne_zero 2 hm0
  have hS : S = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    dsimp [S, n]
    rw [Nat.primeFactors_pow _ (by decide), hpf]
  have hPσ : P * sigma 1 n ≤ R * n := by
    have hσ : sigma 1 n = ∏ p ∈ S, geom p (n.factorization p) := by
      rw [sigma_one_apply]
      exact sigma_geom hn
    rw [hσ]
    dsimp [P, R]
    rw [← Finset.prod_mul_distrib]
    have hstep : ∏ p ∈ S, ((p - 1) * geom p (n.factorization p)) ≤
        ∏ p ∈ S, (p * p ^ (n.factorization p)) := by
      refine Finset.prod_le_prod (fun p hp => Nat.zero_le _) ?_
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact geom_pred_mul_le hpp.two_le
    refine le_trans hstep ?_
    rw [Finset.prod_mul_distrib]
    have hprod : (∏ x ∈ S, x ^ n.factorization x) = n := by
      dsimp [S]
      exact (Nat.prod_primeFactors_pow_factorization hn).symm
    rw [hprod]
  have h27 : 26 * sigma 1 n = 27 * n - 1 := by
    have hsig_ge : n ≤ sigma 1 n := self_le_sigma_one hn
    have hn1 : 1 ≤ n := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
    have h27n1 : 1 ≤ 27 * n := Nat.mul_pos (by decide) hn1
    have heq' : 26 * (sigma 1 n - n) = n - 1 := by simpa [n] using heq
    zify [hn1, hsig_ge, h27n1] at heq' ⊢
    linarith only [heq']
  have hle : (27 * n - 1) * P ≤ 26 * R * n := by
    have h := Nat.mul_le_mul_left 26 hPσ
    have hrew : (27 * n - 1) * P = 26 * (P * sigma 1 n) := by rw [← h27]; ring
    calc (27 * n - 1) * P = 26 * (P * sigma 1 n) := hrew
      _ ≤ 26 * (R * n) := h
      _ = 26 * R * n := by ring
  -- explicit products
  have hPexp : P = (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) := by
    dsimp [P]
    rw [hS]
    rw [Finset.prod_insert (s := ({p2, p3, p4, p5, p6} : Finset ℕ))
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [Finset.prod_insert (s := ({p3, p4, p5, p6} : Finset ℕ))
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [Finset.prod_insert (s := ({p4, p5, p6} : Finset ℕ))
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [Finset.prod_insert (s := ({p5, p6} : Finset ℕ))
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [Finset.prod_insert (s := ({p6} : Finset ℕ))
      (by simp only [Finset.mem_singleton]; omega)]
    rw [Finset.prod_singleton]
    ring
  have hRexp : R = p1 * p2 * p3 * p4 * p5 * p6 := by
    dsimp [R]
    rw [hS]
    rw [Finset.prod_insert (s := ({p2, p3, p4, p5, p6} : Finset ℕ))
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [Finset.prod_insert (s := ({p3, p4, p5, p6} : Finset ℕ))
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [Finset.prod_insert (s := ({p4, p5, p6} : Finset ℕ))
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [Finset.prod_insert (s := ({p5, p6} : Finset ℕ))
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [Finset.prod_insert (s := ({p6} : Finset ℕ))
      (by simp only [Finset.mem_singleton]; omega)]
    rw [Finset.prod_singleton]
    ring
  have hRltP : 26 * R < 27 * P := by
    rw [hPexp, hRexp, hp1_71]
    have s2 : p2 * 222 ≤ 223 * (p2 - 1) := by omega
    have s3 : p3 * 222 ≤ 223 * (p3 - 1) := by omega
    have s4 : p4 * 222 ≤ 223 * (p4 - 1) := by omega
    have s5 : p5 * 222 ≤ 223 * (p5 - 1) := by omega
    have s6 : p6 * 222 ≤ 223 * (p6 - 1) := by omega
    have q23 : (p2 * p3) * 222 ^ 2 ≤ 223 ^ 2 * ((p2 - 1) * (p3 - 1)) := by
      calc (p2 * p3) * 222 ^ 2 = (p2 * 222) * (p3 * 222) := by ring
        _ ≤ (223 * (p2 - 1)) * (223 * (p3 - 1)) := Nat.mul_le_mul s2 s3
        _ = 223 ^ 2 * ((p2 - 1) * (p3 - 1)) := by ring
    have q234 : (p2 * p3 * p4) * 222 ^ 3 ≤ 223 ^ 3 * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by
      calc (p2 * p3 * p4) * 222 ^ 3
          = ((p2 * p3) * 222 ^ 2) * (p4 * 222) := by ring
        _ ≤ (223 ^ 2 * ((p2 - 1) * (p3 - 1))) * (223 * (p4 - 1)) := Nat.mul_le_mul q23 s4
        _ = 223 ^ 3 * ((p2 - 1) * (p3 - 1) * (p4 - 1)) := by ring
    have q2345 : (p2 * p3 * p4 * p5) * 222 ^ 4 ≤
        223 ^ 4 * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) := by
      calc (p2 * p3 * p4 * p5) * 222 ^ 4
          = ((p2 * p3 * p4) * 222 ^ 3) * (p5 * 222) := by ring
        _ ≤ (223 ^ 3 * ((p2 - 1) * (p3 - 1) * (p4 - 1))) * (223 * (p5 - 1)) :=
            Nat.mul_le_mul q234 s5
        _ = 223 ^ 4 * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) := by ring
    have q23456 : (p2 * p3 * p4 * p5 * p6) * 222 ^ 5 ≤
        223 ^ 5 * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) := by
      calc (p2 * p3 * p4 * p5 * p6) * 222 ^ 5
          = ((p2 * p3 * p4 * p5) * 222 ^ 4) * (p6 * 222) := by ring
        _ ≤ (223 ^ 4 * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1))) * (223 * (p6 - 1)) :=
            Nat.mul_le_mul q2345 s6
        _ = 223 ^ 5 * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) := by ring
    have hnum : 26 * 71 * 223 ^ 5 < 27 * 70 * 222 ^ 5 := by norm_num
    have h2m : 0 < p2 - 1 := by omega
    have h3m : 0 < p3 - 1 := by omega
    have h4m : 0 < p4 - 1 := by omega
    have h5m : 0 < p5 - 1 := by omega
    have h6m : 0 < p6 - 1 := by omega
    have hQpos : 0 < (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) := by
      positivity
    have hmain : (26 * (71 * (p2 * p3 * p4 * p5 * p6))) * 222 ^ 5 <
        (27 * (70 * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)))) * 222 ^ 5 := by
      calc (26 * (71 * (p2 * p3 * p4 * p5 * p6))) * 222 ^ 5
          = (26 * 71) * ((p2 * p3 * p4 * p5 * p6) * 222 ^ 5) := by ring
        _ ≤ (26 * 71) * (223 ^ 5 * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1))) :=
            Nat.mul_le_mul_left _ q23456
        _ = (26 * 71 * 223 ^ 5) * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) := by ring
        _ < (27 * 70 * 222 ^ 5) * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) :=
            Nat.mul_lt_mul_of_pos_right hnum hQpos
        _ = (27 * (70 * ((p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)))) * 222 ^ 5 := by ring
    have hfinal := Nat.lt_of_mul_lt_mul_right hmain
    simpa only [mul_assoc, Nat.reduceSub] using hfinal
  -- P < n
  have hP_lt_n : P < n := by
    have hP_lt_R : P < R := by
      dsimp [P, R]
      refine Finset.prod_lt_prod_of_nonempty ?_ ?_ ?_
      · intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have := hpp.two_le
        omega
      · intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have := hpp.two_le
        omega
      · rw [hS]
        exact ⟨p1, by simp⟩
    have hR_le_n : R ≤ n := by
      dsimp [R, n]
      have h1 : (∏ p ∈ (m ^ 2).primeFactors, p) ≤
          ∏ p ∈ (m ^ 2).primeFactors, p ^ (m ^ 2).factorization p := by
        refine Finset.prod_le_prod (fun p hp => Nat.zero_le _) ?_
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ m ^ 2 := Nat.dvd_of_mem_primeFactors hp
        have hk : (m ^ 2).factorization p ≠ 0 :=
          (hpp.factorization_pos_of_dvd (pow_ne_zero 2 hm0) hpd).ne'
        exact le_self_pow hpp.one_le hk
      exact le_trans h1 (le_of_eq (Nat.prod_primeFactors_pow_factorization
        (n := m ^ 2) (pow_ne_zero 2 hm0)).symm)
    omega
  -- final contradiction
  have hPpos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos (fun p hp => by
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have := hpp.two_le
      omega)
  have hn0 : 0 < n := by positivity
  have hleZ : ((27 * n - 1 : ℕ) : ℤ) * P ≤ ((26 * R * n : ℕ) : ℤ) := by
    exact_mod_cast hle
  have h27n : 1 ≤ 27 * n := by omega
  have hrew : ((27 * n - 1 : ℕ) : ℤ) = 27 * (n : ℤ) - 1 := by
    rw [Nat.cast_sub h27n]; push_cast; ring
  rw [hrew] at hleZ
  have hleZ' : (27 * (n : ℤ) - 1) * P ≤ 26 * R * n := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hleZ
  have hRltPZ : (26 : ℤ) * R < 27 * P := by exact_mod_cast hRltP
  have hP_lt_nZ : (P : ℤ) < n := by exact_mod_cast hP_lt_n
  have hPposZ : (0 : ℤ) < P := by exact_mod_cast hPpos
  have hn0Z : (0 : ℤ) < n := by exact_mod_cast hn0
  have hRleZ : 26 * (R : ℤ) ≤ 27 * P - 1 := by omega
  have h1 := mul_le_mul_of_nonneg_right hRleZ (le_of_lt hn0Z)
  have h2 : (27 * P - 1) * n < (27 * (n : ℤ) - 1) * P := by
    nlinarith [hP_lt_nZ]
  have h3 : (26 * (R : ℤ)) * n < (27 * (n : ℤ) - 1) * P := lt_of_le_of_lt h1 h2
  linarith only [hleZ', h3]

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 m hodd hc6 hge71 hle73 hm3 hm7 h841 h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq h71
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hne2 : m.factorization 71 ≠ 2 := not_fac71_2 hm0 h71 hs5
  have hne3 : m.factorization 71 ≠ 3 := not_fac71_3 hm0 h71 hs7
  have hge1 : 1 ≤ m.factorization 71 :=
    (show Nat.Prime 71 by norm_num).factorization_pos_of_dvd hm0 h71
  have hp2 : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ 71 < q ∧ q ≤ 211 :=
    second_prime_le_211 hm0 hc6 hge71 h71 heq
  have hlast : ∀ a t f : ℕ, 1 ≤ f → t.Prime → m = a * t ^ f → ¬ t ∣ a →
      0 < 27 * a ^ 2 - 26 * sigma 1 (a ^ 2) ∧
      t = (27 * a ^ 2) / (27 * a ^ 2 - 26 * sigma 1 (a ^ 2)) ∧
      ∃ r : ℕ, 26 * sigma 1 (a ^ 2) + 1 = t + t ^ 2 * r := by
    intro a t f hf ht hm hnd
    exact last_prime_identity hm0 ht hf hm hnd heq
  have hcases : m.factorization 71 = 1 ∨ m.factorization 71 = 4 ∨
      5 ≤ m.factorization 71 := by omega
  rcases hcases with he | he | he
  · exact h1 m hodd hc6 hge71 hle73 hm3 hm7 h841 h6889 hs_e
      hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq h71
      hp2 hlast he (fac71_1_div hm0 h71 he)
  · exact h2 m hodd hc6 hge71 hle73 hm3 hm7 h841 h6889 hs_e
      hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq h71
      hp2 hlast he (fac71_4_div hm0 h71 he)
  · exact h3 m hodd hc6 hge71 hle73 hm3 hm7 h841 h6889 hs_e
      hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4d heq h71
      hp2 hlast he

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

end
