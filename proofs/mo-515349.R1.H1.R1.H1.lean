import OMAReductions.R_mo_515349_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_515349_R1_H1_R1_H1

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators

/-- Reciprocal arithmetic function: 0 at 0, 1/n for n >= 1. -/
noncomputable def invArith : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (n : ℝ)⁻¹
  map_zero' := by simp

lemma invArith_apply {n : ℕ} (hn : n ≠ 0) : invArith n = (n : ℝ)⁻¹ := by
  simp [invArith, hn]

lemma invArith_isMultiplicative : invArith.IsMultiplicative := by
  constructor
  · simp [invArith]
  · intro m n _
    by_cases hm : m = 0
    · simp [hm, invArith]
    by_cases hn : n = 0
    · simp [hn, invArith]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp [invArith, hm, hn, hmn]
    ring

/-- Product of all primes up to z. -/
def primorial (z : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, p

lemma primorial_squarefree (z : ℕ) : Squarefree (primorial z) := by
  unfold primorial
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hdvd : p ∣ ∏ q ∈ (Finset.Icc 1 z).filter Nat.Prime, q :=
    dvd_trans (dvd_mul_right p p) hsq
  have hmem : p ∈ (Finset.Icc 1 z).filter Nat.Prime := by
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
    have hqp : q.Prime := (mem_filter.mp hq).2
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq (Nat.prime_iff.mpr hp.prime) hqp).mp hpq
    rwa [heq]
  have hprod : ∏ q ∈ (Finset.Icc 1 z).filter Nat.Prime, q =
      p * ∏ q ∈ ((Finset.Icc 1 z).filter Nat.Prime).erase p, q :=
    (Finset.mul_prod_erase _ _ hmem).symm
  rw [hprod] at hsq
  have hndvd : ¬ p ∣ ∏ q ∈ ((Finset.Icc 1 z).filter Nat.Prime).erase p, q := by
    intro h
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    have hne : q ≠ p := ne_of_mem_erase hq
    have hqp : q.Prime := (mem_filter.mp (mem_of_mem_erase hq)).2
    exact hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_iff.mpr hp.prime) hqp).mp hpq).symm
  exact hndvd ((mul_dvd_mul_iff_left hp.ne_zero).mp hsq)

lemma prime_dvd_primorial_iff {z p : ℕ} (hp : p.Prime) :
    p ∣ primorial z ↔ p ≤ z := by
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    have hqp : q.Prime := (mem_filter.mp hq).2
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    exact heq ▸ (mem_Icc.mp (mem_filter.mp hq).1).2
  · intro hle
    exact Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hle⟩, hp⟩)

/-- The bounding sieve for integers in (a, a + L] sifted by primes <= z. -/
noncomputable def intervalSieve (a L z : ℕ) : BoundingSieve where
  support := Finset.Ioc a (a + L)
  prodPrimes := primorial z
  prodPrimes_squarefree := primorial_squarefree z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (L : ℝ)
  nu := invArith
  nu_mult := invArith_isMultiplicative
  nu_pos_of_prime := fun p hp _ => by
    rw [invArith_apply hp.ne_zero]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    rw [invArith_apply hp.ne_zero]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma card_multiples_Ioc (a L d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc a (a + L)).filter (fun n => d ∣ n)).card = (a + L) / d - a / d := by
  have haux : ∀ M : ℕ, ((Finset.Ioc 0 M).filter (fun n => d ∣ n)).card = M / d := by
    intro M
    have : (Finset.Ioc 0 M).filter (fun n => d ∣ n) =
        (Finset.Icc 1 (M / d)).image (fun k => d * k) := by
      ext n
      simp only [mem_filter, mem_Ioc, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨h0, hle⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk; push_neg at hk; interval_cases k; simp at h0
        · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hkle⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd hk1, ?_⟩, dvd_mul_right d k⟩
        have := (Nat.le_div_iff_mul_le hd).mp hkle; linarith
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h)]
    simp
  have hdisj : Disjoint ((Finset.Ioc 0 a).filter (fun n => d ∣ n))
      ((Finset.Ioc a (a + L)).filter (fun n => d ∣ n)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter, mem_Ioc] at hx1 hx2
    omega
  have hunion : (Finset.Ioc 0 a).filter (fun n => d ∣ n) ∪
      (Finset.Ioc a (a + L)).filter (fun n => d ∣ n) =
      (Finset.Ioc 0 (a + L)).filter (fun n => d ∣ n) := by
    ext x
    simp only [mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) <;> exact ⟨⟨by omega, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hxa : x ≤ a
      · exact Or.inl ⟨⟨h1, hxa⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, haux (a + L), haux a] at hcard
  omega

lemma abs_rem_le_one (a L z d : ℕ) (hd : 0 < d) :
    |(intervalSieve a L z).rem d| ≤ 1 := by
  simp only [BoundingSieve.rem, BoundingSieve.multSum, intervalSieve]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_multiples_Ioc a L d hd, invArith_apply hd.ne']
  have h1 : d * ((a + L) / d) ≤ a + L := Nat.mul_div_le (a + L) d
  have h2 : a + L < d * ((a + L) / d) + d := by
    have := Nat.lt_div_mul_add (a := a + L) hd; linarith
  have h3 : d * (a / d) ≤ a := Nat.mul_div_le a d
  have h4 : a < d * (a / d) + d := by
    have := Nat.lt_div_mul_add (a := a) hd; linarith
  have hle : a / d ≤ (a + L) / d := Nat.div_le_div_right (Nat.le_add_right a L)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Nat.cast_sub hle, abs_le]
  have h1r : (d : ℝ) * (((a + L) / d : ℕ) : ℝ) ≤ (a : ℝ) + L := by exact_mod_cast h1
  have h2r : (a : ℝ) + L < (d : ℝ) * (((a + L) / d : ℕ) : ℝ) + d := by exact_mod_cast h2
  have h3r : (d : ℝ) * ((a / d : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h3
  have h4r : (a : ℝ) < (d : ℝ) * ((a / d : ℕ) : ℝ) + d := by exact_mod_cast h4
  have hmulL : (d : ℝ) * ((d : ℝ)⁻¹ * L) = L := by field_simp
  constructor
  · have : -((d : ℝ)) ≤ (d : ℝ) * ((((a + L) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - (d : ℝ)⁻¹ * L) := by
      linarith
    nlinarith
  · have : (d : ℝ) * ((((a + L) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - (d : ℝ)⁻¹ * L) ≤ d := by
      linarith
    nlinarith

/-- Selberg divisor sum G(z) = sum_{l | P, l <= z} g(l). -/
noncomputable def selbergG (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ (s.prodPrimes.divisors).filter (· ≤ z), s.selbergTerms l

lemma selbergG_pos (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) : 0 < selbergG s z := by
  unfold selbergG
  have h1mem : 1 ∈ (s.prodPrimes.divisors).filter (· ≤ z) := by
    simp [Nat.mem_divisors, s.prodPrimes_ne_zero, hz]
  calc (0 : ℝ) < s.selbergTerms 1 := s.selbergTerms_pos (one_dvd _)
    _ ≤ ∑ l ∈ (s.prodPrimes.divisors).filter (· ≤ z), s.selbergTerms l :=
      Finset.single_le_sum (fun l hl => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)).le) h1mem

/-- Optimal Selberg weights supported on d | P, d <= z. -/
noncomputable def selbergW (s : BoundingSieve) (z : ℕ) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes ∧ d ≤ z then
    ((μ d : ℤ) : ℝ) / (selbergG s z * s.nu d) *
      ∑ l ∈ (s.prodPrimes.divisors).filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l
  else 0

lemma selbergW_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) : selbergW s z 1 = 1 := by
  unfold selbergW
  have h1 : (1 : ℕ) ∣ s.prodPrimes ∧ 1 ≤ z := ⟨one_dvd _, hz⟩
  rw [if_pos h1]
  have hG : selbergG s z ≠ 0 := (selbergG_pos s z hz).ne'
  have hnu : s.nu 1 = 1 := s.nu_mult.map_one
  have hmu : (μ 1 : ℤ) = 1 := by simp
  have hsum : ∑ l ∈ (s.prodPrimes.divisors).filter (fun l => 1 ∣ l ∧ l ≤ z), s.selbergTerms l =
      selbergG s z := by
    unfold selbergG; congr 1; ext l; simp
  rw [hnu, hmu, hsum]
  push_cast
  field_simp

lemma selbergW_diag (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) {l : ℕ}
    (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergW s z d else 0) =
      if l ≤ z then ((μ l : ℤ) : ℝ) / selbergG s z * s.selbergTerms l else 0 := by
  have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hlP
  have hG : selbergG s z ≠ 0 := (selbergG_pos s z hz).ne'
  have hstep1 : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergW s z d else 0) =
      ∑ d ∈ (s.prodPrimes.divisors).filter (fun d => l ∣ d ∧ d ≤ z),
        (((μ d : ℤ) : ℝ) / selbergG s z) *
          ∑ m ∈ (s.prodPrimes.divisors).filter (fun m => d ∣ m ∧ m ≤ z), s.selbergTerms m := by
    rw [← Finset.sum_filter]
    have : (s.prodPrimes.divisors).filter (fun d => l ∣ d ∧ d ≤ z) ⊆
        (s.prodPrimes.divisors).filter (fun d => l ∣ d) := fun d hd => by
      simp only [mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩
    rw [← Finset.sum_subset this]
    · refine Finset.sum_congr rfl fun d hd => ?_
      simp only [mem_filter] at hd
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd.1
      unfold selbergW
      rw [if_pos ⟨hdP, hd.2.2⟩]
      have hnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
      field_simp
    · intro d hd hnot
      simp only [mem_filter] at hd hnot
      have hgt : ¬ d ≤ z := fun hle => hnot ⟨hd.1, hd.2, hle⟩
      unfold selbergW
      rw [if_neg (fun h => hgt h.2), mul_zero]
  rw [hstep1]
  simp_rw [Finset.mul_sum]
  have hswap : (∑ d ∈ (s.prodPrimes.divisors).filter (fun d => l ∣ d ∧ d ≤ z),
        ∑ m ∈ (s.prodPrimes.divisors).filter (fun m => d ∣ m ∧ m ≤ z),
          (((μ d : ℤ) : ℝ) / selbergG s z) * s.selbergTerms m) =
      ∑ m ∈ (s.prodPrimes.divisors).filter (fun m => l ∣ m ∧ m ≤ z),
        (s.selbergTerms m / selbergG s z) *
          ∑ d ∈ (m / l).divisors, ((μ (l * d) : ℤ) : ℝ) := by
    have h1 : ∀ d ∈ (s.prodPrimes.divisors).filter (fun d => l ∣ d ∧ d ≤ z),
        (∑ m ∈ (s.prodPrimes.divisors).filter (fun m => d ∣ m ∧ m ≤ z),
          (((μ d : ℤ) : ℝ) / selbergG s z) * s.selbergTerms m) =
        ∑ m ∈ (s.prodPrimes.divisors).filter (fun m => l ∣ m ∧ m ≤ z),
          if d ∣ m then (((μ d : ℤ) : ℝ) / selbergG s z) * s.selbergTerms m else 0 := by
      intro d hd
      rw [← Finset.sum_filter]
      congr 1; ext m
      simp only [mem_filter] at hd ⊢
      constructor
      · rintro ⟨hm1, hdm, hmz⟩; exact ⟨⟨hm1, hd.2.1.trans hdm, hmz⟩, hdm⟩
      · rintro ⟨⟨hm1, _, hmz⟩, hdm⟩; exact ⟨hm1, hdm, hmz⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [mem_filter] at hm
    have hmP : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hm.1
    have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hmP
    rw [← Finset.sum_filter]
    have hset : ((s.prodPrimes.divisors).filter (fun d => l ∣ d ∧ d ≤ z)).filter (fun d => d ∣ m) =
        (m / l).divisors.image (fun k => l * k) := by
      ext d
      simp only [mem_filter, mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨_, _⟩, ⟨k, rfl⟩, _⟩, hdm⟩
        refine ⟨k, ⟨?_, Nat.div_ne_zero_iff.mpr ⟨hl0, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hm.2.1⟩⟩, rfl⟩
        exact (Nat.dvd_div_iff_mul_dvd hm.2.1).mpr (by simpa [mul_comm] using hdm)
      · rintro ⟨k, ⟨hk, _⟩, rfl⟩
        have hlk : l * k ∣ m := by
          have := (Nat.dvd_div_iff_mul_dvd hm.2.1).mp hk
          simpa [mul_comm] using this
        have hle_m : l * k ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hlk
        exact ⟨⟨⟨hlk.trans hmP, s.prodPrimes_ne_zero⟩, dvd_mul_right l k, hle_m.trans hm.2.2⟩, hlk⟩
    rw [hset, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0) h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hswap]
  have hinner : ∀ m ∈ (s.prodPrimes.divisors).filter (fun m => l ∣ m ∧ m ≤ z),
      (∑ d ∈ (m / l).divisors, ((μ (l * d) : ℤ) : ℝ)) = if m = l then ((μ l : ℤ) : ℝ) else 0 := by
    intro m hm
    simp only [mem_filter] at hm
    have hmP : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hm.1
    have hmsq : Squarefree m := s.squarefree_of_dvd_prodPrimes hmP
    have hml_cop : l.Coprime (m / l) :=
      Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hm.2.1).symm ▸ hmsq)
    have hfac : ∀ d ∈ (m / l).divisors, ((μ (l * d) : ℤ) : ℝ) = ((μ l : ℤ) : ℝ) * ((μ d : ℤ) : ℝ) := by
      intro d hd
      have hcop : l.Coprime d := hml_cop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    have hcast : (∑ d ∈ (m / l).divisors, ((μ d : ℤ) : ℝ)) =
        (((∑ d ∈ (m / l).divisors, (μ d : ℤ)) : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast]
    have hmz : ∑ d ∈ (m / l).divisors, (μ d : ℤ) = if m / l = 1 then 1 else 0 := by
      have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hmP
      have h0 : m / l ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hl0, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hm.2.1⟩
      have heval := congrArg (fun f => f (m / l)) (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℤ))
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] at heval
      rw [← heval, ← Nat.sum_divisorsAntidiagonal (fun x _ : ℕ => (μ x : ℤ))]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
      have hb0 : b ≠ 0 := by
        intro hb; subst hb; simp [Nat.mem_divisorsAntidiagonal] at hab; exact h0 hab.1.symm
      simp [hb0]
    rw [hmz]
    have hiff : m / l = 1 ↔ m = l := by
      constructor
      · intro h; have := Nat.mul_div_cancel' hm.2.1; rw [h, mul_one] at this; exact this.symm
      · rintro rfl; exact Nat.div_self (Nat.pos_of_ne_zero hl0)
    by_cases hml : m = l
    · rw [if_pos hml, if_pos (hiff.mpr hml)]; simp
    · rw [if_neg hml, if_neg (fun h => hml (hiff.mp h))]; simp
  rw [Finset.sum_congr rfl (fun m hm => by rw [hinner m hm])]
  by_cases hlz : l ≤ z
  · rw [if_pos hlz]
    have hlmem : l ∈ (s.prodPrimes.divisors).filter (fun m => l ∣ m ∧ m ≤ z) := by simp [hl, hlz]
    rw [Finset.sum_eq_single l]
    · simp; ring
    · intro m _ hne; simp [hne]
    · intro h; exact absurd hlmem h
  · rw [if_neg hlz]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [mem_filter] at hm
    have hne : m ≠ l := fun h => hlz (h ▸ hm.2.2)
    simp [hne]

lemma selberg_mainSum (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergW s z)) = (selbergG s z)⁻¹ := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : selbergG s z ≠ 0 := (selbergG_pos s z hz).ne'
  calc ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergW s z d else 0) ^ 2
      = ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (if l ≤ z then ((μ l : ℤ) : ℝ) / selbergG s z * s.selbergTerms l else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun l hl => by rw [selbergW_diag s z hz hl]
    _ = ∑ l ∈ (s.prodPrimes.divisors).filter (· ≤ z),
          (selbergG s z)⁻¹ ^ 2 * s.selbergTerms l := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l hl => ?_
          split_ifs with hlz
          · have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
            have hsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
            have hmu_sq : (((μ l : ℤ) : ℝ)) ^ 2 = 1 := by
              have h1 : (μ l : ℤ) ^ 2 = 1 := by
                rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ← pow_mul, mul_comm, pow_mul]
                norm_num
              exact_mod_cast h1
            have hgt : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
            calc (s.selbergTerms l)⁻¹ * (((μ l : ℤ) : ℝ) / selbergG s z * s.selbergTerms l) ^ 2
                = (s.selbergTerms l)⁻¹ * (((μ l : ℤ) : ℝ) ^ 2 / (selbergG s z) ^ 2 * (s.selbergTerms l) ^ 2) := by ring
              _ = (s.selbergTerms l)⁻¹ * (1 / (selbergG s z) ^ 2 * (s.selbergTerms l) ^ 2) := by rw [hmu_sq]
              _ = (selbergG s z)⁻¹ ^ 2 * s.selbergTerms l := by field_simp
          · simp
    _ = (selbergG s z)⁻¹ ^ 2 * selbergG s z := by rw [← Finset.mul_sum]; rfl
    _ = (selbergG s z)⁻¹ := by field_simp

lemma abs_selbergW_le_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) (d : ℕ) :
    |selbergW s z d| ≤ 1 := by
  unfold selbergW
  split_ifs with h
  · obtain ⟨hdP, hdz⟩ := h
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hdP
    have hGpos : 0 < selbergG s z := selbergG_pos s z hz
    have hnupos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
    have hmu_abs : |((μ d : ℤ) : ℝ)| ≤ 1 := by
      have hsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hsum_nonneg : 0 ≤ ∑ l ∈ (s.prodPrimes.divisors).filter (fun l => d ∣ l ∧ l ≤ z),
        s.selbergTerms l :=
      Finset.sum_nonneg fun l hl =>
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)).le
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hGpos hnupos), abs_of_nonneg hsum_nonneg]
    have hkey : (s.nu d)⁻¹ *
        (∑ l ∈ (s.prodPrimes.divisors).filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l) ≤
        selbergG s z := by
      have hsum_eq : (∑ l ∈ (s.prodPrimes.divisors).filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l) =
          s.selbergTerms d *
            ∑ k ∈ ((s.prodPrimes / d).divisors).filter (· ≤ z / d), s.selbergTerms k := by
        have hbij : (s.prodPrimes.divisors).filter (fun l => d ∣ l ∧ l ≤ z) =
            (((s.prodPrimes / d).divisors).filter (· ≤ z / d)).image (fun k => d * k) := by
          ext l
          simp only [mem_filter, mem_image, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hlP, _⟩, ⟨k, rfl⟩, hlz⟩
            refine ⟨k, ⟨⟨?_, Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hdP⟩⟩, ?_⟩, rfl⟩
            · exact (Nat.dvd_div_iff_mul_dvd hdP).mpr (by simpa [mul_comm] using hlP)
            · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd0)).mpr (by linarith)
          · rintro ⟨k, ⟨⟨hk, _⟩, hkz⟩, rfl⟩
            have hdkP : d * k ∣ s.prodPrimes := by
              have := (Nat.dvd_div_iff_mul_dvd hdP).mp hk; simpa [mul_comm] using this
            have hdkz : d * k ≤ z := by
              have := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd0)).mp hkz; linarith
            exact ⟨⟨hdkP, s.prodPrimes_ne_zero⟩, dvd_mul_right d k, hdkz⟩
        rw [hbij, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) h),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkP : k ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (mem_filter.mp hk).1
        have hcop : d.Coprime k :=
          (Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdP).symm ▸ s.prodPrimes_squarefree)).coprime_dvd_right hkP
        exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
      rw [hsum_eq, ← mul_assoc, mul_comm (s.nu d)⁻¹ (s.selbergTerms d),
        ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
      rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hdP,
        Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hprod_sum : (∑ r ∈ d.divisors, ∑ k ∈ ((s.prodPrimes / d).divisors).filter (· ≤ z / d),
            s.selbergTerms r * s.selbergTerms k) =
          ∑ x ∈ (d.divisors ×ˢ (((s.prodPrimes / d).divisors).filter (· ≤ z / d))),
            s.selbergTerms (x.1 * x.2) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun k hk => ?_
        have hrd : r ∣ d := Nat.dvd_of_mem_divisors hr
        have hkP : k ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (mem_filter.mp hk).1
        have hcop_all : d.Coprime (s.prodPrimes / d) :=
          Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdP).symm ▸ s.prodPrimes_squarefree)
        have hcop : r.Coprime k := (hcop_all.coprime_dvd_left hrd).coprime_dvd_right hkP
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
      rw [hprod_sum]
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
          ↑(d.divisors ×ˢ (((s.prodPrimes / d).divisors).filter (· ≤ z / d))) := by
        intro x hx y hy hxy
        dsimp only at hxy
        simp only [Finset.mem_coe, Finset.mem_product, mem_filter, Nat.mem_divisors] at hx hy
        have hcop_all : d.Coprime (s.prodPrimes / d) :=
          Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdP).symm ▸ s.prodPrimes_squarefree)
        have h1 : x.1 ∣ y.1 := (hcop_all.coprime_dvd_left hx.1.1 |>.coprime_dvd_right hy.2.1.1).dvd_of_dvd_mul_right (hxy ▸ dvd_mul_right x.1 x.2)
        have h2 : y.1 ∣ x.1 := (hcop_all.coprime_dvd_left hy.1.1 |>.coprime_dvd_right hx.2.1.1).dvd_of_dvd_mul_right (hxy.symm ▸ dvd_mul_right y.1 y.2)
        have heq1 : x.1 = y.1 := Nat.dvd_antisymm h1 h2
        have hx1_pos : 0 < x.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd0 hx.1.1)
        exact Prod.ext heq1 (Nat.eq_of_mul_eq_mul_left hx1_pos (heq1 ▸ hxy))
      rw [← Finset.sum_image (f := fun m => s.selbergTerms m) (g := fun x : ℕ × ℕ => x.1 * x.2) hinj]
      unfold selbergG
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m hm _ =>
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hm).1)).le)
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨⟨r, k⟩, hrk, rfl⟩
      simp only [Finset.mem_product, mem_filter, Nat.mem_divisors] at hrk ⊢
      have hrkP : r * k ∣ s.prodPrimes := by
        have := mul_dvd_mul hrk.1.1 hrk.2.1.1
        rwa [Nat.mul_div_cancel' hdP] at this
      have hle_z : r * k ≤ z :=
        (Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hrk.1.1) hrk.2.2).trans (Nat.mul_div_le z d)
      exact ⟨⟨hrkP, s.prodPrimes_ne_zero⟩, hle_z⟩
    calc |((μ d : ℤ) : ℝ)| / (selbergG s z * s.nu d) *
          ∑ l ∈ (s.prodPrimes.divisors).filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l
        ≤ 1 / (selbergG s z * s.nu d) *
          ∑ l ∈ (s.prodPrimes.divisors).filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l := by gcongr
      _ = (selbergG s z)⁻¹ * ((s.nu d)⁻¹ *
          ∑ l ∈ (s.prodPrimes.divisors).filter (fun l => d ∣ l ∧ l ≤ z), s.selbergTerms l) := by field_simp
      _ ≤ (selbergG s z)⁻¹ * selbergG s z := by gcongr
      _ = 1 := inv_mul_cancel₀ hGpos.ne'
  · simp

lemma errSum_selbergW_le (a L z : ℕ) (hz : 1 ≤ z) :
    (intervalSieve a L z).errSum (BoundingSieve.lambdaSquared (selbergW (intervalSieve a L z) z)) ≤
      (z : ℝ) ^ 2 := by
  let s := intervalSieve a L z
  let w := selbergW s z
  have hw0 : ∀ d, ¬ (d ∣ s.prodPrimes ∧ d ≤ z) → w d = 0 := fun d h => by
    simp only [w, selbergW, if_neg h]
  have hw1 : ∀ d, |w d| ≤ 1 := abs_selbergW_le_one s z hz
  calc s.errSum (BoundingSieve.lambdaSquared w)
      = ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d| := rfl
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * 1 := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd))
        exact mul_le_mul_of_nonneg_left (abs_rem_le_one a L z d hd0) (abs_nonneg _)
    _ = ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| := by simp
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
        refine Finset.sum_le_sum fun d _ => ?_
        unfold BoundingSieve.lambdaSquared
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d1 _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d2 _ => ?_)
        split_ifs
        · rw [abs_mul]
        · simp
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Nat.mem_divisors] at hd
        simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, Finset.sum_filter,
          Finset.ite_sum_zero, ← ite_and]
        refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
        by_cases h : d = d1.lcm d2
        · subst h; simp [Nat.dvd_lcm_left, Nat.dvd_lcm_right]
        · simp [h]
    _ = ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors, |w d1| * |w d2| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d1 hd1 => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d2 hd2 => ?_
        have hlcm : d1.lcm d2 ∈ s.prodPrimes.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd2),
            s.prodPrimes_ne_zero⟩
        rw [Finset.sum_eq_single (d1.lcm d2)]
        · simp
        · intro d _ hne; simp [hne]
        · intro h; exact absurd hlcm h
    _ = (∑ d ∈ s.prodPrimes.divisors, |w d|) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d1 _ => by rw [Finset.mul_sum]
    _ ≤ (z : ℝ) ^ 2 := by
        have hsum : ∑ d ∈ s.prodPrimes.divisors, |w d| ≤ z := by
          have hsub : ∑ d ∈ s.prodPrimes.divisors, |w d| =
              ∑ d ∈ (s.prodPrimes.divisors).filter (· ≤ z), |w d| := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d hd => ?_
            split_ifs with hle
            · rfl
            · rw [hw0 d (fun h => hle h.2), abs_zero]
          rw [hsub]
          calc ∑ d ∈ (s.prodPrimes.divisors).filter (· ≤ z), |w d|
              ≤ ∑ d ∈ (s.prodPrimes.divisors).filter (· ≤ z), (1 : ℝ) := Finset.sum_le_sum fun d _ => hw1 d
            _ = (((s.prodPrimes.divisors).filter (· ≤ z)).card : ℝ) := by simp
            _ ≤ ((Finset.Icc 1 z).card : ℝ) := by
                norm_cast
                refine Finset.card_le_card fun d hd => ?_
                simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hd ⊢
                exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1), hd.2⟩
            _ = z := by simp
        nlinarith [Finset.sum_nonneg (s := s.prodPrimes.divisors) (f := fun d => |w d|) (fun _ _ => abs_nonneg _)]

lemma log_le_harmonic_sum (z : ℕ) (hz : 1 ≤ z) :
    Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹ := by
  have hstep : ∀ n : ℕ, 1 ≤ n → Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.log_div (by positivity) hn_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) hn_pos)
    refine hlog.trans_eq ?_
    push_cast; field_simp; ring
  have htel : Real.log ((z + 1 : ℕ) : ℝ) - Real.log (1 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹ := by
    calc Real.log ((z + 1 : ℕ) : ℝ) - Real.log (1 : ℝ)
        = ∑ n ∈ Finset.Icc 1 z, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
          clear hstep
          induction z with
          | zero => omega
          | succ k ih =>
            rcases k with _ | k
            · simp; norm_num
            · rw [Finset.sum_Icc_succ_top (by omega)]
              have := ih (by omega); linarith
      _ ≤ ∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹ := Finset.sum_le_sum fun n hn => hstep n (mem_Icc.mp hn).1
  rw [Real.log_one, sub_zero] at htel
  exact (Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast Nat.le_succ z)).trans htel

lemma harmonic_sum_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  have hstep : ∀ n : ℕ, 2 ≤ n → (n : ℝ)⁻¹ ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      simpa using Nat.cast_sub (R := ℝ) this
    rw [hcast] at hlog ⊢
    have h1 : 1 - ((n : ℝ) - 1) / (n : ℝ) = (n : ℝ)⁻¹ := by field_simp; ring
    linarith
  induction N with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 := ih (by omega)
      have h2 := hstep (k + 2) (by omega)
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub] at h2
      linarith

lemma log_le_selbergG (a L z : ℕ) (hz : 1 ≤ z) :
    Real.log (z : ℝ) ≤ selbergG (intervalSieve a L z) z := by
  let s := intervalSieve a L z
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_mem : ∀ n ∈ Finset.Icc 1 z, rad n ∈ (s.prodPrimes.divisors).filter (· ≤ z) := by
    intro n hn
    obtain ⟨hn1, hnz⟩ := mem_Icc.mp hn
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, s.prodPrimes_ne_zero⟩, (Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n)).trans hnz⟩
    have hsub : n.primeFactors ⊆ (Finset.Icc 1 z).filter Nat.Prime := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le, (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnz⟩, hpp⟩
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hfiber : ∀ l ∈ (s.prodPrimes.divisors).filter (· ≤ z),
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = l), (n : ℝ)⁻¹ ≤ s.selbergTerms l := by
    intro l hl
    have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (mem_filter.mp hl).1
    have hselb : s.selbergTerms l = ∏ p ∈ l.primeFactors, ((p : ℝ) - 1)⁻¹ := by
      rw [s.selbergTerms_apply]
      have hnu : s.nu l = ∏ p ∈ l.primeFactors, (p : ℝ)⁻¹ := by
        rw [← s.prod_primeFactors_nu hlP]
        exact Finset.prod_congr rfl fun p hp => invArith_apply (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [hnu, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      change (p : ℝ)⁻¹ * (1 - invArith p)⁻¹ = ((p : ℝ) - 1)⁻¹
      rw [invArith_apply hpp.ne_zero]
      field_simp
    rw [hselb]
    have hgeom : ∀ p ∈ l.primeFactors,
        ∑ k ∈ Finset.Icc 1 z, ((p : ℝ)⁻¹) ^ k ≤ ((p : ℝ) - 1)⁻¹ := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      have hr : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      have hsum : ∑ k ∈ Finset.Icc 1 z, ((p : ℝ)⁻¹) ^ k =
          (p : ℝ)⁻¹ * ∑ k ∈ Finset.range z, ((p : ℝ)⁻¹) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_coe, mem_Icc] at ha hb; dsimp only at hab; omega
        · intro j hj; simp only [Finset.mem_coe, mem_range] at hj
          exact ⟨j + 1, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro k hk; simp only [mem_Icc] at hk
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel, _root_.pow_succ']
      rw [hsum, geom_sum_eq hr.ne]
      have hsub_pos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hr
      have hle1 : 1 - (p : ℝ)⁻¹ ^ z ≤ 1 := by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) z]
      calc (p : ℝ)⁻¹ * (((p : ℝ)⁻¹ ^ z - 1) / ((p : ℝ)⁻¹ - 1))
          = (p : ℝ)⁻¹ * ((1 - (p : ℝ)⁻¹ ^ z) / (1 - (p : ℝ)⁻¹)) := by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]
        _ ≤ (p : ℝ)⁻¹ * (1 / (1 - (p : ℝ)⁻¹)) := by gcongr
        _ = ((p : ℝ) - 1)⁻¹ := by field_simp
    have hprod_ge : ∏ p ∈ l.primeFactors, (∑ k ∈ Finset.Icc 1 z, ((p : ℝ)⁻¹) ^ k) ≤
        ∏ p ∈ l.primeFactors, ((p : ℝ) - 1)⁻¹ :=
      Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => by positivity) hgeom
    refine le_trans ?_ hprod_ge
    rw [Finset.prod_sum]
    have hrad_pf : ∀ n, rad n = l → n.primeFactors = l.primeFactors := fun n hr => by
      rw [← hr]; exact (Nat.primeFactors_prod_primeFactors n).symm
    let phi : ℕ → ∀ p, p ∈ l.primeFactors → ℕ := fun n p _ => n.factorization p
    have hmaps : Set.MapsTo phi ↑((Finset.Icc 1 z).filter (fun n => rad n = l))
        ↑(l.primeFactors.pi fun _ => Finset.Icc 1 z) := by
      intro n hn
      simp only [Finset.mem_coe, mem_filter, mem_Icc, Finset.mem_pi] at hn ⊢
      intro p hp
      have hpn : p ∈ n.primeFactors := (hrad_pf n hn.2).symm ▸ hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpn
      have hn0 : n ≠ 0 := by omega
      have hpos : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpn)
      have hle : n.factorization p ≤ z := by
        have hpow : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn.1.1 (Nat.ordProj_dvd n p)
        have h2 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
        have h2p : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hpp.two_le _
        omega
      exact ⟨hpos, hle⟩
    have hinj : Set.InjOn phi ↑((Finset.Icc 1 z).filter (fun n => rad n = l)) := by
      intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_coe, mem_filter, mem_Icc] at hn1 hn2
      have h10 : n1 ≠ 0 := by omega
      have h20 : n2 ≠ 0 := by omega
      rw [← Nat.factorization_prod_pow_eq_self h10, ← Nat.factorization_prod_pow_eq_self h20]
      simp only [Finsupp.prod, Nat.support_factorization, hrad_pf n1 hn1.2, hrad_pf n2 hn2.2]
      refine Finset.prod_congr rfl fun p hp => congrArg (p ^ ·) (congrFun (congrFun heq p) hp)
    have hval : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = l),
        (n : ℝ)⁻¹ = ∏ p ∈ l.primeFactors.attach, ((p.1 : ℝ)⁻¹) ^ (phi n p.1 p.2) := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hprod : (n : ℝ) = ∏ p ∈ l.primeFactors.attach, (p.1 : ℝ) ^ (phi n p.1 p.2) := by
        have hnat : n = ∏ p ∈ l.primeFactors.attach, p.1 ^ (phi n p.1 p.2) := by
          conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn0]
          simp only [Finsupp.prod, Nat.support_factorization, hrad_pf n hn.2, phi]
          exact (Finset.prod_attach l.primeFactors (fun p => p ^ n.factorization p)).symm
        exact_mod_cast hnat
      rw [hprod, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p _ => by rw [inv_pow]
    calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = l), (n : ℝ)⁻¹
        = ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = l),
            ∏ p ∈ l.primeFactors.attach, ((p.1 : ℝ)⁻¹) ^ (phi n p.1 p.2) := Finset.sum_congr rfl hval
      _ = ∑ f ∈ ((Finset.Icc 1 z).filter (fun n => rad n = l)).image phi,
            ∏ p ∈ l.primeFactors.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2) :=
          (Finset.sum_image (f := fun f : ∀ p, p ∈ l.primeFactors → ℕ =>
            ∏ p ∈ l.primeFactors.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2))
            (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ f ∈ l.primeFactors.pi (fun _ => Finset.Icc 1 z),
            ∏ p ∈ l.primeFactors.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          intro f hf; rcases Finset.mem_image.mp hf with ⟨n, hn, rfl⟩; exact hmaps hn
  calc Real.log (z : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 z, (n : ℝ)⁻¹ := log_le_harmonic_sum z hz
    _ = ∑ l ∈ (s.prodPrimes.divisors).filter (· ≤ z),
          ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = l), (n : ℝ)⁻¹ :=
        (Finset.sum_fiberwise_of_maps_to hrad_mem _).symm
    _ ≤ selbergG s z := Finset.sum_le_sum hfiber

/-- Brun-Titchmarsh upper bound for primes in `(a, a + L]` with `L >= 2`. -/
theorem brun_titchmarsh (a L : ℕ) (hL : 2 ≤ L) :
    (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) ≤ 12 * (L : ℝ) / Real.log (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL)
  by_cases hLsmall : L < 27
  · have hlog_le : Real.log (L : ℝ) ≤ 4 := by
      calc Real.log (L : ℝ) ≤ Real.log 27 := Real.log_le_log hLpos (by exact_mod_cast hLsmall.le)
        _ ≤ 4 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) he 4
          linarith [show (27 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
    have hcard : ((Finset.Ioc a (a + L)).filter Nat.Prime).card ≤ L :=
      (Finset.card_filter_le _ _).trans (by simp)
    rw [le_div_iff₀ hlog_pos]
    calc (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) * Real.log L
        ≤ (L : ℝ) * 4 := mul_le_mul (by exact_mod_cast hcard) hlog_le hlog_pos.le (by positivity)
      _ ≤ 12 * L := by linarith
  · push_neg at hLsmall
    let z : ℕ := Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 3))
    have hz_ge3 : 3 ≤ z := by
      refine Nat.le_floor ?_
      push_cast
      have h27 : (27 : ℝ) ≤ L := by exact_mod_cast hLsmall
      have h3 : (3 : ℝ) = (27 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      exact h3.trans_le (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 27) h27 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3))
    have hz1 : 1 ≤ z := by omega
    have hz_le : (z : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hz_gt : (L : ℝ) ^ ((1 : ℝ) / 3) - 1 < (z : ℝ) := by
      have := Nat.lt_floor_add_one ((L : ℝ) ^ ((1 : ℝ) / 3)); linarith
    let s := intervalSieve a L z
    have hsplit : (((Finset.Ioc a (a + L)).filter Nat.Prime).card : ℝ) ≤
        (z : ℝ) + s.siftedSum := by
      have hle_nat : ((Finset.Ioc a (a + L)).filter Nat.Prime).card ≤
          z + ((Finset.Ioc a (a + L)).filter (fun n => Nat.Coprime s.prodPrimes n)).card := by
        calc ((Finset.Ioc a (a + L)).filter Nat.Prime).card
            ≤ ((Finset.Ioc a (a + L)).filter (fun n => n.Prime ∧ n ≤ z)).card +
              ((Finset.Ioc a (a + L)).filter (fun n => n.Prime ∧ z < n)).card := by
              rw [← Finset.card_union_of_disjoint]
              · refine Finset.card_le_card fun n hn => ?_
                simp only [mem_filter, mem_union] at hn ⊢
                by_cases hnz : n ≤ z
                · exact Or.inl ⟨hn.1, hn.2, hnz⟩
                · exact Or.inr ⟨hn.1, hn.2, by omega⟩
              · rw [Finset.disjoint_filter]; intro n _ h1 h2; omega
          _ ≤ z + ((Finset.Ioc a (a + L)).filter (fun n => Nat.Coprime s.prodPrimes n)).card := by
              apply Nat.add_le_add
              · calc ((Finset.Ioc a (a + L)).filter (fun n => n.Prime ∧ n ≤ z)).card
                    ≤ (Finset.Icc 1 z).card := by
                      refine Finset.card_le_card fun n hn => ?_
                      simp only [mem_filter, mem_Icc] at hn ⊢
                      exact ⟨hn.2.1.one_le, hn.2.2⟩
                  _ = z := by simp
              · refine Finset.card_le_card fun n hn => ?_
                simp only [mem_filter] at hn ⊢
                refine ⟨hn.1, ?_⟩
                rw [Nat.coprime_comm, hn.2.1.coprime_iff_not_dvd]
                intro hdvd
                have := (prime_dvd_primorial_iff hn.2.1).mp hdvd
                omega
      have hsift : s.siftedSum =
          (((Finset.Ioc a (a + L)).filter (fun n => Nat.Coprime s.prodPrimes n)).card : ℝ) := by
        unfold BoundingSieve.siftedSum
        simp only [s, intervalSieve]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsift]
      exact_mod_cast hle_nat
    have hsift_le : s.siftedSum ≤ (L : ℝ) / Real.log (z : ℝ) + (z : ℝ) ^ 2 := by
      have hub := s.siftedSum_le_mainSum_errSum_of_upperMoebius
        (BoundingSieve.lambdaSquared (selbergW s z))
        (BoundingSieve.upperMoebius_lambdaSquared _ (selbergW_one s z hz1))
      rw [selberg_mainSum s z hz1] at hub
      have hGge : Real.log (z : ℝ) ≤ selbergG s z := log_le_selbergG a L z hz1
      have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
      have herr := errSum_selbergW_le a L z hz1
      have hinv : (selbergG s z)⁻¹ ≤ (Real.log (z : ℝ))⁻¹ := inv_anti₀ hlogz_pos hGge
      have hmul : (L : ℝ) * (selbergG s z)⁻¹ ≤ (L : ℝ) / Real.log (z : ℝ) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
      exact hub.trans (_root_.add_le_add hmul herr)
    have hlogz_ge : Real.log (L : ℝ) / 6 ≤ Real.log (z : ℝ) := by
      have hz_twothirds : (2 : ℝ) / 3 * (L : ℝ) ^ ((1 : ℝ) / 3) ≤ (z : ℝ) := by
        have h3' : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge3
        linarith
      have hlog23 : Real.log ((2 : ℝ) / 3 * (L : ℝ) ^ ((1 : ℝ) / 3)) ≤ Real.log (z : ℝ) :=
        Real.log_le_log (by positivity) hz_twothirds
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hLpos] at hlog23
      have hpow : ((3 : ℝ) / 2) ^ (6 : ℕ) ≤ (L : ℝ) := by
        have : (27 : ℝ) ≤ L := by exact_mod_cast hLsmall
        linarith [show ((3 : ℝ) / 2) ^ (6 : ℕ) ≤ 27 by norm_num]
      have hlog_pow : 6 * Real.log ((3 : ℝ) / 2) ≤ Real.log (L : ℝ) := by
        have := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at this
      have hlog_neg : Real.log ((2 : ℝ) / 3) = -Real.log ((3 : ℝ) / 2) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have hterm1 : (L : ℝ) / Real.log (z : ℝ) ≤ 6 * (L : ℝ) / Real.log (L : ℝ) := by
      have h1 : 0 < Real.log (L : ℝ) / 6 := by positivity
      rw [div_le_div_iff₀ (h1.trans_le hlogz_ge) hlog_pos]; nlinarith
    have hterm2 : (z : ℝ) + (z : ℝ) ^ 2 ≤ 6 * (L : ℝ) / Real.log (L : ℝ) := by
      have hz2 : (z : ℝ) + (z : ℝ) ^ 2 ≤ 2 * (L : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
          nlinarith
        have h2 : (z : ℝ) ^ 2 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := by
          have hsq : ((L : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = (L : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
          rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hz_le 2
        linarith
      have hlog_rpow : Real.log (L : ℝ) ≤ 3 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (L : ℝ) ^ ((1 : ℝ) / 3))
        rw [Real.log_rpow hLpos] at h; linarith
      have hmul : (L : ℝ) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 3) = L := by
        rw [← Real.rpow_add hLpos]; norm_num
      rw [le_div_iff₀ hlog_pos]
      calc ((z : ℝ) + (z : ℝ) ^ 2) * Real.log L
          ≤ (2 * (L : ℝ) ^ ((2 : ℝ) / 3)) * (3 * (L : ℝ) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul hz2 hlog_rpow hlog_pos.le (by positivity)
        _ = 6 * ((L : ℝ) ^ ((2 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = 6 * L := by rw [hmul]
    have h12 : 6 * (L : ℝ) / Real.log (L : ℝ) + 6 * (L : ℝ) / Real.log (L : ℝ) =
        12 * (L : ℝ) / Real.log (L : ℝ) := by ring
    linarith

/-- Existence of a nearest prime power `m <= 2 * y` for any real `y > 1`. -/
lemma exists_nearest_primePow {y : ℝ} (hy : 1 < y) :
    ∃ m : ℕ, IsPrimePow m ∧ (m : ℝ) ≤ 2 * y ∧
      ∀ n : ℕ, IsPrimePow n → |y - (m : ℝ)| ≤ |y - (n : ℝ)| := by
  let S := (Finset.Icc 1 ⌊2 * y⌋₊).filter IsPrimePow
  have h2mem : 2 ∈ S := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by norm_num, ?_⟩, Nat.prime_two.isPrimePow⟩
    exact (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  obtain ⟨m, hmS, hm_min⟩ := Finset.exists_min_image S (fun n => |y - (n : ℝ)|) ⟨2, h2mem⟩
  obtain ⟨hmI, hm_pp⟩ := mem_filter.mp hmS
  have hm_le : (m : ℝ) ≤ 2 * y := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hmI).2
  refine ⟨m, hm_pp, hm_le, fun n hn => ?_⟩
  by_cases hnle : n ≤ ⌊2 * y⌋₊
  · exact hm_min n (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn.pos, hnle⟩, hn⟩)
  · push_neg at hnle
    have hn_gt : 2 * y < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hnle
    have hny : y < |y - (n : ℝ)| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hmy : |y - (m : ℝ)| ≤ y := by
      by_cases hy2 : y < 2
      · have h1 := hm_min 2 h2mem
        have h2abs : |y - ((2 : ℕ) : ℝ)| = 2 - y := by
          push_cast; rw [abs_of_neg (by linarith)]; ring
        linarith
      · push_neg at hy2
        have hk : 1 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simp; linarith)
        obtain ⟨r, hrp, hr_gt, hr_le⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊y⌋₊ (by omega)
        have hry1 : y < (r : ℝ) := by
          have : (⌊y⌋₊ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr_gt
          linarith [Nat.lt_floor_add_one y]
        have hry2 : (r : ℝ) ≤ 2 * y := by
          have h1 : (r : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) := by exact_mod_cast hr_le
          linarith [Nat.floor_le (by linarith : 0 ≤ y)]
        have hrS : r ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hrp.one_le,
          (Nat.le_floor_iff (by positivity)).mpr hry2⟩, hrp.isPrimePow⟩
        have h1 := hm_min r hrS
        have hrabs : |y - (r : ℝ)| = (r : ℝ) - y := by
          rw [abs_of_neg (by linarith)]; ring
        linarith
    linarith

lemma half_le_abs_sub_of_nearest {y : ℝ} {m n : ℕ}
    (hmin : ∀ k : ℕ, IsPrimePow k → |y - (m : ℝ)| ≤ |y - (k : ℝ)|)
    (hn : IsPrimePow n) (hne : n ≠ m) : (1 : ℝ) / 2 ≤ |y - (n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    by_cases hmn : m ≤ n
    · rw [abs_of_nonneg (by exact_mod_cast Nat.sub_le_sub_right (le_refl n) m |> fun _ => sub_nonneg.mpr (by exact_mod_cast hmn : (m : ℝ) ≤ n))]
      have : m + 1 ≤ n := by omega
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    · push_neg at hmn
      rw [abs_of_neg (by exact_mod_cast sub_neg.mpr (by exact_mod_cast hmn : (n : ℝ) < m))]
      have : n + 1 ≤ m := by omega
      have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
  have htri : |(n : ℝ) - (m : ℝ)| ≤ |y - (m : ℝ)| + |y - (n : ℝ)| := by
    have : (n : ℝ) - (m : ℝ) = (y - (m : ℝ)) - (y - (n : ℝ)) := by ring
    rw [this]; exact abs_sub _ _
  have hle := hmin n hn
  linarith

/-- Lower bound `log (log (3 * y)) >= 1 / 12` for `y > 1`. -/
lemma one_div_twelve_le_log_log_three_mul {y : ℝ} (hy : 1 < y) :
    (1 : ℝ) / 12 ≤ Real.log (Real.log (3 * y)) := by
  have h3y : (3 : ℝ) ≤ 3 * y := by linarith
  have hlog3_gt : (1.09 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp (1.09 : ℝ) ≤ 3 := by
      -- exp(1.09) = exp(1) * exp(0.09) < 2.7183 * 1.1 = 2.99013 < 3
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have he09 : Real.exp (0.09 : ℝ) ≤ 1.1 := by
        have h := Real.exp_bound (x := (0.09 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith [abs_le.mp h]
      rw [show (1.09 : ℝ) = 1 + 0.09 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1, Real.exp_pos 0.09]
    exact h1
  have hlog3y : (1.09 : ℝ) ≤ Real.log (3 * y) :=
    hlog3_gt.trans (Real.log_le_log (by norm_num) h3y)
  have hll : Real.log (1.09 : ℝ) ≤ Real.log (Real.log (3 * y)) :=
    Real.log_le_log (by norm_num) hlog3y
  have h112 : (1 : ℝ) / 12 ≤ Real.log (1.09 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_bound (x := (1 : ℝ) / 12) (n := 2) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith [abs_le.mp h]
  exact h112.trans hll

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

/-- Dyadic prime sum: `sum_{p <= 2y, p prime, p ≠ m} 1 / |y - p| <= C * log (log (3 * y))`. -/
lemma sum_primes_inv_abs_le {y : ℝ} (hy : 1 < y) {m : ℕ}
    (hmin : ∀ n : ℕ, IsPrimePow n → |y - (m : ℝ)| ≤ |y - (n : ℝ)|) :
    ∑ p ∈ (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun p => p.Prime ∧ p ≠ m), (1 : ℝ) / |y - (p : ℝ)| ≤
      10000 * Real.log (Real.log (3 * y)) := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun p => p.Prime ∧ p ≠ m)
  let S_near : Finset ℕ := S.filter (fun p : ℕ => |y - (p : ℝ)| < 8)
  let S_far : Finset ℕ := S.filter (fun p : ℕ => 8 ≤ |y - (p : ℝ)|)
  have hsplit : ∑ p ∈ S, (1 : ℝ) / |y - (p : ℝ)| =
      (∑ p ∈ S_near, (1 : ℝ) / |y - (p : ℝ)|) + (∑ p ∈ S_far, (1 : ℝ) / |y - (p : ℝ)|) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => |y - (p : ℝ)| < 8)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext p; simp [S_far]
  rw [hsplit]
  -- Bound S_near: at most 18 integers, each term <= 2
  have hnear : ∑ p ∈ S_near, (1 : ℝ) / |y - (p : ℝ)| ≤ 36 := by
    have hsub_near : S_near ⊆ Finset.Icc (⌊y⌋₊ - 8) (⌊y⌋₊ + 9) := by
      intro p hp
      have hlt : |y - (p : ℝ)| < 8 := (mem_filter.mp hp).2
      rw [abs_lt] at hlt
      have hfl1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have hfl2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      refine mem_Icc.mpr ⟨?_, ?_⟩
      · by_contra h; push_neg at h
        have h1 : (p : ℝ) + 1 ≤ (⌊y⌋₊ - 8 : ℕ) := by exact_mod_cast h
        have h2 : (⌊y⌋₊ - 8 : ℕ) ≤ ⌊y⌋₊ := Nat.sub_le _ _
        by_cases h8 : 8 ≤ ⌊y⌋₊
        · have h3 : ((⌊y⌋₊ - 8 : ℕ) : ℝ) = (⌊y⌋₊ : ℝ) - 8 := by simpa using Nat.cast_sub (R := ℝ) h8
          linarith
        · omega
      · have : (p : ℝ) < (⌊y⌋₊ : ℝ) + 9 := by linarith
        have : p < ⌊y⌋₊ + 9 := by exact_mod_cast this
        omega
    have hcard_near : S_near.card ≤ 18 :=
      (Finset.card_le_card hsub_near).trans (by simp; omega)
    calc ∑ p ∈ S_near, (1 : ℝ) / |y - (p : ℝ)|
        ≤ ∑ _p ∈ S_near, (2 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS := mem_filter.mp (mem_filter.mp hp).1
          have hhalf := half_le_abs_sub_of_nearest hmin hpS.2.1.isPrimePow hpS.2.2
          rw [div_le_iff₀ (by linarith)]; linarith
      _ = (S_near.card : ℝ) * 2 := by simp
      _ ≤ 18 * 2 := by gcongr; exact_mod_cast hcard_near
      _ = 36 := by norm_num
  -- Bound S_far by dyadic shells 2^j <= |y - p| < 2^(j+1) for j in Icc 3 K
  let K : ℕ := Nat.log 2 (⌊2 * y⌋₊ + 2) + 3
  let shell : ℕ → Finset ℕ := fun j =>
    S_far.filter (fun p : ℕ => (2 : ℝ) ^ j ≤ |y - (p : ℝ)| ∧ |y - (p : ℝ)| < (2 : ℝ) ^ (j + 1))
  have hcover : S_far ⊆ (Finset.Icc 3 K).biUnion shell := by
    intro p hp
    have hpS := mem_filter.mp hp
    have hpI := mem_Icc.mp (mem_filter.mp hpS.1).1
    have hge8 : (8 : ℝ) ≤ |y - (p : ℝ)| := hpS.2
    have hle2y : |y - (p : ℝ)| ≤ 2 * y := by
      have hp_le : (p : ℝ) ≤ 2 * y := (Nat.le_floor_iff (by positivity)).mp hpI.2
      rw [abs_le]; constructor <;> linarith
    let j : ℕ := Nat.log 2 ⌊|y - (p : ℝ)|⌋₊
    have hj_ge3 : 3 ≤ j := by
      have h8fl : 8 ≤ ⌊|y - (p : ℝ)|⌋₊ := (Nat.le_floor_iff (abs_nonneg _)).mpr hge8
      have h1 : Nat.log 2 8 ≤ j := Nat.log_mono_right h8fl
      have h2 : Nat.log 2 8 = 3 := by decide
      omega
    have hj_leK : j ≤ K := by
      have hfl_le : ⌊|y - (p : ℝ)|⌋₊ ≤ ⌊2 * y⌋₊ + 2 := by
        have h1 : ⌊|y - (p : ℝ)|⌋₊ ≤ ⌊2 * y⌋₊ := Nat.floor_mono hle2y
        omega
      exact (Nat.log_mono_right hfl_le).trans (by omega)
    refine Finset.mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj_ge3, hj_leK⟩, mem_filter.mpr ⟨hp, ?_, ?_⟩⟩
    · have h1 : 2 ^ j ≤ ⌊|y - (p : ℝ)|⌋₊ := Nat.pow_log_le_self 2 (by
        have h8fl : 8 ≤ ⌊|y - (p : ℝ)|⌋₊ := (Nat.le_floor_iff (abs_nonneg _)).mpr hge8
        omega)
      have h1r : ((2 : ℝ) ^ j) ≤ (⌊|y - (p : ℝ)|⌋₊ : ℝ) := by exact_mod_cast h1
      exact h1r.trans (Nat.floor_le (abs_nonneg _))
    · have h2 : ⌊|y - (p : ℝ)|⌋₊ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2r : (⌊|y - (p : ℝ)|⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast h2
      linarith [Nat.lt_floor_add_one |y - (p : ℝ)|]
  have hshell_bound : ∀ j ∈ Finset.Icc 3 K,
      ∑ p ∈ shell j, (1 : ℝ) / |y - (p : ℝ)| ≤ 80 / ((j : ℝ) * Real.log 2) := by
    intro j hj
    have hj3 : 3 ≤ j := (mem_Icc.mp hj).1
    have h2j_ge8 : 8 ≤ 2 ^ j := by
      have : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj3
      omega
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    -- Split shell j into p > y and p < y
    let S_hi : Finset ℕ := (shell j).filter (fun p : ℕ => y < (p : ℝ))
    let S_lo : Finset ℕ := (shell j).filter (fun p : ℕ => (p : ℝ) ≤ y)
    have hcard_hi : (S_hi.card : ℝ) ≤ 12 * ((2 ^ j + 1 : ℕ) : ℝ) / Real.log ((2 ^ j + 1 : ℕ) : ℝ) := by
      let a : ℕ := ⌊y + (2 : ℝ) ^ j⌋₊ - 1
      have hsub : S_hi ⊆ (Finset.Ioc a (a + (2 ^ j + 1))).filter Nat.Prime := by
        intro p hp
        have hp1 := mem_filter.mp hp
        have hp2 := mem_filter.mp hp1.1
        have hp_prime : p.Prime := (mem_filter.mp (mem_filter.mp hp2.1).1).2.1
        have hlo : (2 : ℝ) ^ j ≤ (p : ℝ) - y := by
          have := hp2.2.1; rwa [abs_of_neg (by linarith [hp1.2]), neg_sub] at this
        have hhi : (p : ℝ) - y < (2 : ℝ) ^ (j + 1) := by
          have := hp2.2.2; rwa [abs_of_neg (by linarith [hp1.2]), neg_sub] at this
        have hfl_ge : 1 ≤ ⌊y + (2 : ℝ) ^ j⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by simp; linarith)
        have hpa : a < p := by
          have h1 : ⌊y + (2 : ℝ) ^ j⌋₊ ≤ p := by
            rw [← Nat.floor_natCast (R := ℝ) p]
            exact Nat.floor_mono (by linarith)
          omega
        have hpb : p ≤ a + (2 ^ j + 1) := by
          have h2 : (p : ℝ) < (⌊y + (2 : ℝ) ^ j⌋₊ : ℝ) + 1 + (2 : ℝ) ^ j := by
            have := Nat.lt_floor_add_one (y + (2 : ℝ) ^ j)
            rw [pow_succ] at hhi; linarith
          have h2n : p < ⌊y + (2 : ℝ) ^ j⌋₊ + 1 + 2 ^ j := by exact_mod_cast h2
          omega
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpa, hpb⟩, hp_prime⟩
      exact (by exact_mod_cast Finset.card_le_card hsub : (S_hi.card : ℝ) ≤ _).trans
        (brun_titchmarsh a (2 ^ j + 1) (by omega))
    have hcard_lo : (S_lo.card : ℝ) ≤ 12 * ((2 ^ j + 1 : ℕ) : ℝ) / Real.log ((2 ^ j + 1 : ℕ) : ℝ) := by
      let a : ℕ := ⌊max 0 (y - (2 : ℝ) ^ (j + 1))⌋₊
      have hsub : S_lo ⊆ (Finset.Ioc a (a + (2 ^ j + 1))).filter Nat.Prime := by
        intro p hp
        have hp1 := mem_filter.mp hp
        have hp2 := mem_filter.mp hp1.1
        have hp_prime : p.Prime := (mem_filter.mp (mem_filter.mp hp2.1).1).2.1
        have hlo : (2 : ℝ) ^ j ≤ y - (p : ℝ) := by
          have := hp2.2.1; rwa [abs_of_nonneg (by linarith [hp1.2])] at this
        have hhi : y - (p : ℝ) < (2 : ℝ) ^ (j + 1) := by
          have := hp2.2.2; rwa [abs_of_nonneg (by linarith [hp1.2])] at this
        have hpa : a < p := by
          by_cases hneg : y - (2 : ℝ) ^ (j + 1) ≤ 0
          · have ha0 : a = 0 := by simp [a, max_eq_left hneg]
            rw [ha0]; exact hp_prime.pos
          · push_neg at hneg
            have h1 : (a : ℝ) ≤ y - (2 : ℝ) ^ (j + 1) := by
              dsimp only [a]; rw [max_eq_right hneg.le]; exact Nat.floor_le hneg.le
            have h2 : (a : ℝ) < (p : ℝ) := by linarith
            exact_mod_cast h2
        have hpb : p ≤ a + (2 ^ j + 1) := by
          have h1 : y - (2 : ℝ) ^ (j + 1) < (a : ℝ) + 1 := by
            have := Nat.lt_floor_add_one (max 0 (y - (2 : ℝ) ^ (j + 1)))
            linarith [le_max_right 0 (y - (2 : ℝ) ^ (j + 1))]
          have h2 : (p : ℝ) < (a : ℝ) + 1 + (2 : ℝ) ^ j := by
            rw [pow_succ] at h1; linarith
          have h2n : p < a + 1 + 2 ^ j := by exact_mod_cast h2
          omega
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpa, hpb⟩, hp_prime⟩
      exact (by exact_mod_cast Finset.card_le_card hsub : (S_lo.card : ℝ) ≤ _).trans
        (brun_titchmarsh a (2 ^ j + 1) (by omega))
    have hcard_tot : ((shell j).card : ℝ) ≤ 24 * ((2 ^ j + 1 : ℕ) : ℝ) / Real.log ((2 ^ j + 1 : ℕ) : ℝ) := by
      have hcard_eq : (shell j).card = S_hi.card + S_lo.card := by
        have hdisj : Disjoint S_hi S_lo := by
          rw [Finset.disjoint_filter]; intro p _ h1 h2; linarith
        have hunion : S_hi ∪ S_lo = shell j := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, S_hi, S_lo]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases lt_or_ge y (p : ℝ) with hlt | hle
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, hle⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have h24 : 12 * ((2 ^ j + 1 : ℕ) : ℝ) / Real.log ((2 ^ j + 1 : ℕ) : ℝ) +
          12 * ((2 ^ j + 1 : ℕ) : ℝ) / Real.log ((2 ^ j + 1 : ℕ) : ℝ) =
          24 * ((2 ^ j + 1 : ℕ) : ℝ) / Real.log ((2 ^ j + 1 : ℕ) : ℝ) := by ring
      rw [hcard_eq, Nat.cast_add]; linarith
    have hlog_ge : (j : ℝ) * Real.log 2 ≤ Real.log ((2 ^ j + 1 : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ^ j ≤ ((2 ^ j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := Real.log_le_log h2j_pos h1
      rwa [Real.log_pow] at this
    have h2j1 : ((2 ^ j + 1 : ℕ) : ℝ) ≤ (9 / 8 : ℝ) * (2 : ℝ) ^ j := by
      have : (8 : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast h2j_ge8
      push_cast; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hj_pos : (0 : ℝ) < j := by positivity
    calc ∑ p ∈ shell j, (1 : ℝ) / |y - (p : ℝ)|
        ≤ ∑ _p ∈ shell j, (1 : ℝ) / (2 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact one_div_le_one_div_of_le h2j_pos (mem_filter.mp hp).2.1
      _ = ((shell j).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ j) := by simp
      _ ≤ (24 * ((2 ^ j + 1 : ℕ) : ℝ) / Real.log ((2 ^ j + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ j) := by gcongr
      _ ≤ (24 * ((9 / 8 : ℝ) * (2 : ℝ) ^ j) / ((j : ℝ) * Real.log 2)) * ((1 : ℝ) / (2 : ℝ) ^ j) := by
          gcongr
      _ = 27 / ((j : ℝ) * Real.log 2) := by
          calc (24 * ((9 / 8 : ℝ) * (2 : ℝ) ^ j) / ((j : ℝ) * Real.log 2)) * ((1 : ℝ) / (2 : ℝ) ^ j)
              = (24 * (9 / 8 : ℝ)) * ((2 : ℝ) ^ j / (2 : ℝ) ^ j) / ((j : ℝ) * Real.log 2) := by ring
            _ = 27 / ((j : ℝ) * Real.log 2) := by rw [div_self h2j_pos.ne']; norm_num
      _ ≤ 80 / ((j : ℝ) * Real.log 2) := by gcongr; norm_num
  have hfar : ∑ p ∈ S_far, (1 : ℝ) / |y - (p : ℝ)| ≤ 9000 * Real.log (Real.log (3 * y)) := by
    calc ∑ p ∈ S_far, (1 : ℝ) / |y - (p : ℝ)|
        ≤ ∑ p ∈ (Finset.Icc 3 K).biUnion shell, (1 : ℝ) / |y - (p : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ ≤ ∑ j ∈ Finset.Icc 3 K, ∑ p ∈ shell j, (1 : ℝ) / |y - (p : ℝ)| :=
          @finset_sum_biUnion_le ℕ ℕ _ (Finset.Icc 3 K) shell (fun p => (1 : ℝ) / |y - (p : ℝ)|) (fun _ => by positivity)
      _ ≤ ∑ j ∈ Finset.Icc 3 K, 80 / ((j : ℝ) * Real.log 2) := Finset.sum_le_sum hshell_bound
      _ = (80 / Real.log 2) * ∑ j ∈ Finset.Icc 3 K, (j : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm (j : ℝ) (Real.log 2), ← div_div, div_eq_mul_inv]
      _ ≤ (80 / Real.log 2) * (1 + Real.log (K : ℝ)) := by
          have hsub : Finset.Icc 3 K ⊆ Finset.Icc 1 K := fun j hj =>
            mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩
          have h1 : ∑ j ∈ Finset.Icc 3 K, (j : ℝ)⁻¹ ≤ ∑ j ∈ Finset.Icc 1 K, (j : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          exact mul_le_mul_of_nonneg_left (h1.trans (harmonic_sum_le_one_add_log K (by omega))) (by positivity)
      _ ≤ 9000 * Real.log (Real.log (3 * y)) := by
          have hlog2_ge : (0.6 : ℝ) ≤ Real.log 2 := by
            rw [Real.le_log_iff_exp_le (by norm_num)]
            have h := Real.exp_bound (x := (0.6 : ℝ)) (n := 4) (by norm_num) (by norm_num)
            simp [Finset.sum_range_succ, Nat.factorial] at h
            linarith [abs_le.mp h]
          have hlog3y_ge1 : (1 : ℝ) ≤ Real.log (3 * y) := by
            rw [Real.le_log_iff_exp_le (by positivity)]
            linarith [Real.exp_one_lt_d9]
          have hK_le : (K : ℝ) ≤ 8 * Real.log (3 * y) := by
            have h1 : (2 : ℝ) ^ (Nat.log 2 (⌊2 * y⌋₊ + 2)) ≤ (⌊2 * y⌋₊ + 2 : ℝ) := by
              exact_mod_cast Nat.pow_log_le_self 2 (by omega)
            have h2 : (⌊2 * y⌋₊ + 2 : ℝ) ≤ (3 * y) ^ (2 : ℕ) := by
              have hfl := Nat.floor_le (by positivity : 0 ≤ 2 * y)
              nlinarith
            have h3 := Real.log_le_log (by positivity) (h1.trans h2)
            rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h3
            have h4 : (Nat.log 2 (⌊2 * y⌋₊ + 2) : ℝ) ≤ 2 * Real.log (3 * y) / Real.log 2 := by
              rw [le_div_iff₀ (by linarith)]; linarith
            have h5 : 2 * Real.log (3 * y) / Real.log 2 ≤ 4 * Real.log (3 * y) := by
              rw [div_le_iff₀ (by linarith)]; nlinarith
            have hKcast : (K : ℝ) = (Nat.log 2 (⌊2 * y⌋₊ + 2) : ℝ) + 3 := by dsimp only [K]; push_cast; rfl
            linarith
          have hlogK : Real.log (K : ℝ) ≤ 3 + Real.log (Real.log (3 * y)) := by
            have h1 := Real.log_le_log (by positivity : (0 : ℝ) < K) hK_le
            rw [Real.log_mul (by norm_num) (by linarith)] at h1
            have hlog8 : Real.log 8 ≤ 3 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have : (2 : ℝ) ^ (3 : ℕ) ≤ Real.exp 3 := by
                rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
                exact pow_le_pow_left₀ (by norm_num) he 3
              linarith [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num]
            linarith
          have hll := one_div_twelve_le_log_log_three_mul hy
          have h1log : 1 + Real.log (K : ℝ) ≤ 50 * Real.log (Real.log (3 * y)) := by linarith
          have h80 : 80 / Real.log 2 ≤ 150 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have h1log_nn : 0 ≤ 1 + Real.log (K : ℝ) := by
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
            linarith [Real.log_nonneg hK1]
          have h80_nn : 0 ≤ 80 / Real.log 2 := by positivity
          nlinarith
  have hll := one_div_twelve_le_log_log_three_mul hy
  linarith

/-- Proper prime power sum: `sum_{n <= 2y, n = p^k, k >= 2, n ≠ m} Λ(n) / |y - n| <= C * log(3y) * log(log(3y))`. -/
lemma sum_proper_primePows_le {y : ℝ} (hy : 1 < y) {m : ℕ}
    (hmin : ∀ n : ℕ, IsPrimePow n → |y - (m : ℝ)| ≤ |y - (n : ℝ)|) :
    ∑ n ∈ (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Prime ∧ n ≠ m),
      ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| ≤
        6000 * (Real.log (3 * y) * Real.log (Real.log (3 * y))) := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Prime ∧ n ≠ m)
  let K : ℕ := Nat.log 2 (⌊2 * y⌋₊ + 2) + 2
  -- Cover S by pairs (k, a) with 2 <= k <= K, 2 <= a <= ⌊(2y)^(1/k)⌋₊, n = a^k
  let layer : ℕ → Finset ℕ := fun k =>
    S.filter (fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = p ^ k)
  have hcover : S ⊆ (Finset.Icc 2 K).biUnion layer := by
    intro n hn
    obtain ⟨hnI, hpp, hnp, _⟩ := mem_filter.mp hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkpos) with rfl | hgt
      · simp at hnp; exact absurd hp hnp
      · exact hgt
    have hkK : k ≤ K := by
      have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      have hpk_le : p ^ k ≤ ⌊2 * y⌋₊ + 2 := by have := (mem_Icc.mp hnI).2; omega
      have hlog := Nat.log_mono_right (b := 2) (h2k.trans hpk_le)
      rw [Nat.log_pow (by norm_num)] at hlog
      omega
    exact Finset.mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk2, hkK⟩, mem_filter.mpr ⟨hn, p, hp, rfl⟩⟩
  have hpow_diff : ∀ (k : ℕ) (a r : ℝ), 2 ≤ k → 0 ≤ a → 0 ≤ r →
      |a - r| * r ^ (k - 1) ≤ |a ^ k - r ^ k| := by
    intro k a r hk ha hr
    have hgeom : ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → u ≤ v → (v - u) * v ^ (k - 1) ≤ v ^ k - u ^ k := by
      intro u v hu hv huv
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hfac := geom_sum₂_mul v u (j + 1)
      simp only [Nat.add_sub_cancel] at hfac
      -- v^(j+1) - u^(j+1) = (sum_{i=0}^j v^i * u^(j-i)) * (v - u)
      have hsum_ge : v ^ j ≤ ∑ i ∈ Finset.range (j + 1), v ^ i * u ^ (j - i) := by
        have hmem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
        calc v ^ j = v ^ j * u ^ (j - j) := by simp
          _ ≤ ∑ i ∈ Finset.range (j + 1), v ^ i * u ^ (j - i) :=
            Finset.single_le_sum (f := fun i => v ^ i * u ^ (j - i))
              (fun i _ => mul_nonneg (pow_nonneg hv _) (pow_nonneg hu _)) hmem
      have hsub_nn : 0 ≤ v - u := sub_nonneg.mpr huv
      rw [← hfac]
      nlinarith
    rcases le_total a r with har | hra
    · rw [abs_of_nonpos (sub_nonpos.mpr har), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha har k)), neg_sub]
      exact hgeom a r ha hr har
    · rw [abs_of_nonneg (sub_nonneg.mpr hra),
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr hra k))]
      calc (a - r) * r ^ (k - 1)
          ≤ (a - r) * a ^ (k - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hra _) (sub_nonneg.mpr hra)
        _ ≤ a ^ k - r ^ k := hgeom r a hr ha hra
  have hlayer_bound : ∀ k ∈ Finset.Icc 2 K,
      ∑ n ∈ layer k, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| ≤
        4 * Real.log (3 * y) / (k : ℝ) +
          12 * (Real.log (3 * y)) ^ 2 / (((k : ℝ) ^ 2) * Real.sqrt y) := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlog3y_nn : 0 ≤ Real.log (3 * y) := Real.log_nonneg (by linarith)
    let r : ℝ := y ^ ((1 : ℝ) / (k : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by linarith) _
    have hr_pow : r ^ k = y := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ y)]
      have : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have hr_km1 : Real.sqrt y ≤ r ^ (k - 1) := by
      rw [Real.sqrt_eq_rpow]
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ y)]
      refine Real.rpow_le_rpow_of_exponent_le hy.le ?_
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
      rw [hk_cast]
      have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hk_pos]
      linarith
    -- Map layer k into primes p <= ⌊(2y)^(1/k)⌋₊
    let N : ℕ := ⌊(2 * y) ^ ((1 : ℝ) / (k : ℝ))⌋₊
    have hsub_img : layer k ⊆ (Finset.Icc 2 N).image (fun a => a ^ k) := by
      intro n hn
      obtain ⟨hnS, p, hp, rfl⟩ := mem_filter.mp hn
      have hp_le : (p : ℝ) ^ k ≤ 2 * y := by
        have := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp (mem_filter.mp hnS).1).2
        exact_mod_cast this
      have hpN : p ≤ N := by
        refine (Nat.le_floor_iff (by positivity)).mpr ?_
        have h1 := Real.rpow_le_rpow (by positivity) hp_le (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp
        rwa [this, Real.rpow_one] at h1
      exact Finset.mem_image.mpr ⟨p, mem_Icc.mpr ⟨hp.two_le, hpN⟩, rfl⟩
    -- Bound each term by log(3y)/k / |y - n|
    have hvm_le : ∀ n ∈ layer k, ArithmeticFunction.vonMangoldt n ≤ Real.log (3 * y) / (k : ℝ) := by
      intro n hn
      obtain ⟨hnS, p, hp, rfl⟩ := mem_filter.mp hn
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hpk : (p : ℝ) ^ k ≤ 3 * y := by
        have := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp (mem_filter.mp hnS).1).2
        have h1 : ((p ^ k : ℕ) : ℝ) ≤ 2 * y := this
        push_cast at h1; linarith
      have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) k) hpk
      rw [Real.log_pow] at hlog
      exact (le_div_iff₀ hk_pos).mpr (by linarith)
    -- Split layer k into |a - r| < 1 (at most 2 terms) and |a - r| >= 1
    let L_near : Finset ℕ := (layer k).filter (fun n : ℕ => |((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) - r| < 1)
    let L_far : Finset ℕ := (layer k).filter (fun n : ℕ => 1 ≤ |((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) - r|)
    have hsp : ∑ n ∈ layer k, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| =
        (∑ n ∈ L_near, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|) +
        (∑ n ∈ L_far, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|) := by
      rw [← Finset.sum_filter_add_sum_filter_not (layer k) (fun n : ℕ => |((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) - r| < 1)]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext n; simp [L_far]
    rw [hsp]
    apply _root_.add_le_add
    · -- L_near has card <= 2 (maps injectively into {⌊r⌋₊, ⌊r⌋₊ + 1})
      have hnear_sub : L_near ⊆ ({⌊r⌋₊, ⌊r⌋₊ + 1} : Finset ℕ).image (fun a => a ^ k) := by
        intro n hn
        obtain ⟨hnl, hlt⟩ := mem_filter.mp hn
        obtain ⟨_, p, hp, rfl⟩ := mem_filter.mp hnl
        have hroot : (((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) = (p : ℝ) := by
          push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp
          rw [this, Real.rpow_one]
        rw [hroot, abs_lt] at hlt
        have hfl1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr_pos.le
        have hfl2 : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
        have hp1 : ⌊r⌋₊ ≤ p := by
          by_contra h; push_neg at h
          have : (p : ℝ) + 1 ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast h
          linarith
        have hp2 : p ≤ ⌊r⌋₊ + 1 := by
          have : (p : ℝ) < (⌊r⌋₊ : ℝ) + 2 := by linarith
          have : p < ⌊r⌋₊ + 2 := by exact_mod_cast this
          omega
        refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hcard2 : L_near.card ≤ 2 :=
        (Finset.card_le_card hnear_sub).trans (Finset.card_image_le.trans (by simp))
      calc ∑ n ∈ L_near, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|
          ≤ ∑ _n ∈ L_near, (Real.log (3 * y) / (k : ℝ)) / ((1 : ℝ) / 2) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnl := (mem_filter.mp hn).1
            have hnS := mem_filter.mp (mem_filter.mp hnl).1
            have hhalf := half_le_abs_sub_of_nearest hmin hnS.2.1 hnS.2.2.2
            exact div_le_div₀ (by positivity) (hvm_le n hnl) (by norm_num) hhalf
        _ = (L_near.card : ℝ) * (2 * Real.log (3 * y) / (k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * (2 * Real.log (3 * y) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (by positivity)
        _ = 4 * Real.log (3 * y) / (k : ℝ) := by ring
    · -- L_far: map n = p^k to p ∈ Icc 2 N with |p - r| >= 1, bound |y - p^k| >= |p - r| * sqrt y
      let A_far : Finset ℕ := (Finset.Icc 1 N).filter (fun a : ℕ => 1 ≤ |(a : ℝ) - r|)
      have hfar_sub : L_far ⊆ A_far.image (fun a => a ^ k) := by
        intro n hn
        obtain ⟨hnl, hge1⟩ := mem_filter.mp hn
        obtain ⟨hnS, p, hp, rfl⟩ := mem_filter.mp hnl
        have hroot : (((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) = (p : ℝ) := by
          push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp
          rw [this, Real.rpow_one]
        rw [hroot] at hge1
        have hp_le : (p : ℝ) ^ k ≤ 2 * y := by
          have := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp (mem_filter.mp hnS).1).2
          exact_mod_cast this
        have hpN : p ≤ N := by
          refine (Nat.le_floor_iff (by positivity)).mpr ?_
          have h1 := Real.rpow_le_rpow (by positivity) hp_le (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
          have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp
          rwa [this, Real.rpow_one] at h1
        exact Finset.mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hpN⟩, hge1⟩, rfl⟩
      have hterm_far : ∀ n ∈ L_far,
          ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| ≤
            (Real.log (3 * y) / ((k : ℝ) * Real.sqrt y)) * (1 / |((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) - r|) := by
        intro n hn
        obtain ⟨hnl, hge1⟩ := mem_filter.mp hn
        obtain ⟨_, p, hp, rfl⟩ := mem_filter.mp hnl
        have hroot : (((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) = (p : ℝ) := by
          push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp
          rw [this, Real.rpow_one]
        rw [hroot] at hge1 ⊢
        have hdiff : |(p : ℝ) - r| * Real.sqrt y ≤ |y - ((p ^ k : ℕ) : ℝ)| := by
          have h1 := hpow_diff k (p : ℝ) r hk2 (Nat.cast_nonneg p) hr_pos.le
          have h2 : |(p : ℝ) - r| * Real.sqrt y ≤ |(p : ℝ) - r| * r ^ (k - 1) :=
            mul_le_mul_of_nonneg_left hr_km1 (abs_nonneg _)
          calc |(p : ℝ) - r| * Real.sqrt y ≤ |(p : ℝ) - r| * r ^ (k - 1) := h2
            _ ≤ |(p : ℝ) ^ k - r ^ k| := h1
            _ = |y - ((p ^ k : ℕ) : ℝ)| := by rw [hr_pow, abs_sub_comm]; push_cast; rfl
        have hpos_den : 0 < |(p : ℝ) - r| * Real.sqrt y := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
        calc ArithmeticFunction.vonMangoldt (p ^ k) / |y - ((p ^ k : ℕ) : ℝ)|
            ≤ (Real.log (3 * y) / (k : ℝ)) / (|(p : ℝ) - r| * Real.sqrt y) :=
              div_le_div₀ (by positivity) (hvm_le _ hnl) hpos_den hdiff
          _ = (Real.log (3 * y) / ((k : ℝ) * Real.sqrt y)) * (1 / |(p : ℝ) - r|) := by ring
      -- Bound ∑ a ∈ A_far, 1 / |a - r| ≤ 4 * (1 + log N) ≤ 12 * log (3 * y) / k when 2 ≤ N
      have hA_sum : 2 ≤ N → ∑ a ∈ A_far, (1 : ℝ) / |(a : ℝ) - r| ≤ 12 * Real.log (3 * y) / (k : ℝ) := by
        -- Split into a > r (so a - r >= 1, a >= ⌊r⌋₊ + 1) and a < r (so r - a >= 1, a <= ⌊r⌋₊)
        let A_hi : Finset ℕ := A_far.filter (fun a : ℕ => r < (a : ℝ))
        let A_lo : Finset ℕ := A_far.filter (fun a : ℕ => (a : ℝ) ≤ r)
        have hspA : ∑ a ∈ A_far, (1 : ℝ) / |(a : ℝ) - r| =
            (∑ a ∈ A_hi, (1 : ℝ) / |(a : ℝ) - r|) + (∑ a ∈ A_lo, (1 : ℝ) / |(a : ℝ) - r|) := by
          rw [← Finset.sum_filter_add_sum_filter_not A_far (fun a => r < (a : ℝ))]
          congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext a; simp [A_lo]
        have hhi_le : ∑ a ∈ A_hi, (1 : ℝ) / |(a : ℝ) - r| ≤ 2 * (1 + Real.log ((max 1 N : ℕ) : ℝ)) := by
          by_cases hN0 : N = 0
          · have : A_hi = ∅ := by
              ext a; simp [A_hi, A_far, hN0]
            rw [this, Finset.sum_empty]; positivity
          · -- Map a ∈ A_hi to d = a - ⌊r⌋₊ ∈ Icc 1 N; note (a - r) >= (a - (⌊r⌋₊ + 1)) and >= 1, so 2*(a - r) >= d
            have hstep_hi : ∑ a ∈ A_hi, (1 : ℝ) / |(a : ℝ) - r| ≤
                ∑ a ∈ A_hi, (2 : ℝ) * ((a - ⌊r⌋₊ : ℕ) : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha1 := mem_filter.mp ha
              have ha2 := mem_filter.mp ha1.1
              have hge1 : 1 ≤ (a : ℝ) - r := by
                have := ha2.2; rwa [abs_of_pos (sub_pos.mpr ha1.2)] at this
              have hfl : (⌊r⌋₊ : ℝ) ≤ r ∧ r < (⌊r⌋₊ : ℝ) + 1 := ⟨Nat.floor_le hr_pos.le, Nat.lt_floor_add_one r⟩
              have ha_gt : ⌊r⌋₊ < a := by
                have : (⌊r⌋₊ : ℝ) < (a : ℝ) := by linarith
                exact_mod_cast this
              have hcast : ((a - ⌊r⌋₊ : ℕ) : ℝ) = (a : ℝ) - (⌊r⌋₊ : ℝ) := by exact_mod_cast Nat.cast_sub ha_gt.le
              have h2le : ((a - ⌊r⌋₊ : ℕ) : ℝ) ≤ 2 * ((a : ℝ) - r) := by linarith
              rw [abs_of_pos (sub_pos.mpr ha1.2), div_le_iff₀ (by linarith)]
              have hd_pos : (0 : ℝ) < ((a - ⌊r⌋₊ : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - ⌊r⌋₊ by omega)
              have hmul : (2 : ℝ) * ((a - ⌊r⌋₊ : ℕ) : ℝ)⁻¹ * ((a : ℝ) - r) =
                  (2 * ((a : ℝ) - r)) / ((a - ⌊r⌋₊ : ℕ) : ℝ) := by ring
              rw [hmul, one_le_div hd_pos]
              exact h2le
            refine hstep_hi.trans ?_
            rw [← Finset.mul_sum]
            have hinj : Set.InjOn (fun a : ℕ => a - ⌊r⌋₊) ↑A_hi := by
              intro a ha b hb hab
              have ha1 : ⌊r⌋₊ ≤ a := by
                have := (mem_filter.mp ha).2
                have : (⌊r⌋₊ : ℝ) < (a : ℝ) := (Nat.floor_le hr_pos.le).trans_lt this
                exact_mod_cast this.le
              have hb1 : ⌊r⌋₊ ≤ b := by
                have := (mem_filter.mp hb).2
                have : (⌊r⌋₊ : ℝ) < (b : ℝ) := (Nat.floor_le hr_pos.le).trans_lt this
                exact_mod_cast this.le
              dsimp only at hab
              omega
            rw [← Finset.sum_image (f := fun d : ℕ => (d : ℝ)⁻¹) (g := fun a => a - ⌊r⌋₊) hinj]
            have hsub_d : A_hi.image (fun a => a - ⌊r⌋₊) ⊆ Finset.Icc 1 (max 1 N) := by
              intro d hd
              rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
              have haI := mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1
              have ha_gt : ⌊r⌋₊ < a := by
                have : (⌊r⌋₊ : ℝ) < (a : ℝ) := (Nat.floor_le hr_pos.le).trans_lt (mem_filter.mp ha).2
                exact_mod_cast this
              exact mem_Icc.mpr ⟨by omega, (Nat.sub_le a ⌊r⌋₊).trans (haI.2.trans (le_max_right _ _))⟩
            have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun _ _ _ => by positivity)).trans
              (harmonic_sum_le_one_add_log (max 1 N) (le_max_left _ _))
            exact mul_le_mul_of_nonneg_left h1 (by norm_num)
        have hlo_le : ∑ a ∈ A_lo, (1 : ℝ) / |(a : ℝ) - r| ≤ 2 * (1 + Real.log ((max 1 N : ℕ) : ℝ)) := by
          have hstep_lo : ∑ a ∈ A_lo, (1 : ℝ) / |(a : ℝ) - r| ≤
              ∑ a ∈ A_lo, (2 : ℝ) * ((⌊r⌋₊ + 1 - a : ℕ) : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha1 := mem_filter.mp ha
            have ha2 := mem_filter.mp ha1.1
            have hge1 : 1 ≤ r - (a : ℝ) := by
              have := ha2.2; rwa [abs_of_nonpos (sub_nonpos.mpr ha1.2), neg_sub] at this
            have hfl : (⌊r⌋₊ : ℝ) ≤ r ∧ r < (⌊r⌋₊ : ℝ) + 1 := ⟨Nat.floor_le hr_pos.le, Nat.lt_floor_add_one r⟩
            have ha_le : a ≤ ⌊r⌋₊ := by
              have : (a : ℝ) < (⌊r⌋₊ : ℝ) + 1 := by linarith
              have : a < ⌊r⌋₊ + 1 := by exact_mod_cast this
              omega
            have hcast : ((⌊r⌋₊ + 1 - a : ℕ) : ℝ) = (⌊r⌋₊ : ℝ) + 1 - (a : ℝ) := by
              have : a ≤ ⌊r⌋₊ + 1 := by omega
              have := Nat.cast_sub (R := ℝ) this
              push_cast at this; exact this
            have h2le : ((⌊r⌋₊ + 1 - a : ℕ) : ℝ) ≤ 2 * (r - (a : ℝ)) := by linarith
            rw [abs_of_nonpos (sub_nonpos.mpr ha1.2), neg_sub, div_le_iff₀ (by linarith)]
            have hd_pos : (0 : ℝ) < ((⌊r⌋₊ + 1 - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < ⌊r⌋₊ + 1 - a by omega)
            have hmul : (2 : ℝ) * ((⌊r⌋₊ + 1 - a : ℕ) : ℝ)⁻¹ * (r - (a : ℝ)) =
                (2 * (r - (a : ℝ))) / ((⌊r⌋₊ + 1 - a : ℕ) : ℝ) := by ring
            rw [hmul, one_le_div hd_pos]
            exact h2le
          refine hstep_lo.trans ?_
          rw [← Finset.mul_sum]
          have hinj : Set.InjOn (fun a : ℕ => ⌊r⌋₊ + 1 - a) ↑A_lo := by
            intro a ha b hb hab
            have ha1 : a ≤ ⌊r⌋₊ + 1 := by
              have : (a : ℝ) < (⌊r⌋₊ : ℝ) + 1 := (mem_filter.mp ha).2.trans_lt (Nat.lt_floor_add_one r)
              have : a < ⌊r⌋₊ + 1 := by exact_mod_cast this
              omega
            have hb1 : b ≤ ⌊r⌋₊ + 1 := by
              have : (b : ℝ) < (⌊r⌋₊ : ℝ) + 1 := (mem_filter.mp hb).2.trans_lt (Nat.lt_floor_add_one r)
              have : b < ⌊r⌋₊ + 1 := by exact_mod_cast this
              omega
            dsimp only at hab
            omega
          rw [← Finset.sum_image (f := fun d : ℕ => (d : ℝ)⁻¹) (g := fun a => ⌊r⌋₊ + 1 - a) hinj]
          have hsub_d : A_lo.image (fun a => ⌊r⌋₊ + 1 - a) ⊆ Finset.Icc 1 (max 1 N) := by
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
            have haI := mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1
            have ha_le : a ≤ ⌊r⌋₊ := by
              have hge1 : 1 ≤ r - (a : ℝ) := by
                have := (mem_filter.mp (mem_filter.mp ha).1).2
                rwa [abs_of_nonpos (sub_nonpos.mpr (mem_filter.mp ha).2), neg_sub] at this
              have : (a : ℝ) < (⌊r⌋₊ : ℝ) + 1 := by linarith [Nat.lt_floor_add_one r]
              have : a < ⌊r⌋₊ + 1 := by exact_mod_cast this
              omega
            have hrN : ⌊r⌋₊ ≤ N := by
              refine Nat.floor_mono ?_
              exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun _ _ _ => by positivity)).trans
            (harmonic_sum_le_one_add_log (max 1 N) (le_max_left _ _))
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
        -- Bound ∑ a ∈ A_far, 1/|a - r| when N >= 2; when N < 2, L_far is empty!
        have hN_ge2 : 2 ≤ N → ∑ a ∈ A_far, (1 : ℝ) / |(a : ℝ) - r| ≤ 12 * Real.log (3 * y) / (k : ℝ) := by
          intro hN2
          rw [hspA]
          have hmaxN : max 1 N = N := max_eq_right (by omega)
          rw [hmaxN] at hhi_le hlo_le
          have hN_le_rpow : (N : ℝ) ≤ (2 * y) ^ ((1 : ℝ) / (k : ℝ)) := Nat.floor_le (by positivity)
          have hlogN : Real.log (N : ℝ) ≤ Real.log (3 * y) / (k : ℝ) := by
            have h1 := Real.log_le_log (by positivity : (0 : ℝ) < N) hN_le_rpow
            rw [Real.log_rpow (by positivity)] at h1
            have h2 : Real.log (2 * y) ≤ Real.log (3 * y) := Real.log_le_log (by positivity) (by linarith)
            calc Real.log (N : ℝ) ≤ (1 : ℝ) / (k : ℝ) * Real.log (2 * y) := h1
              _ ≤ (1 : ℝ) / (k : ℝ) * Real.log (3 * y) := by gcongr
              _ = Real.log (3 * y) / (k : ℝ) := by ring
          have h1_le : (1 : ℝ) ≤ 2 * Real.log (3 * y) / (k : ℝ) := by
            have h2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
            have hlog2 : (0.6 : ℝ) ≤ Real.log (N : ℝ) := by
              have h06 : (0.6 : ℝ) ≤ Real.log 2 := by
                rw [Real.le_log_iff_exp_le (by norm_num)]
                have h := Real.exp_bound (x := (0.6 : ℝ)) (n := 4) (by norm_num) (by norm_num)
                simp [Finset.sum_range_succ, Nat.factorial] at h
                linarith [abs_le.mp h]
              exact h06.trans (Real.log_le_log (by norm_num) h2r)
            have h2mul : 2 * Real.log (3 * y) / (k : ℝ) = 2 * (Real.log (3 * y) / (k : ℝ)) := by ring
            linarith
          have h12mul : 12 * Real.log (3 * y) / (k : ℝ) = 12 * (Real.log (3 * y) / (k : ℝ)) := by ring
          have h2mul : 2 * Real.log (3 * y) / (k : ℝ) = 2 * (Real.log (3 * y) / (k : ℝ)) := by ring
          linarith
        exact hN_ge2
      by_cases hN2 : 2 ≤ N
      · have hA_bound := hA_sum hN2
        have hpow_inj : Set.InjOn (fun a : ℕ => a ^ k) ↑A_far := by
          intro a _ b _ hab
          exact Nat.pow_left_injective (by omega : k ≠ 0) hab
        have himg_eq : ∑ n ∈ A_far.image (fun a => a ^ k),
            (Real.log (3 * y) / ((k : ℝ) * Real.sqrt y)) * (1 / |((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) - r|) =
            (Real.log (3 * y) / ((k : ℝ) * Real.sqrt y)) * ∑ a ∈ A_far, (1 : ℝ) / |(a : ℝ) - r| := by
          rw [Finset.sum_image hpow_inj, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 2
          have hroot : (((a ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) = (a : ℝ) := by
            push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]
            have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp
            rw [this, Real.rpow_one]
          rw [hroot]
        calc ∑ n ∈ L_far, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|
            ≤ ∑ n ∈ L_far, (Real.log (3 * y) / ((k : ℝ) * Real.sqrt y)) * (1 / |((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) - r|) :=
              Finset.sum_le_sum hterm_far
          _ ≤ ∑ n ∈ A_far.image (fun a => a ^ k),
                (Real.log (3 * y) / ((k : ℝ) * Real.sqrt y)) * (1 / |((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) - r|) :=
              Finset.sum_le_sum_of_subset_of_nonneg hfar_sub (fun _ _ _ => by positivity)
          _ = (Real.log (3 * y) / ((k : ℝ) * Real.sqrt y)) * ∑ a ∈ A_far, (1 : ℝ) / |(a : ℝ) - r| := himg_eq
          _ ≤ (Real.log (3 * y) / ((k : ℝ) * Real.sqrt y)) * (12 * Real.log (3 * y) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hA_bound (by positivity)
          _ = 12 * (Real.log (3 * y)) ^ 2 / (((k : ℝ) ^ 2) * Real.sqrt y) := by ring
      · have hL_empty : L_far = ∅ := by
          ext n; simp only [Finset.notMem_empty, iff_false]
          intro hn
          have hmem := hsub_img (mem_filter.mp hn).1
          rcases Finset.mem_image.mp hmem with ⟨a, ha, _⟩
          have := mem_Icc.mp ha; omega
        rw [hL_empty, Finset.sum_empty]
        positivity
  -- Sum hlayer_bound over k in Icc 2 K
  have hinv_sq_sum : ∑ k ∈ Finset.Icc 2 K, ((k : ℝ) ^ 2)⁻¹ ≤ 1 := by
    have hstep : ∀ k : ℕ, 2 ≤ k → ((k : ℝ) ^ 2)⁻¹ ≤ ((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹ := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
      rw [hcast, inv_sub_inv (by linarith) hk_pos.ne']
      have hnum : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
      rw [hnum]
      have : ((k : ℝ) - 1) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      exact inv_anti₀ (by nlinarith) this |>.trans_eq (by rw [one_div])
    have htel_gen : ∀ M : ℕ, 2 ≤ M →
        ∑ k ∈ Finset.Icc 2 M, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) = 1 - (M : ℝ)⁻¹ := by
      intro M hM
      induction M with
      | zero => omega
      | succ m ih =>
        rcases m with _ | m
        · omega
        · rcases m with _ | m
          · simp
          · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
            simp only [Nat.add_sub_cancel]
            ring
    have htel : ∑ k ∈ Finset.Icc 2 K, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) = 1 - (K : ℝ)⁻¹ :=
      htel_gen K (by omega)
    calc ∑ k ∈ Finset.Icc 2 K, ((k : ℝ) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.Icc 2 K, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) :=
          Finset.sum_le_sum fun k hk => hstep k (mem_Icc.mp hk).1
      _ = 1 - (K : ℝ)⁻¹ := htel
      _ ≤ 1 := by linarith [inv_nonneg.mpr (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hlog_sq_div_sqrt : (Real.log (3 * y)) ^ 2 / Real.sqrt y ≤ 32 := by
    have h4 : Real.log (3 * y) ≤ 4 * (3 * y) ^ ((1 : ℝ) / 4) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (3 * y) ^ ((1 : ℝ) / 4))
      rw [Real.log_rpow (by positivity)] at h
      linarith
    have hsq : (Real.log (3 * y)) ^ 2 ≤ 16 * Real.sqrt (3 * y) := by
      have hnn : 0 ≤ Real.log (3 * y) := Real.log_nonneg (by linarith)
      have hpow : ((3 * y) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) = Real.sqrt (3 * y) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      calc (Real.log (3 * y)) ^ 2 ≤ (4 * (3 * y) ^ ((1 : ℝ) / 4)) ^ 2 :=
            pow_le_pow_left₀ hnn h4 2
        _ = 16 * ((3 * y) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by ring
        _ = 16 * Real.sqrt (3 * y) := by rw [hpow]
    have hsqrt3 : Real.sqrt (3 * y) ≤ 2 * Real.sqrt y := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg y]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    linarith
  have hlog3y_ge1 : (1 : ℝ) ≤ Real.log (3 * y) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hll := one_div_twelve_le_log_log_three_mul hy
  have hlogK_bound : 1 + Real.log (K : ℝ) ≤ 50 * Real.log (Real.log (3 * y)) := by
    have hlog2_ge : (0.6 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_bound (x := (0.6 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith [abs_le.mp h]
    have hK_le : (K : ℝ) ≤ 8 * Real.log (3 * y) := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 (⌊2 * y⌋₊ + 2)) ≤ (⌊2 * y⌋₊ + 2 : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 : (⌊2 * y⌋₊ + 2 : ℝ) ≤ (3 * y) ^ (2 : ℕ) := by
        have hfl := Nat.floor_le (by positivity : 0 ≤ 2 * y); nlinarith
      have h3 := Real.log_le_log (by positivity) (h1.trans h2)
      rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h3
      have h4 : (Nat.log 2 (⌊2 * y⌋₊ + 2) : ℝ) ≤ 2 * Real.log (3 * y) / Real.log 2 := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have h5 : 2 * Real.log (3 * y) / Real.log 2 ≤ 4 * Real.log (3 * y) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hKcast : (K : ℝ) = (Nat.log 2 (⌊2 * y⌋₊ + 2) : ℝ) + 2 := by dsimp only [K]; push_cast; rfl
      linarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < K) hK_le
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have hlog8 : Real.log 8 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : (2 : ℝ) ^ (3 : ℕ) ≤ Real.exp 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) he 3
      linarith [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num]
    linarith
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|
      ≤ ∑ n ∈ (Finset.Icc 2 K).biUnion layer, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _))
    _ ≤ ∑ k ∈ Finset.Icc 2 K, ∑ n ∈ layer k, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| :=
        @finset_sum_biUnion_le ℕ ℕ _ (Finset.Icc 2 K) layer (fun n => ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|)
          (fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _))
    _ ≤ ∑ k ∈ Finset.Icc 2 K, (4 * Real.log (3 * y) / (k : ℝ) +
          12 * (Real.log (3 * y)) ^ 2 / (((k : ℝ) ^ 2) * Real.sqrt y)) := Finset.sum_le_sum hlayer_bound
    _ = 4 * Real.log (3 * y) * (∑ k ∈ Finset.Icc 2 K, (k : ℝ)⁻¹) +
        (12 * ((Real.log (3 * y)) ^ 2 / Real.sqrt y)) * (∑ k ∈ Finset.Icc 2 K, ((k : ℝ) ^ 2)⁻¹) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun _ _ => by ring)
          (Finset.sum_congr rfl fun _ _ => by ring)
    _ ≤ 4 * Real.log (3 * y) * (1 + Real.log (K : ℝ)) + (12 * 32) * 1 := by
        apply _root_.add_le_add
        · have hsub : Finset.Icc 2 K ⊆ Finset.Icc 1 K := fun k hk =>
            mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega, (mem_Icc.mp hk).2⟩
          have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (harmonic_sum_le_one_add_log K (by omega))
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        · exact mul_le_mul (by linarith) hinv_sq_sum (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ ≤ 200 * (Real.log (3 * y) * Real.log (Real.log (3 * y))) +
        4608 * (Real.log (3 * y) * Real.log (Real.log (3 * y))) := by
        apply _root_.add_le_add
        · calc 4 * Real.log (3 * y) * (1 + Real.log (K : ℝ))
              ≤ 4 * Real.log (3 * y) * (50 * Real.log (Real.log (3 * y))) :=
                mul_le_mul_of_nonneg_left hlogK_bound (by positivity)
            _ = 200 * (Real.log (3 * y) * Real.log (Real.log (3 * y))) := by ring
        · have hprod : (1 : ℝ) / 12 ≤ Real.log (3 * y) * Real.log (Real.log (3 * y)) := by nlinarith
          nlinarith
    _ ≤ 6000 * (Real.log (3 * y) * Real.log (Real.log (3 * y))) := by
        have : 0 ≤ Real.log (3 * y) * Real.log (Real.log (3 * y)) := by nlinarith
        linarith

end OMA.P_mo_515349_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_515349_R1_H1_R1.H1 := by
  open OMA.P_mo_515349_R1_H1_R1_H1 in
  refine ⟨16000, by norm_num, fun y hy => ?_⟩
  obtain ⟨m, hm_pp, hm_le, hm_min⟩ := exists_nearest_primePow hy
  refine ⟨m, hm_pp, hm_le, hm_min, ?_⟩
  let S := (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun n => n ≠ m)
  let S_p := (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun n => n.Prime ∧ n ≠ m)
  let S_pp := (Finset.Icc 1 ⌊2 * y⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Prime ∧ n ≠ m)
  have hsum_le : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)| ≤
      (∑ p ∈ S_p, ArithmeticFunction.vonMangoldt p / |y - (p : ℝ)|) +
      (∑ n ∈ S_pp, ArithmeticFunction.vonMangoldt n / |y - (n : ℝ)|) := by
    have hdisj : Disjoint S_p S_pp := by
      rw [Finset.disjoint_filter]; intro n _ h1 h2; exact h2.2.1 h1.1
    rw [← Finset.sum_union hdisj]
    have hsub : S_p ∪ S_pp ⊆ S := by
      intro n hn
      simp only [Finset.mem_union, Finset.mem_filter, S_p, S_pp, S] at hn ⊢
      rcases hn with ⟨h1, _, h2⟩ | ⟨h1, _, _, h2⟩ <;> exact ⟨h1, h2⟩
    refine le_of_eq (Finset.sum_subset hsub ?_).symm
    intro n hn hnot
    simp only [Finset.mem_union, Finset.mem_filter, S_p, S_pp, S] at hn hnot
    have hn_npp : ¬ IsPrimePow n := by
      intro hpp
      by_cases hp : n.Prime
      · exact hnot (Or.inl ⟨hn.1, hp, hn.2⟩)
      · exact hnot (Or.inr ⟨hn.1, hpp, hp, hn.2⟩)
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn_npp, zero_div]
  have hprime_part : ∑ p ∈ S_p, ArithmeticFunction.vonMangoldt p / |y - (p : ℝ)| ≤
      10000 * (Real.log (3 * y) * Real.log (Real.log (3 * y))) := by
    have h1 : ∑ p ∈ S_p, ArithmeticFunction.vonMangoldt p / |y - (p : ℝ)| ≤
        Real.log (3 * y) * ∑ p ∈ S_p, (1 : ℝ) / |y - (p : ℝ)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hp_le : (p : ℝ) ≤ 3 * y := by
        have := (Nat.le_floor_iff (by positivity)).mp hpI.2; linarith
      have hvm : ArithmeticFunction.vonMangoldt p ≤ Real.log (3 * y) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hpI.1) hp_le)
      calc ArithmeticFunction.vonMangoldt p / |y - (p : ℝ)|
          ≤ Real.log (3 * y) / |y - (p : ℝ)| := div_le_div_of_nonneg_right hvm (abs_nonneg _)
        _ = Real.log (3 * y) * (1 / |y - (p : ℝ)|) := by ring
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (sum_primes_inv_abs_le hy hm_min) (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * y))
    exact h2.trans_eq (by ring)
  have hpp_part := sum_proper_primePows_le hy hm_min
  linarith
