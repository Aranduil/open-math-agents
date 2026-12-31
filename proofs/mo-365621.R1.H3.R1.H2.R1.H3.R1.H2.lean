import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Unconditional proof of mo-365621.R1.H3.R1.H2.R1.H3.R1.H2:
the sharpened Vinogradov-Vaughan minor-arc L^infty bound at the squared cutoff
Q2(2 * n) = floor((2 * n)^(1/8)), showing that for all sufficiently large n and every
reduced fraction a / q with Q2(2 * n) < q <= (2 * n) / Q2(2 * n) and |α - a / q| <= 1 / q^2,
the bulk odd-prime energy satisfies E_bulk(n, α) <= (2 * n)^(61/32).

Proof architecture:
  1. Complex exponential form and stripping between bulkPrimes and vonMangoldt on [1, N].
  2. Exact Vaughan identity in ArithmeticFunction ℝ at U = V = floor(N^(1/4)).
  3. Geometric series bound via Jordan inequality and distance to nearest integer.
  4. Vinogradov linear-form bounds (constant amplitude and Type I harmonic amplitude).
  5. Elementary fourth-moment/divisor-squared sum bound ∑_{k<=K} τ(k)^2 <= K (1 + log K)^3.
  6. Type I (Abel summation + geometric series) and Type II (dyadic Cauchy-Schwarz) bounds
     yielding ‖S_bulk(n, α)‖ <= C * N^(15/16) * (1 + log N)^4 <= N^(61/64).
-/

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2

open Filter Asymptotics
open scoped BigOperators Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  unfold e
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

private lemma e_conj (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]

private lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

private def bulkPrimes (n : ℕ) : Finset ℕ :=
  (Finset.Icc (max 3 (Nat.sqrt (2 * n))) (2 * n - Nat.sqrt (2 * n))).filter Nat.Prime

private lemma bulkEnergy_eq_norm_sq (n : ℕ) (α : ℝ) :
    (∑ p ∈ bulkPrimes n, Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 +
    (∑ p ∈ bulkPrimes n, Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 =
      ‖∑ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)‖ ^ 2 := by
  set C : ℝ := ∑ p ∈ bulkPrimes n, Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)
  set S : ℝ := ∑ p ∈ bulkPrimes n, Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)
  have hshift : (C : ℂ) + (S : ℂ) * Complex.I =
      e (-(n : ℝ) * α) * ∑ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α) := by
    rw [Finset.mul_sum]
    have hsum : (C : ℂ) + (S : ℂ) * Complex.I =
        ∑ p ∈ bulkPrimes n,
          ((Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℝ) : ℂ) +
        (∑ p ∈ bulkPrimes n,
          ((Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℝ) : ℂ)) * Complex.I := by
      simp only [C, S, Complex.ofReal_sum]
    rw [hsum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have he : e (-(n : ℝ) * α) * e ((p : ℝ) * α) = e (((p : ℝ) - (n : ℝ)) * α) := by
      rw [← e_add]
      congr 1
      ring
    have heul : e (((p : ℝ) - (n : ℝ)) * α) =
        (Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℂ) +
        (Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℂ) * Complex.I := by
      unfold e
      have harg : 2 * Real.pi * Complex.I * ((((p : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) =
          (((2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    calc ((Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℝ) : ℂ) +
          ((Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℝ) : ℂ) * Complex.I
        = (Real.log (p : ℝ) : ℂ) *
            ((Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℂ) +
             (Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α) : ℂ) * Complex.I) := by
          push_cast; ring
      _ = (Real.log (p : ℝ) : ℂ) * e (((p : ℝ) - (n : ℝ)) * α) := by rw [heul]
      _ = (Real.log (p : ℝ) : ℂ) * (e (-(n : ℝ) * α) * e ((p : ℝ) * α)) := by rw [he]
      _ = e (-(n : ℝ) * α) * ((Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)) := by ring
  have hnorm_cs : ‖(C : ℂ) + (S : ℂ) * Complex.I‖ ^ 2 = C ^ 2 + S ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [← hnorm_cs, hshift, norm_mul, norm_e, one_mul]

/-! Section 1: Elementary harmonic, log, and divisor-squared bounds -/

private lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have ih' := ih hm
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
      have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hratio_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := div_pos hpos1 hpos2
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
        have hsub : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hpos2.ne']
          ring
        linarith
      linarith

private lemma nat_log_two_le_two_mul_log (N : ℕ) (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 N := by positivity
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) := Real.log_le_log hpos hpow_r
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma card_multiples_Icc_le (K m : ℕ) (hm : 1 ≤ m) :
    (((Finset.Icc 1 K).filter (fun k => m ∣ k)).card : ℝ) ≤ (K : ℝ) / (m : ℝ) := by
  have hinj : ∀ k ∈ (Finset.Icc 1 K).filter (fun k => m ∣ k),
      k / m ∈ Finset.Icc 1 (K / m) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    rcases hk with ⟨⟨hk1, hkK⟩, ⟨c, rfl⟩⟩
    have hc1 : 1 ≤ c := by
      by_contra h0
      have : c = 0 := by omega
      subst this; omega
    rw [Nat.mul_div_cancel_left c (by omega : 0 < m)]
    exact ⟨hc1, (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [mul_comm]; exact hkK)⟩
  have hcard : ((Finset.Icc 1 K).filter (fun k => m ∣ k)).card ≤ (Finset.Icc 1 (K / m)).card := by
    refine Finset.card_le_card_of_injOn (fun k => k / m) hinj ?_
    intro k1 hk1 k2 hk2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hk1 hk2
    have h1 : m * (k1 / m) = k1 := Nat.mul_div_cancel' hk1.2
    have h2 : m * (k2 / m) = k2 := Nat.mul_div_cancel' hk2.2
    rw [← h1, ← h2, heq]
  have hcard_nat : ((Finset.Icc 1 K).filter (fun k => m ∣ k)).card ≤ K / m := by
    simpa [Nat.card_Icc] using hcard
  have hmul : (((Finset.Icc 1 K).filter (fun k => m ∣ k)).card : ℝ) * (m : ℝ) ≤ (K : ℝ) := by
    have hnat : ((Finset.Icc 1 K).filter (fun k => m ∣ k)).card * m ≤ K :=
      le_trans (Nat.mul_le_mul_right m hcard_nat) (Nat.div_mul_le_self K m)
    exact_mod_cast hnat
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact (le_div_iff₀ hmpos).mpr hmul

private lemma sum_divisors_card_sq_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, ((k.divisors.card : ℝ) ^ 2) ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) ^ 3 := by
  set I := Finset.Icc 1 K
  have hstep1 : ∑ k ∈ I, ((k.divisors.card : ℝ) ^ 2) =
      ∑ d1 ∈ I, ∑ d2 ∈ I, (((I.filter (fun k => Nat.lcm d1 d2 ∣ k)).card : ℝ)) := by
    have hleft : ∀ k ∈ I, ((k.divisors.card : ℝ) ^ 2) =
        ∑ d1 ∈ I, ∑ d2 ∈ I, if Nat.lcm d1 d2 ∣ k then (1 : ℝ) else 0 := by
      intro k hk
      have hk0 : k ≠ 0 := by
        simp only [I, Finset.mem_Icc] at hk; omega
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have hsub : k.divisors ⊆ I := by
        intro d hd
        simp only [I, Finset.mem_Icc, Nat.mem_divisors] at hd ⊢
        exact ⟨Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hk0),
          le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd.1) hkK⟩
      calc ((k.divisors.card : ℝ) ^ 2)
          = (∑ _d1 ∈ k.divisors, (1 : ℝ)) * (∑ _d2 ∈ k.divisors, (1 : ℝ)) := by simp [sq]
        _ = ∑ d1 ∈ k.divisors, ∑ d2 ∈ k.divisors, (1 : ℝ) := by
            rw [Finset.sum_mul_sum]; simp
        _ = ∑ d1 ∈ I, ∑ d2 ∈ I, if d1 ∈ k.divisors ∧ d2 ∈ k.divisors then (1 : ℝ) else 0 := by
            have hfilt : I.filter (fun d => d ∈ k.divisors) = k.divisors :=
              Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
            calc ∑ d1 ∈ k.divisors, ∑ d2 ∈ k.divisors, (1 : ℝ)
                = ∑ d1 ∈ k.divisors, ∑ d2 ∈ I, if d2 ∈ k.divisors then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun d1 _ => ?_
                  rw [← Finset.sum_filter, hfilt]
              _ = ∑ d1 ∈ I, if d1 ∈ k.divisors then
                    (∑ d2 ∈ I, if d2 ∈ k.divisors then (1 : ℝ) else 0) else 0 := by
                  conv_lhs => rw [← hfilt]
                  rw [Finset.sum_filter]
                  simp only [hfilt]
              _ = ∑ d1 ∈ I, ∑ d2 ∈ I, if d1 ∈ k.divisors ∧ d2 ∈ k.divisors then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun d1 _ => ?_
                  by_cases h1 : d1 ∈ k.divisors <;> simp [h1]
        _ = ∑ d1 ∈ I, ∑ d2 ∈ I, if Nat.lcm d1 d2 ∣ k then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
            have hiff : (d1 ∈ k.divisors ∧ d2 ∈ k.divisors) ↔ Nat.lcm d1 d2 ∣ k := by
              simp only [Nat.mem_divisors, Nat.lcm_dvd_iff]
              tauto
            simp only [hiff]
    rw [Finset.sum_congr rfl hleft]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    simp [Finset.sum_boole]
  have hstep2 : ∑ d1 ∈ I, ∑ d2 ∈ I, (((I.filter (fun k => Nat.lcm d1 d2 ∣ k)).card : ℝ)) ≤
      ∑ d1 ∈ I, ∑ d2 ∈ I, (K : ℝ) / (Nat.lcm d1 d2 : ℝ) := by
    refine Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => ?_
    have hd1_pos : 0 < d1 := (Finset.mem_Icc.mp hd1).1
    have hd2_pos : 0 < d2 := (Finset.mem_Icc.mp hd2).1
    have hlcm_pos : 1 ≤ Nat.lcm d1 d2 := Nat.lcm_pos hd1_pos hd2_pos
    exact card_multiples_Icc_le K (Nat.lcm d1 d2) hlcm_pos
  have hstep3 : ∑ d1 ∈ I, ∑ d2 ∈ I, (K : ℝ) / (Nat.lcm d1 d2 : ℝ) ≤
      ∑ g ∈ I, ∑ u ∈ I, ∑ v ∈ I, (K : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)) := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    set f : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p => ((Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2), p.2 / Nat.gcd p.1 p.2)
    have hf_maps : ∀ p ∈ I ×ˢ I, f p ∈ (I ×ˢ I) ×ˢ I := by
      intro p hp
      simp only [Finset.mem_product, I, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨h1, h1K⟩, ⟨h2, h2K⟩⟩
      set g := Nat.gcd p.1 p.2
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left p.2 h1
      have hg1 : g ≤ p.1 := Nat.gcd_le_left p.2 h1
      have hg2 : g ≤ p.2 := Nat.gcd_le_right p.1 h2
      refine ⟨⟨⟨hg_pos, le_trans hg1 h1K⟩, ?_⟩, ?_⟩
      · exact ⟨Nat.div_pos hg1 hg_pos, le_trans (Nat.div_le_self p.1 g) h1K⟩
      · exact ⟨Nat.div_pos hg2 hg_pos, le_trans (Nat.div_le_self p.2 g) h2K⟩
    have hf_inj : Set.InjOn f ((I ×ˢ I : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      simp only [f, Prod.mk.injEq] at heq
      have h1a : Nat.gcd p1.1 p1.2 * (p1.1 / Nat.gcd p1.1 p1.2) = p1.1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left p1.1 p1.2)
      have h1b : Nat.gcd p1.1 p1.2 * (p1.2 / Nat.gcd p1.1 p1.2) = p1.2 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right p1.1 p1.2)
      have h2a : Nat.gcd p2.1 p2.2 * (p2.1 / Nat.gcd p2.1 p2.2) = p2.1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left p2.1 p2.2)
      have h2b : Nat.gcd p2.1 p2.2 * (p2.2 / Nat.gcd p2.1 p2.2) = p2.2 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right p2.1 p2.2)
      ext
      · rw [← h1a, ← h2a, heq.1.2, heq.1.1]
      · rw [← h1b, ← h2b, heq.2, heq.1.1]
    have hf_val : ∀ p ∈ I ×ˢ I,
        (K : ℝ) / (Nat.lcm p.1 p.2 : ℝ) =
        (K : ℝ) / (((f p).1.1 : ℝ) * ((f p).1.2 : ℝ) * ((f p).2 : ℝ)) := by
      intro p hp
      simp only [Finset.mem_product, I, Finset.mem_Icc] at hp
      set g := Nat.gcd p.1 p.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 hp.1.1
      have hgu : g * (p.1 / g) = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
      have hgv : g * (p.2 / g) = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
      have hgl : g * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
      have hlcm_eq : Nat.lcm p.1 p.2 = g * (p.1 / g) * (p.2 / g) := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc g * Nat.lcm p.1 p.2 = p.1 * p.2 := hgl
          _ = (g * (p.1 / g)) * (g * (p.2 / g)) := by rw [hgu, hgv]
          _ = g * (g * (p.1 / g) * (p.2 / g)) := by ring
      congr 1
      simp only [f]
      exact_mod_cast hlcm_eq
    calc ∑ p ∈ I ×ˢ I, (K : ℝ) / (Nat.lcm p.1 p.2 : ℝ)
        = ∑ p ∈ I ×ˢ I, (K : ℝ) / (((f p).1.1 : ℝ) * ((f p).1.2 : ℝ) * ((f p).2 : ℝ)) :=
          Finset.sum_congr rfl hf_val
      _ = ∑ q ∈ (I ×ˢ I).image f, (K : ℝ) / ((q.1.1 : ℝ) * (q.1.2 : ℝ) * (q.2 : ℝ)) :=
          (Finset.sum_image (f := fun q : (ℕ × ℕ) × ℕ => (K : ℝ) / ((q.1.1 : ℝ) * (q.1.2 : ℝ) * (q.2 : ℝ)))
            (g := f) (fun x hx y hy hxy => hf_inj hx hy hxy)).symm
      _ ≤ ∑ q ∈ (I ×ˢ I) ×ˢ I, (K : ℝ) / ((q.1.1 : ℝ) * (q.1.2 : ℝ) * (q.2 : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          exact hf_maps p hp
  have hstep4 : ∑ g ∈ I, ∑ u ∈ I, ∑ v ∈ I, (K : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)) =
      (K : ℝ) * (∑ m ∈ I, (1 : ℝ) / (m : ℝ)) ^ 3 := by
    have hterm : ∀ g ∈ I, ∀ u ∈ I, ∀ v ∈ I,
        (K : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)) =
        (K : ℝ) * (((1 : ℝ) / (g : ℝ)) * (((1 : ℝ) / (u : ℝ)) * ((1 : ℝ) / (v : ℝ)))) := by
      intro g _ u _ v _; ring
    calc ∑ g ∈ I, ∑ u ∈ I, ∑ v ∈ I, (K : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ))
        = ∑ g ∈ I, ∑ u ∈ I, ∑ v ∈ I,
            (K : ℝ) * (((1 : ℝ) / (g : ℝ)) * (((1 : ℝ) / (u : ℝ)) * ((1 : ℝ) / (v : ℝ)))) :=
          Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hterm g hg u hu v hv
      _ = (K : ℝ) * ∑ g ∈ I, ((1 : ℝ) / (g : ℝ)) * ∑ u ∈ I, ((1 : ℝ) / (u : ℝ)) * ∑ v ∈ I, ((1 : ℝ) / (v : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      _ = (K : ℝ) * (∑ m ∈ I, (1 : ℝ) / (m : ℝ)) ^ 3 := by
          simp only [← Finset.sum_mul, pow_succ, pow_zero, one_mul]
          ring
  have hH : ∑ m ∈ I, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (K : ℝ) := harmonic_le_one_add_log K hK
  have hH_nn : 0 ≤ ∑ m ∈ I, (1 : ℝ) / (m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hH3 : (∑ m ∈ I, (1 : ℝ) / (m : ℝ)) ^ 3 ≤ (1 + Real.log (K : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hH_nn hH 3
  calc ∑ k ∈ I, ((k.divisors.card : ℝ) ^ 2)
      = ∑ d1 ∈ I, ∑ d2 ∈ I, (((I.filter (fun k => Nat.lcm d1 d2 ∣ k)).card : ℝ)) := hstep1
    _ ≤ ∑ d1 ∈ I, ∑ d2 ∈ I, (K : ℝ) / (Nat.lcm d1 d2 : ℝ) := hstep2
    _ ≤ ∑ g ∈ I, ∑ u ∈ I, ∑ v ∈ I, (K : ℝ) / ((g : ℝ) * (u : ℝ) * (v : ℝ)) := hstep3
    _ = (K : ℝ) * (∑ m ∈ I, (1 : ℝ) / (m : ℝ)) ^ 3 := hstep4
    _ ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left hH3 (Nat.cast_nonneg _)

/-! Section 2: Distance to nearest integer and geometric series bound -/

private noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

private lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

private lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

private lemma distToInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distToInt x ≤ |x - (k : ℝ)| := by
  unfold distToInt
  by_cases h : k = round x
  · rw [h]
  · have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have hdiff_z : (1 : ℤ) ≤ |k - round x| := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hdiff_r : (1 : ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by exact_mod_cast hdiff_z
    have htri : |(k : ℝ) - (round x : ℝ)| ≤ |x - (k : ℝ)| + |x - (round x : ℝ)| := by
      have heq : (k : ℝ) - (round x : ℝ) = -(x - (k : ℝ)) + (x - (round x : ℝ)) := by ring
      rw [heq]
      calc |-(x - (k : ℝ)) + (x - (round x : ℝ))|
          ≤ |-(x - (k : ℝ))| + |x - (round x : ℝ)| := abs_add_le _ _
        _ = |x - (k : ℝ)| + |x - (round x : ℝ)| := by rw [abs_neg]
    linarith

private lemma distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub_int (-x) (-round x)
    have heq : |-x - ((-round x : ℤ) : ℝ)| = distToInt x := by
      unfold distToInt; push_cast
      rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]
    exact heq ▸ h
  · have h := distToInt_le_abs_sub_int x (-round (-x))
    have heq : |x - ((-round (-x) : ℤ) : ℝ)| = distToInt (-x) := by
      unfold distToInt; push_cast
      rw [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg]
    exact heq ▸ h

private lemma distToInt_add_int (x : ℝ) (k : ℤ) : distToInt (x + (k : ℝ)) = distToInt x := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub_int (x + (k : ℝ)) (round x + k)
    have heq : |(x + (k : ℝ)) - ((round x + k : ℤ) : ℝ)| = distToInt x := by
      unfold distToInt; push_cast; congr 1; ring
    exact heq ▸ h
  · have h := distToInt_le_abs_sub_int x (round (x + (k : ℝ)) - k)
    have heq : |x - ((round (x + (k : ℝ)) - k : ℤ) : ℝ)| = distToInt (x + (k : ℝ)) := by
      unfold distToInt; push_cast; congr 1; ring
    exact heq ▸ h

private lemma distToInt_sub_le (x y : ℝ) : distToInt x - |x - y| ≤ distToInt y := by
  have h : distToInt x ≤ |x - (round y : ℝ)| := distToInt_le_abs_sub_int x (round y)
  have htri : |x - (round y : ℝ)| ≤ |x - y| + |y - (round y : ℝ)| := by
    have : x - (round y : ℝ) = (x - y) + (y - (round y : ℝ)) := by ring
    rw [this]
    exact abs_add_le _ _
  unfold distToInt at h htri ⊢
  linarith

private lemma distToInt_div_nat (m q : ℕ) (hq : 1 ≤ q) (hm : m < q) :
    distToInt ((m : ℝ) / (q : ℝ)) = min ((m : ℝ) / (q : ℝ)) (((q - m : ℕ) : ℝ) / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) / (q : ℝ) := by positivity
  have hm_lt1 : (m : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).mpr (by exact_mod_cast hm)
  have hcomp : ((q - m : ℕ) : ℝ) / (q : ℝ) = 1 - (m : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hm)]
    field_simp [hqpos.ne']
  apply le_antisymm
  · refine le_min ?_ ?_
    · have h0 := distToInt_le_abs_sub_int ((m : ℝ) / (q : ℝ)) 0
      simpa [abs_of_nonneg hm_nn] using h0
    · have h1 := distToInt_le_abs_sub_int ((m : ℝ) / (q : ℝ)) 1
      rw [hcomp]
      have hneg : (m : ℝ) / (q : ℝ) - 1 ≤ 0 := by linarith
      simpa [abs_of_nonpos hneg] using h1
  · set k : ℤ := round ((m : ℝ) / (q : ℝ))
    have hk_le : |(m : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hk_bounds : k = 0 ∨ k = 1 := by
      have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [(abs_sub_le_iff.mp hk_le).1]
      have h2 : (k : ℝ) < 2 := by linarith [(abs_sub_le_iff.mp hk_le).2]
      have h1z : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2z : k < 2 := by exact_mod_cast h2
      omega
    change min ((m : ℝ) / (q : ℝ)) (((q - m : ℕ) : ℝ) / (q : ℝ)) ≤ |(m : ℝ) / (q : ℝ) - (k : ℝ)|
    rcases hk_bounds with hk0 | hk1
    · rw [hk0]; simp [abs_of_nonneg hm_nn]
    · rw [hk1, hcomp]
      have hneg : (m : ℝ) / (q : ℝ) - 1 ≤ 0 := by linarith
      simp [abs_of_nonpos hneg]

private noncomputable def linBound (M : ℝ) (θ : ℝ) : ℝ :=
  if distToInt θ = 0 then M else min M (1 / (2 * distToInt θ))

private lemma linBound_nonneg {M : ℝ} (hM : 0 ≤ M) (θ : ℝ) : 0 ≤ linBound M θ := by
  unfold linBound
  split_ifs
  · exact hM
  · exact le_min hM (by have := distToInt_nonneg θ; positivity)

private lemma linBound_le_left (M : ℝ) (θ : ℝ) : linBound M θ ≤ M := by
  unfold linBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma linBound_mono_left {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (θ : ℝ) :
    linBound M₁ θ ≤ linBound M₂ θ := by
  unfold linBound
  split_ifs
  · exact hM
  · exact min_le_min_right _ hM

private lemma linBound_le_inv {M c : ℝ} (hc : 0 < c) {θ : ℝ} (hθ : c ≤ distToInt θ) :
    linBound M θ ≤ 1 / (2 * c) := by
  unfold linBound
  have hne : distToInt θ ≠ 0 := ne_of_gt (lt_of_lt_of_le hc hθ)
  rw [if_neg hne]
  refine le_trans (min_le_right _ _) ?_
  rw [one_div_le_one_div (by linarith) (by linarith)]
  linarith

private lemma linBound_neg (M θ : ℝ) : linBound M (-θ) = linBound M θ := by
  unfold linBound
  rw [distToInt_neg]

private lemma norm_e_sub_one_ge (θ : ℝ) : 4 * distToInt θ ≤ ‖e θ - 1‖ := by
  have hnorm : ‖e θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
    have hfac : e θ - 1 = e (θ / 2) * (e (θ / 2) - e (-(θ / 2))) := by
      rw [mul_sub, ← e_add, ← e_add]
      have h1 : θ / 2 + θ / 2 = θ := by ring
      have h2 : θ / 2 + -(θ / 2) = 0 := by ring
      rw [h1, h2]
      have he0 : e 0 = 1 := by unfold e; simp
      rw [he0]
    have hsin : e (θ / 2) - e (-(θ / 2)) = 2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) := by
      unfold e
      have h1 : 2 * Real.pi * Complex.I * ((θ / 2 : ℝ) : ℂ) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : 2 * Real.pi * Complex.I * ((-(θ / 2) : ℝ) : ℂ) = ((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
      simp [Complex.ofReal_sin]
      ring
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by
      rw [← Complex.ofReal_ofNat, Complex.norm_real]
      norm_num
    rw [hfac, hsin, norm_mul, norm_e, one_mul, norm_mul, norm_mul, hnorm2,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  set t : ℝ := θ - (round θ : ℝ)
  have hsin_eq : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * t)| := by
    have hθ : Real.pi * θ = Real.pi * t + (round θ : ℤ) * Real.pi := by
      simp only [t]; ring
    rw [hθ]
    have hshift : Real.sin (Real.pi * t + (round θ : ℤ) * Real.pi) =
        (-1 : ℝ) ^ (round θ) * Real.sin (Real.pi * t) := by
      have harg : Real.pi * t + ((round θ : ℤ) : ℝ) * Real.pi =
          Real.pi * t - ((-(round θ) : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [harg, Real.sin_sub_int_mul_pi, zpow_neg]
      have hz : ((-1 : ℝ) ^ (round θ))⁻¹ = (-1 : ℝ) ^ (round θ) := by
        rcases Int.even_or_odd (round θ) with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, inv_one]
        · rw [hk, zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
            one_zpow, one_mul, zpow_one, inv_neg, inv_one]
      rw [hz]
    rw [hshift, abs_mul]
    have habs1 : |(-1 : ℝ) ^ (round θ)| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [habs1, one_mul]
  rw [hsin_eq]
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round θ
  have hpit_le : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_abs_le_abs_sin hpit_le
  rw [abs_mul, abs_of_pos Real.pi_pos] at hjordan
  have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
    field_simp [Real.pi_ne_zero]
  rw [hsimp] at hjordan
  unfold distToInt
  linarith

private lemma norm_geom_sum_Icc_le (a b : ℕ) (θ : ℝ) :
    ‖∑ k ∈ Finset.Icc a b, e ((k : ℝ) * θ)‖ ≤ linBound ((b + 1 - a : ℕ) : ℝ) θ := by
  have htriv : ‖∑ k ∈ Finset.Icc a b, e ((k : ℝ) * θ)‖ ≤ ((b + 1 - a : ℕ) : ℝ) := by
    calc ‖∑ k ∈ Finset.Icc a b, e ((k : ℝ) * θ)‖
        ≤ ∑ k ∈ Finset.Icc a b, ‖e ((k : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _k ∈ Finset.Icc a b, (1 : ℝ) := Finset.sum_congr rfl fun k _ => norm_e _
      _ = ((Finset.Icc a b).card : ℝ) := by simp
      _ = ((b + 1 - a : ℕ) : ℝ) := by rw [Nat.card_Icc]
  unfold linBound
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    by_cases hab : b < a
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty_of_lt hab
      rw [hemp, Finset.sum_empty, norm_zero]
      have := distToInt_nonneg θ
      positivity
    · have hab' : a ≤ b := not_lt.mp hab
      have hdist_pos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h0)
      have hden_ge : 4 * distToInt θ ≤ ‖e θ - 1‖ := norm_e_sub_one_ge θ
      have hden_pos : 0 < ‖e θ - 1‖ := by linarith
      have htel : (e θ - 1) * (∑ k ∈ Finset.Icc a b, e ((k : ℝ) * θ)) =
          e (((b + 1 : ℕ) : ℝ) * θ) - e ((a : ℝ) * θ) := by
        rw [Finset.mul_sum]
        have hstep : ∀ k : ℕ, (e θ - 1) * e ((k : ℝ) * θ) =
            e (((k + 1 : ℕ) : ℝ) * θ) - e ((k : ℝ) * θ) := by
          intro k
          rw [sub_mul, one_mul, ← e_add]
          congr 2
          push_cast
          ring
        rw [Finset.sum_congr rfl fun k _ => hstep k]
        clear hstep htriv hden_ge hden_pos hdist_pos h0 hab
        induction b, hab' using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega : a ≤ m + 1), ih]
          ring
      have hnum_le : ‖e (((b + 1 : ℕ) : ℝ) * θ) - e ((a : ℝ) * θ)‖ ≤ 2 := by
        calc ‖e (((b + 1 : ℕ) : ℝ) * θ) - e ((a : ℝ) * θ)‖
            ≤ ‖e (((b + 1 : ℕ) : ℝ) * θ)‖ + ‖e ((a : ℝ) * θ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_e, norm_e]
          _ = 2 := by norm_num
      have hmul_le : ‖e θ - 1‖ * ‖∑ k ∈ Finset.Icc a b, e ((k : ℝ) * θ)‖ ≤ 2 := by
        rw [← norm_mul, htel]
        exact hnum_le
      have hdiv_le : ‖∑ k ∈ Finset.Icc a b, e ((k : ℝ) * θ)‖ ≤ 2 / ‖e θ - 1‖ :=
        (le_div_iff₀' hden_pos).mpr hmul_le
      calc ‖∑ k ∈ Finset.Icc a b, e ((k : ℝ) * θ)‖
          ≤ 2 / ‖e θ - 1‖ := hdiv_le
        _ ≤ 2 / (4 * distToInt θ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
        _ = 1 / (2 * distToInt θ) := by ring

/-! Section 3: Vinogradov linear-form bounds -/

private lemma coprime_mod_inj (a q : ℕ) (hcop : Nat.Coprime a q) (s0 : ℤ) :
    Set.InjOn (fun r : ℕ => ((s0 + (r : ℤ) * (a : ℤ)) % (q : ℤ)).toNat) (Finset.range q : Set ℕ) := by
  intro r1 hr1 r2 hr2 heq
  simp only [Finset.mem_coe, Finset.mem_range] at hr1 hr2
  have hqpos : (0 : ℤ) < (q : ℤ) := by omega
  have hmod1_nn : 0 ≤ (s0 + (r1 : ℤ) * (a : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqpos.ne'
  have hmod2_nn : 0 ≤ (s0 + (r2 : ℤ) * (a : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqpos.ne'
  have hmod_eq : (s0 + (r1 : ℤ) * (a : ℤ)) % (q : ℤ) = (s0 + (r2 : ℤ) * (a : ℤ)) % (q : ℤ) := by
    dsimp only at heq
    have h1 := Int.toNat_of_nonneg hmod1_nn
    have h2 := Int.toNat_of_nonneg hmod2_nn
    omega
  have hdvd_z : (q : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) * (a : ℤ) := by
    have hd : (q : ℤ) ∣ (s0 + (r1 : ℤ) * (a : ℤ)) - (s0 + (r2 : ℤ) * (a : ℤ)) := by
      have ha1 := ((Int.ediv_emod_unique'' (a := s0 + (r1 : ℤ) * (a : ℤ)) (b := (q : ℤ))
        hqpos.ne').mp ⟨rfl, rfl⟩).1
      have ha2 := ((Int.ediv_emod_unique'' (a := s0 + (r2 : ℤ) * (a : ℤ)) (b := (q : ℤ))
        hqpos.ne').mp ⟨rfl, rfl⟩).1
      exact ⟨(s0 + (r1 : ℤ) * (a : ℤ)) / (q : ℤ) - (s0 + (r2 : ℤ) * (a : ℤ)) / (q : ℤ), by linarith⟩
    convert hd using 1
    ring
  have hcop_z : IsCoprime (q : ℤ) (a : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop.symm)
  have hdvd_diff : (q : ℤ) ∣ (r1 : ℤ) - (r2 : ℤ) := hcop_z.dvd_of_dvd_mul_right hdvd_z
  rcases hdvd_diff with ⟨t, ht⟩
  have ht0 : t = 0 := by nlinarith
  subst ht0
  omega

private lemma sum_linBound_block (h0 q a : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    {α : ℝ} (hdist : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) {A : ℝ} (hA : 0 ≤ A) :
    ∑ r ∈ Finset.range q, linBound A (((h0 + r : ℕ) : ℝ) * α) ≤
      3 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  set c0 : ℝ := (h0 : ℝ) * α
  set s0 : ℤ := round ((q : ℝ) * c0)
  set f : ℕ → ℕ := fun r => ((s0 + (r : ℤ) * (a : ℤ)) % (q : ℤ)).toNat
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqpos_z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hf_maps : ∀ r ∈ Finset.range q, f r ∈ Finset.range q := by
    intro r _
    simp only [Finset.mem_range, f]
    have hlt := Int.emod_lt_of_pos (s0 + (r : ℤ) * (a : ℤ)) hqpos_z
    omega
  have hf_inj : Set.InjOn f (Finset.range q : Set ℕ) := coprime_mod_inj a q hcop s0
  have hterm : ∀ r ∈ Finset.range q,
      linBound A (((h0 + r : ℕ) : ℝ) * α) ≤
        if f r = 0 ∨ f r = 1 ∨ f r = q - 1 then A
        else if f r ≤ q / 2 then (q : ℝ) / ((f r - 1 : ℕ) : ℝ)
        else (q : ℝ) / ((q - f r - 1 : ℕ) : ℝ) := by
    intro r hr
    have hr_lt : r < q := Finset.mem_range.mp hr
    have hfr_lt : f r < q := Finset.mem_range.mp (hf_maps r hr)
    split_ifs with hbad hlow
    · exact linBound_le_left A _
    · push Not at hbad
      have hm2 : 2 ≤ f r := by omega
      have hnear : |((h0 + r : ℕ) : ℝ) * α - ((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ)| ≤
          3 / (2 * (q : ℝ)) := by
        have hdecomp : ((h0 + r : ℕ) : ℝ) * α - ((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ) =
            (c0 - (s0 : ℝ) / (q : ℝ)) + (r : ℝ) * β := by
          simp only [c0, β]
          push_cast
          field_simp [hqpos.ne']
          ring
        rw [hdecomp]
        have h1 : |c0 - (s0 : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
          have hround : |(q : ℝ) * c0 - (s0 : ℝ)| ≤ 1 / 2 := abs_sub_round _
          have hrew : c0 - (s0 : ℝ) / (q : ℝ) = ((q : ℝ) * c0 - (s0 : ℝ)) / (q : ℝ) := by
            field_simp [hqpos.ne']
          rw [hrew, abs_div, abs_of_pos hqpos]
          calc |(q : ℝ) * c0 - (s0 : ℝ)| / (q : ℝ) ≤ (1 / 2) / (q : ℝ) :=
                div_le_div_of_nonneg_right hround (le_of_lt hqpos)
            _ = 1 / (2 * (q : ℝ)) := by ring
        have h2 : |(r : ℝ) * β| ≤ 1 / (q : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hr_r : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hr_lt
          calc (r : ℝ) * |β| ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) :=
                mul_le_mul hr_r hdist (abs_nonneg _) (le_of_lt hqpos)
            _ = 1 / (q : ℝ) := by field_simp [hqpos.ne']
        calc |(c0 - (s0 : ℝ) / (q : ℝ)) + (r : ℝ) * β|
            ≤ |c0 - (s0 : ℝ) / (q : ℝ)| + |(r : ℝ) * β| := abs_add_le _ _
          _ ≤ 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) := by linarith
          _ = 3 / (2 * (q : ℝ)) := by ring
      have hdist_rat : distToInt (((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
          ((f r : ℝ) / (q : ℝ)) := by
        set k_div : ℤ := (s0 + (r : ℤ) * (a : ℤ)) / (q : ℤ)
        have hdivmod : (s0 + (r : ℤ) * (a : ℤ)) = (q : ℤ) * k_div + ((f r : ℕ) : ℤ) := by
          have hnn : 0 ≤ (s0 + (r : ℤ) * (a : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqpos_z.ne'
          have hto : ((f r : ℕ) : ℤ) = (s0 + (r : ℤ) * (a : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg hnn
          have hraw := ((Int.ediv_emod_unique'' (a := s0 + (r : ℤ) * (a : ℤ)) (b := (q : ℤ))
            hqpos_z.ne').mp ⟨rfl, rfl⟩).1
          linarith
        have hshift : (((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
            (f r : ℝ) / (q : ℝ) + (k_div : ℝ) := by
          have hcast : ((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) = (q : ℝ) * (k_div : ℝ) + (f r : ℝ) := by
            exact_mod_cast hdivmod
          rw [hcast]
          field_simp [hqpos.ne']
          ring
        rw [hshift, distToInt_add_int, distToInt_div_nat (f r) q hq hfr_lt]
        have hle_comp : (f r : ℝ) / (q : ℝ) ≤ ((q - f r : ℕ) : ℝ) / (q : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hqpos)
          exact_mod_cast (by omega : f r ≤ q - f r)
        exact min_eq_left hle_comp
      have hdist_ge : ((f r - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ distToInt (((h0 + r : ℕ) : ℝ) * α) := by
        have htri := distToInt_sub_le (((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ))
          (((h0 + r : ℕ) : ℝ) * α)
        rw [abs_sub_comm, hdist_rat] at htri
        have hm_sub : ((f r - 1 : ℕ) : ℝ) = (f r : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ f r)
        have h2m : (f r : ℝ) - 1 ≤ 2 * (f r : ℝ) - 3 := by
          have : (2 : ℝ) ≤ (f r : ℝ) := by exact_mod_cast hm2
          linarith
        have halg : ((f r - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ (f r : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
          rw [hm_sub]
          have : (f r : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) = (2 * (f r : ℝ) - 3) / (2 * (q : ℝ)) := by ring
          rw [this]
          exact div_le_div_of_nonneg_right h2m (by positivity)
        linarith
      have hc_pos : (0 : ℝ) < ((f r - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) := by
        have : (0 : ℝ) < ((f r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < f r - 1)
        positivity
      calc linBound A (((h0 + r : ℕ) : ℝ) * α)
          ≤ 1 / (2 * (((f r - 1 : ℕ) : ℝ) / (2 * (q : ℝ)))) := linBound_le_inv hc_pos hdist_ge
        _ = (q : ℝ) / ((f r - 1 : ℕ) : ℝ) := by field_simp [hqpos.ne']
    · push Not at hbad hlow
      have hqm2 : 2 ≤ q - f r := by omega
      have hnear : |((h0 + r : ℕ) : ℝ) * α - ((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ)| ≤
          3 / (2 * (q : ℝ)) := by
        have hdecomp : ((h0 + r : ℕ) : ℝ) * α - ((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ) =
            (c0 - (s0 : ℝ) / (q : ℝ)) + (r : ℝ) * β := by
          simp only [c0, β]; push_cast; field_simp [hqpos.ne']; ring
        rw [hdecomp]
        have h1 : |c0 - (s0 : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
          have hround : |(q : ℝ) * c0 - (s0 : ℝ)| ≤ 1 / 2 := abs_sub_round _
          have hrew : c0 - (s0 : ℝ) / (q : ℝ) = ((q : ℝ) * c0 - (s0 : ℝ)) / (q : ℝ) := by
            field_simp [hqpos.ne']
          rw [hrew, abs_div, abs_of_pos hqpos]
          calc |(q : ℝ) * c0 - (s0 : ℝ)| / (q : ℝ) ≤ (1 / 2) / (q : ℝ) :=
                div_le_div_of_nonneg_right hround (le_of_lt hqpos)
            _ = 1 / (2 * (q : ℝ)) := by ring
        have h2 : |(r : ℝ) * β| ≤ 1 / (q : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hr_r : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hr_lt
          calc (r : ℝ) * |β| ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) :=
                mul_le_mul hr_r hdist (abs_nonneg _) (le_of_lt hqpos)
            _ = 1 / (q : ℝ) := by field_simp [hqpos.ne']
        calc |(c0 - (s0 : ℝ) / (q : ℝ)) + (r : ℝ) * β|
            ≤ |c0 - (s0 : ℝ) / (q : ℝ)| + |(r : ℝ) * β| := abs_add_le _ _
          _ ≤ 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) := by linarith
          _ = 3 / (2 * (q : ℝ)) := by ring
      have hdist_rat : distToInt (((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
          (((q - f r : ℕ) : ℝ) / (q : ℝ)) := by
        set k_div : ℤ := (s0 + (r : ℤ) * (a : ℤ)) / (q : ℤ)
        have hdivmod : (s0 + (r : ℤ) * (a : ℤ)) = (q : ℤ) * k_div + ((f r : ℕ) : ℤ) := by
          have hnn : 0 ≤ (s0 + (r : ℤ) * (a : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqpos_z.ne'
          have hto : ((f r : ℕ) : ℤ) = (s0 + (r : ℤ) * (a : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg hnn
          have hraw := ((Int.ediv_emod_unique'' (a := s0 + (r : ℤ) * (a : ℤ)) (b := (q : ℤ))
            hqpos_z.ne').mp ⟨rfl, rfl⟩).1
          linarith
        have hshift : (((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
            (f r : ℝ) / (q : ℝ) + (k_div : ℝ) := by
          have hcast : ((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) = (q : ℝ) * (k_div : ℝ) + (f r : ℝ) := by
            exact_mod_cast hdivmod
          rw [hcast]; field_simp [hqpos.ne']; ring
        rw [hshift, distToInt_add_int, distToInt_div_nat (f r) q hq hfr_lt]
        have hle_comp : ((q - f r : ℕ) : ℝ) / (q : ℝ) ≤ (f r : ℝ) / (q : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hqpos)
          exact_mod_cast (by omega : q - f r ≤ f r)
        exact min_eq_right hle_comp
      have hdist_ge : ((q - f r - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ distToInt (((h0 + r : ℕ) : ℝ) * α) := by
        have htri := distToInt_sub_le (((s0 + (r : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ))
          (((h0 + r : ℕ) : ℝ) * α)
        rw [abs_sub_comm, hdist_rat] at htri
        have hm_sub : ((q - f r - 1 : ℕ) : ℝ) = ((q - f r : ℕ) : ℝ) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ q - f r)
        have h2m : ((q - f r : ℕ) : ℝ) - 1 ≤ 2 * ((q - f r : ℕ) : ℝ) - 3 := by
          have : (2 : ℝ) ≤ ((q - f r : ℕ) : ℝ) := by exact_mod_cast hqm2
          linarith
        have halg : ((q - f r - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) ≤
            ((q - f r : ℕ) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
          rw [hm_sub]
          have : ((q - f r : ℕ) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) =
              (2 * ((q - f r : ℕ) : ℝ) - 3) / (2 * (q : ℝ)) := by ring
          rw [this]
          exact div_le_div_of_nonneg_right h2m (by positivity)
        linarith
      have hc_pos : (0 : ℝ) < ((q - f r - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) := by
        have : (0 : ℝ) < ((q - f r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - f r - 1)
        positivity
      calc linBound A (((h0 + r : ℕ) : ℝ) * α)
          ≤ 1 / (2 * (((q - f r - 1 : ℕ) : ℝ) / (2 * (q : ℝ)))) := linBound_le_inv hc_pos hdist_ge
        _ = (q : ℝ) / ((q - f r - 1 : ℕ) : ℝ) := by field_simp [hqpos.ne']
  set g : ℕ → ℝ := fun m =>
    if m = 0 ∨ m = 1 ∨ m = q - 1 then A
    else if m ≤ q / 2 then (q : ℝ) / ((m - 1 : ℕ) : ℝ)
    else (q : ℝ) / ((q - m - 1 : ℕ) : ℝ)
  have hsum_img : ∑ r ∈ Finset.range q, g (f r) ≤ ∑ m ∈ Finset.range q, g m := by
    rw [← Finset.sum_image (fun x hx y hy hxy => hf_inj hx hy hxy)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => ?_)
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
      exact hf_maps r hr
    · simp only [g]; split_ifs <;> positivity
  have hsum_g : ∑ m ∈ Finset.range q, g m ≤ 3 * A + 2 * (q : ℝ) * (∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ)) := by
    set Sbad := (Finset.range q).filter (fun m => m = 0 ∨ m = 1 ∨ m = q - 1)
    set Slow := (Finset.range q).filter (fun m => ¬(m = 0 ∨ m = 1 ∨ m = q - 1) ∧ m ≤ q / 2)
    set Shigh := (Finset.range q).filter (fun m => ¬(m = 0 ∨ m = 1 ∨ m = q - 1) ∧ ¬(m ≤ q / 2))
    have hsplit : ∑ m ∈ Finset.range q, g m =
        (∑ m ∈ Sbad, g m) + (∑ m ∈ Slow, g m) + (∑ m ∈ Shigh, g m) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range q)
        (fun m => m = 0 ∨ m = 1 ∨ m = q - 1) g).symm
      have h2 := (Finset.sum_filter_add_sum_filter_not
        ((Finset.range q).filter (fun m => ¬(m = 0 ∨ m = 1 ∨ m = q - 1)))
        (fun m => m ≤ q / 2) g).symm
      rw [Finset.filter_filter, Finset.filter_filter] at h2
      linarith
    have hbad_le : ∑ m ∈ Sbad, g m ≤ 3 * A := by
      have hval : ∀ m ∈ Sbad, g m = A := fun m hm => if_pos (Finset.mem_filter.mp hm).2
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      have hsub : Sbad ⊆ {0, 1, q - 1} := by
        intro m hm
        have := (Finset.mem_filter.mp hm).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hcard : Sbad.card ≤ 3 :=
        le_trans (Finset.card_le_card hsub) (by
          calc ({0, 1, q - 1} : Finset ℕ).card ≤ ({1, q - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({q - 1} : Finset ℕ).card + 1 + 1 := by linarith [Finset.card_insert_le 1 {q - 1}]
            _ = 3 := by simp)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hA
    have hlow_le : ∑ m ∈ Slow, g m ≤ (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      have hval : ∀ m ∈ Slow, g m = (q : ℝ) * ((1 : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
        intro m hm
        rcases (Finset.mem_filter.mp hm).2 with ⟨hnb, hle⟩
        simp only [g, hnb, ↓reduceIte, hle]
        ring
      rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hinj : Set.InjOn (fun m : ℕ => m - 1) (Slow : Set ℕ) := by
        intro m1 hm1 m2 hm2 heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hm1).2.1
        have h2 := (Finset.mem_filter.mp hm2).2.1
        omega
      rw [← Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) (g := fun m : ℕ => m - 1)
        (fun x hx y hy hxy => hinj hx hy hxy)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
      have hm1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      have hm2 := (Finset.mem_filter.mp hm).2.1
      simp only [Finset.mem_Icc]
      omega
    have hhigh_le : ∑ m ∈ Shigh, g m ≤ (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      have hval : ∀ m ∈ Shigh, g m = (q : ℝ) * ((1 : ℝ) / ((q - m - 1 : ℕ) : ℝ)) := by
        intro m hm
        rcases (Finset.mem_filter.mp hm).2 with ⟨hnb, hgt⟩
        simp only [g, hnb, ↓reduceIte, hgt]
        ring
      rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hinj : Set.InjOn (fun m : ℕ => q - m - 1) (Shigh : Set ℕ) := by
        intro m1 hm1 m2 hm2 heq
        dsimp only at heq
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm1).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hm2).1
        have hb1 := (Finset.mem_filter.mp hm1).2.1
        have hb2 := (Finset.mem_filter.mp hm2).2.1
        omega
      rw [← Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) (g := fun m : ℕ => q - m - 1)
        (fun x hx y hy hxy => hinj hx hy hxy)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
      have hm1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      have hm2 := (Finset.mem_filter.mp hm).2.1
      simp only [Finset.mem_Icc]
      omega
    linarith
  have hH := harmonic_le_one_add_log q hq
  calc ∑ r ∈ Finset.range q, linBound A (((h0 + r : ℕ) : ℝ) * α)
      ≤ ∑ r ∈ Finset.range q, g (f r) := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.range q, g m := hsum_img
    _ ≤ 3 * A + 2 * (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := hsum_g
    _ ≤ 3 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by nlinarith

private lemma sum_linBound_const (K q a : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    {α : ℝ} (hdist : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) {A : ℝ} (hA : 0 ≤ A) :
    ∑ h ∈ Finset.Icc 1 K, linBound A ((h : ℝ) * α) ≤
      (((K / q : ℕ) : ℝ) + 1) * (3 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hsub : Finset.Icc 1 K ⊆
      (Finset.range (K / q + 1)).biUnion (fun b => (Finset.range q).image (fun r => b * q + 1 + r)) := by
    intro h hh
    simp only [Finset.mem_Icc] at hh
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨(h - 1) / q, ?_, (h - 1) % q, Nat.mod_lt _ (by omega), ?_⟩
    · have : (h - 1) / q ≤ K / q := Nat.div_le_div_right (by omega)
      omega
    · have hdiv := Nat.div_add_mod (h - 1) q
      rw [mul_comm]
      omega
  have hdisj : (Finset.range (K / q + 1) : Set ℕ).PairwiseDisjoint
      (fun b => (Finset.range q).image (fun r => b * q + 1 + r)) := by
    intro b1 _ b2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨r1, hr1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨r2, hr2, heq⟩
    rw [Finset.mem_range] at hr1 hr2
    have : b1 = b2 := by nlinarith
    exact hne this
  calc ∑ h ∈ Finset.Icc 1 K, linBound A ((h : ℝ) * α)
      ≤ ∑ h ∈ (Finset.range (K / q + 1)).biUnion (fun b => (Finset.range q).image (fun r => b * q + 1 + r)),
          linBound A ((h : ℝ) * α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => linBound_nonneg hA _)
    _ = ∑ b ∈ Finset.range (K / q + 1),
          ∑ h ∈ (Finset.range q).image (fun r => b * q + 1 + r), linBound A ((h : ℝ) * α) :=
        Finset.sum_biUnion hdisj
    _ = ∑ b ∈ Finset.range (K / q + 1),
          ∑ r ∈ Finset.range q, linBound A (((b * q + 1 + r : ℕ) : ℝ) * α) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_image]
        intro x _ y _ hxy; dsimp only at hxy; omega
    _ ≤ ∑ _b ∈ Finset.range (K / q + 1), (3 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        Finset.sum_le_sum fun b _ => sum_linBound_block (b * q + 1) q a hq hcop hdist hA
    _ = (((K / q : ℕ) : ℝ) + 1) * (3 * A + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

private lemma sum_linBound_first_half (N q a : ℕ) (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    {α : ℝ} (hdist : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ d ∈ Finset.Icc 1 (q / 2), linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
      2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  set f : ℕ → ℕ := fun d => (d * a) % q
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hf_inj : Set.InjOn f (Finset.Icc 1 (q / 2) : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    have hsub : ∀ d ∈ Finset.Icc 1 (q / 2), d ∈ Finset.range q := by
      intro d hd; simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
    have hinj0 := coprime_mod_inj a q hcop 0
    apply hinj0 (hsub d1 hd1) (hsub d2 hd2)
    simp only [zero_add]
    have h1 : (((d1 : ℤ) * (a : ℤ)) % (q : ℤ)).toNat = f d1 := by
      simp only [f]; exact_mod_cast rfl
    have h2 : (((d2 : ℤ) * (a : ℤ)) % (q : ℤ)).toNat = f d2 := by
      simp only [f]; exact_mod_cast rfl
    rw [h1, h2, heq]
  have hf_ne0 : ∀ d ∈ Finset.Icc 1 (q / 2), 1 ≤ f d ∧ f d < q := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_contra h0
    simp only [f] at h0
    have hfz : (d * a) % q = 0 := by omega
    have hdvd : q ∣ d * a := Nat.dvd_of_mod_eq_zero hfz
    have hdvd_d : q ∣ d := hcop.symm.dvd_of_dvd_mul_right hdvd
    have := Nat.le_of_dvd (by omega) hdvd_d
    omega
  have hterm : ∀ d ∈ Finset.Icc 1 (q / 2),
      linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
        if f d ≤ q / 2 then (q : ℝ) / (f d : ℝ) else (q : ℝ) / ((q - f d : ℕ) : ℝ) := by
    intro d hd
    have hfd := hf_ne0 d hd
    have hd_le : d ≤ q / 2 := (Finset.mem_Icc.mp hd).2
    have hdb : |(d : ℝ) * β| ≤ 1 / (2 * (q : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hdr : (d : ℝ) ≤ (q : ℝ) / 2 := by
        have : 2 * d ≤ q := by omega
        have : (2 : ℝ) * (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      calc (d : ℝ) * |β| ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) :=
            mul_le_mul hdr hdist (abs_nonneg _) (by positivity)
        _ = 1 / (2 * (q : ℝ)) := by field_simp [hqpos.ne']
    have hdist_rat : distToInt (((d * a : ℕ) : ℝ) / (q : ℝ)) =
        min ((f d : ℝ) / (q : ℝ)) (((q - f d : ℕ) : ℝ) / (q : ℝ)) := by
      have hdivmod : d * a = q * (d * a / q) + f d := (Nat.div_add_mod (d * a) q).symm
      have hshift : ((d * a : ℕ) : ℝ) / (q : ℝ) = (f d : ℝ) / (q : ℝ) + (((d * a / q : ℕ) : ℤ) : ℝ) := by
        have hc : ((d * a : ℕ) : ℝ) = (q : ℝ) * ((d * a / q : ℕ) : ℝ) + (f d : ℝ) := by
          exact_mod_cast hdivmod
        rw [hc, Int.cast_natCast]; field_simp [hqpos.ne']; ring
      rw [hshift, distToInt_add_int, distToInt_div_nat (f d) q (by omega) hfd.2]
    have hnear : |((d * a : ℕ) : ℝ) / (q : ℝ) - (d : ℝ) * α| ≤ 1 / (2 * (q : ℝ)) := by
      have : ((d * a : ℕ) : ℝ) / (q : ℝ) - (d : ℝ) * α = -((d : ℝ) * β) := by
        simp only [β]; push_cast; field_simp [hqpos.ne']; ring
      rw [this, abs_neg]
      exact hdb
    have htri := distToInt_sub_le (((d * a : ℕ) : ℝ) / (q : ℝ)) ((d : ℝ) * α)
    rw [hdist_rat] at htri
    split_ifs with hlow
    · have hmin : min ((f d : ℝ) / (q : ℝ)) (((q - f d : ℕ) : ℝ) / (q : ℝ)) = (f d : ℝ) / (q : ℝ) := by
        apply min_eq_left
        apply div_le_div_of_nonneg_right _ (le_of_lt hqpos)
        exact_mod_cast (by omega : f d ≤ q - f d)
      rw [hmin] at htri
      have hc_le : (f d : ℝ) / (2 * (q : ℝ)) ≤ distToInt ((d : ℝ) * α) := by
        have h1 : (1 : ℝ) ≤ (f d : ℝ) := by exact_mod_cast hfd.1
        have halg : (f d : ℝ) / (2 * (q : ℝ)) ≤ (f d : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) := by
          have : (f d : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) = (2 * (f d : ℝ) - 1) / (2 * (q : ℝ)) := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hc_pos : (0 : ℝ) < (f d : ℝ) / (2 * (q : ℝ)) := by
        have : (0 : ℝ) < (f d : ℝ) := by exact_mod_cast hfd.1
        positivity
      calc linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α)
          ≤ 1 / (2 * ((f d : ℝ) / (2 * (q : ℝ)))) := linBound_le_inv hc_pos hc_le
        _ = (q : ℝ) / (f d : ℝ) := by field_simp [hqpos.ne']
    · have hmin : min ((f d : ℝ) / (q : ℝ)) (((q - f d : ℕ) : ℝ) / (q : ℝ)) =
          ((q - f d : ℕ) : ℝ) / (q : ℝ) := by
        apply min_eq_right
        apply div_le_div_of_nonneg_right _ (le_of_lt hqpos)
        exact_mod_cast (by omega : q - f d ≤ f d)
      rw [hmin] at htri
      have hqm1 : 1 ≤ q - f d := by omega
      have hc_le : ((q - f d : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ distToInt ((d : ℝ) * α) := by
        have h1 : (1 : ℝ) ≤ ((q - f d : ℕ) : ℝ) := by exact_mod_cast hqm1
        have halg : ((q - f d : ℕ) : ℝ) / (2 * (q : ℝ)) ≤
            ((q - f d : ℕ) : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) := by
          have : ((q - f d : ℕ) : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) =
              (2 * ((q - f d : ℕ) : ℝ) - 1) / (2 * (q : ℝ)) := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hc_pos : (0 : ℝ) < ((q - f d : ℕ) : ℝ) / (2 * (q : ℝ)) := by
        have : (0 : ℝ) < ((q - f d : ℕ) : ℝ) := by exact_mod_cast hqm1
        positivity
      calc linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α)
          ≤ 1 / (2 * (((q - f d : ℕ) : ℝ) / (2 * (q : ℝ)))) := linBound_le_inv hc_pos hc_le
        _ = (q : ℝ) / ((q - f d : ℕ) : ℝ) := by field_simp [hqpos.ne']
  set g : ℕ → ℝ := fun m => if m ≤ q / 2 then (q : ℝ) / (m : ℝ) else (q : ℝ) / ((q - m : ℕ) : ℝ)
  have hsum_img : ∑ d ∈ Finset.Icc 1 (q / 2), g (f d) ≤ ∑ m ∈ Finset.Icc 1 (q - 1), g m := by
    rw [← Finset.sum_image (fun x hx y hy hxy => hf_inj hx hy hxy)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by simp only [g]; split_ifs <;> positivity)
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
    have := hf_ne0 d hd
    simp only [Finset.mem_Icc]
    omega
  set Slow := (Finset.Icc 1 (q - 1)).filter (fun m => m ≤ q / 2)
  set Shigh := (Finset.Icc 1 (q - 1)).filter (fun m => ¬(m ≤ q / 2))
  have hsplit : ∑ m ∈ Finset.Icc 1 (q - 1), g m = (∑ m ∈ Slow, g m) + (∑ m ∈ Shigh, g m) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlow_le : ∑ m ∈ Slow, g m ≤ (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
    have hval : ∀ m ∈ Slow, g m = (q : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
      intro m hm; simp only [g, (Finset.mem_filter.mp hm).2, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    simp only [Finset.mem_Icc]; omega
  have hhigh_le : ∑ m ∈ Shigh, g m ≤ (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
    have hval : ∀ m ∈ Shigh, g m = (q : ℝ) * ((1 : ℝ) / ((q - m : ℕ) : ℝ)) := by
      intro m hm; simp only [g, (Finset.mem_filter.mp hm).2, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hinj : Set.InjOn (fun m : ℕ => q - m) (Shigh : Set ℕ) := by
      intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1
      omega
    rw [← Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) (g := fun m : ℕ => q - m)
      (fun x hx y hy hxy => hinj hx hy hxy)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
    have hm1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    simp only [Finset.mem_Icc]; omega
  have hH := harmonic_le_one_add_log q (by omega)
  calc ∑ d ∈ Finset.Icc 1 (q / 2), linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α)
      ≤ ∑ d ∈ Finset.Icc 1 (q / 2), g (f d) := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 (q - 1), g m := hsum_img
    _ ≤ 2 * (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by linarith
    _ ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by nlinarith

private lemma sum_linBound_div (N D q a : ℕ) (hD : 1 ≤ D) (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    {α : ℝ} (hdist : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ d ∈ Finset.Icc 1 D, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
      (9 * (N : ℝ) / (q : ℝ) + 2 * (D : ℝ) + 6 * (q : ℝ)) * (1 + Real.log ((D + q : ℕ) : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set S0 := (Finset.Icc 1 D).filter (fun d => d ≤ q / 2)
  set S1 := (Finset.Icc 1 D).filter (fun d => q / 2 < d ∧ d ≤ q)
  set S2 := (Finset.Icc 1 D).filter (fun d => q < d)
  have hpart : ∑ d ∈ Finset.Icc 1 D, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) =
      (∑ d ∈ S0, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α)) +
      (∑ d ∈ S1, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α)) +
      (∑ d ∈ S2, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D) (fun d => d ≤ q / 2)
      (fun d => linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 D).filter (fun d => ¬(d ≤ q / 2))) (fun d => d ≤ q)
      (fun d => linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α))).symm
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have hS1 : ((Finset.Icc 1 D).filter (fun d => ¬(d ≤ q / 2) ∧ d ≤ q)) = S1 := by
      ext d; simp only [S1, Finset.mem_filter, Finset.mem_Icc]; omega
    have hS2 : ((Finset.Icc 1 D).filter (fun d => ¬(d ≤ q / 2) ∧ ¬(d ≤ q))) = S2 := by
      ext d; simp only [S2, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hS1, hS2] at h2
    linarith
  have hS0_le : ∑ d ∈ S0, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
      2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => linBound_nonneg (Nat.cast_nonneg _) _))
      (sum_linBound_first_half N q a hq hcop hdist)
    intro d hd; simp only [S0, Finset.mem_filter, Finset.mem_Icc] at hd ⊢; omega
  have hS1_le : ∑ d ∈ S1, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
      6 * (N : ℝ) / (q : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hmono : ∑ d ∈ S1, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
        ∑ d ∈ S1, linBound (2 * (N : ℝ) / (q : ℝ)) ((d : ℝ) * α) := by
      refine Finset.sum_le_sum fun d hd => linBound_mono_left ?_ _
      simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have h2d : (q : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : q ≤ 2 * d)
      have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self N d
      calc ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := hdiv_le
        _ ≤ 2 * (N : ℝ) / (q : ℝ) := by
            rw [div_le_div_iff₀ hd_pos hqpos]
            nlinarith
    have hsub1 : S1 ⊆ (Finset.range q).image (fun r : ℕ => 1 + r) := by
      intro d hd
      simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hd
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨d - 1, by omega, by omega⟩
    calc ∑ d ∈ S1, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α)
        ≤ ∑ d ∈ S1, linBound (2 * (N : ℝ) / (q : ℝ)) ((d : ℝ) * α) := hmono
      _ ≤ ∑ d ∈ (Finset.range q).image (fun r : ℕ => 1 + r),
            linBound (2 * (N : ℝ) / (q : ℝ)) ((d : ℝ) * α) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => linBound_nonneg (by positivity) _)
      _ = ∑ r ∈ Finset.range q, linBound (2 * (N : ℝ) / (q : ℝ)) (((1 + r : ℕ) : ℝ) * α) := by
          rw [Finset.sum_image (f := fun d : ℕ => linBound (2 * (N : ℝ) / (q : ℝ)) ((d : ℝ) * α))
            (g := fun r : ℕ => 1 + r) (fun x _ y _ hxy => by dsimp only at hxy; omega)]
      _ ≤ 3 * (2 * (N : ℝ) / (q : ℝ)) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) :=
          sum_linBound_block 1 q a (by omega) hcop hdist (by positivity)
      _ = 6 * (N : ℝ) / (q : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
  have hS2_le : ∑ d ∈ S2, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
      3 * (N : ℝ) / (q : ℝ) * (1 + Real.log (D : ℝ)) +
      2 * ((D / q : ℕ) : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    by_cases hDq : D / q = 0
    · have hemp : S2 = ∅ := by
        ext d; simp only [S2, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        have : D < q := (Nat.div_eq_zero_iff.mp hDq).resolve_left (by omega)
        omega
      rw [hemp, Finset.sum_empty]
      have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
      have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
      positivity
    · have hDq_pos : 1 ≤ D / q := Nat.one_le_iff_ne_zero.mpr hDq
      have hsub2 : S2 ⊆ (Finset.Icc 1 (D / q)).biUnion (fun b => (Finset.range q).image (fun r => b * q + 1 + r)) := by
        intro d hd
        simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hd
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        refine ⟨(d - 1) / q, ⟨?_, ?_⟩, (d - 1) % q, Nat.mod_lt _ (by omega), ?_⟩
        · exact Nat.div_pos (by omega) (by omega)
        · exact Nat.div_le_div_right (by omega)
        · have hdiv := Nat.div_add_mod (d - 1) q
          rw [mul_comm]; omega
      have hblock : ∀ b ∈ Finset.Icc 1 (D / q),
          ∑ d ∈ (Finset.range q).image (fun r => b * q + 1 + r),
            linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
          3 * ((N : ℝ) / ((b : ℝ) * (q : ℝ))) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
        intro b hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
        have hmono : ∑ r ∈ Finset.range q, linBound ((N / (b * q + 1 + r) : ℕ) : ℝ) (((b * q + 1 + r : ℕ) : ℝ) * α) ≤
            ∑ r ∈ Finset.range q, linBound ((N : ℝ) / ((b : ℝ) * (q : ℝ))) (((b * q + 1 + r : ℕ) : ℝ) * α) := by
          refine Finset.sum_le_sum fun r _ => linBound_mono_left ?_ _
          have hd_pos : (0 : ℝ) < ((b * q + 1 + r : ℕ) : ℝ) := by positivity
          have hbq_pos : (0 : ℝ) < (b : ℝ) * (q : ℝ) := by
            have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
            positivity
          have hle_d : (b : ℝ) * (q : ℝ) ≤ ((b * q + 1 + r : ℕ) : ℝ) := by
            exact_mod_cast (by omega : b * q ≤ b * q + 1 + r)
          have hdiv_le : ((N / (b * q + 1 + r) : ℕ) : ℝ) ≤ (N : ℝ) / ((b * q + 1 + r : ℕ) : ℝ) := by
            rw [le_div_iff₀ hd_pos]
            exact_mod_cast Nat.div_mul_le_self N (b * q + 1 + r)
          exact le_trans hdiv_le (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hbq_pos hle_d)
        exact le_trans hmono (sum_linBound_block (b * q + 1) q a (by omega) hcop hdist (by positivity))
      have hdisj2 : (Finset.Icc 1 (D / q) : Set ℕ).PairwiseDisjoint
          (fun b => (Finset.range q).image (fun r => b * q + 1 + r)) := by
        intro b1 _ b2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨r1, hr1, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨r2, hr2, heq⟩
        rw [Finset.mem_range] at hr1 hr2
        have : b1 = b2 := by nlinarith
        exact hne this
      calc ∑ d ∈ S2, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α)
          ≤ ∑ d ∈ (Finset.Icc 1 (D / q)).biUnion (fun b => (Finset.range q).image (fun r => b * q + 1 + r)),
              linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => linBound_nonneg (Nat.cast_nonneg _) _)
        _ = ∑ b ∈ Finset.Icc 1 (D / q),
              ∑ d ∈ (Finset.range q).image (fun r => b * q + 1 + r),
                linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) := Finset.sum_biUnion hdisj2
        _ ≤ ∑ b ∈ Finset.Icc 1 (D / q),
              (3 * ((N : ℝ) / ((b : ℝ) * (q : ℝ))) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
            Finset.sum_le_sum hblock
        _ = (3 * (N : ℝ) / (q : ℝ)) * (∑ b ∈ Finset.Icc 1 (D / q), (1 : ℝ) / (b : ℝ)) +
            ((D / q : ℕ) : ℝ) * (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hc : (D / q + 1 - 1 : ℕ) = D / q := by omega
            rw [hc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun b _ => by ring
        _ ≤ (3 * (N : ℝ) / (q : ℝ)) * (1 + Real.log ((D / q : ℕ) : ℝ)) +
            2 * ((D / q : ℕ) : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
            have hH := harmonic_le_one_add_log (D / q) hDq_pos
            have h3Nq : 0 ≤ 3 * (N : ℝ) / (q : ℝ) := by positivity
            nlinarith
        _ ≤ 3 * (N : ℝ) / (q : ℝ) * (1 + Real.log (D : ℝ)) +
            2 * ((D / q : ℕ) : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
            have hlog_le : Real.log ((D / q : ℕ) : ℝ) ≤ Real.log (D : ℝ) :=
              Real.log_le_log (by exact_mod_cast hDq_pos) (by exact_mod_cast Nat.div_le_self D q)
            have h3Nq : 0 ≤ 3 * (N : ℝ) / (q : ℝ) := by positivity
            nlinarith
  have hlogD_le : Real.log (D : ℝ) ≤ Real.log ((D + q : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hD) (by exact_mod_cast (by omega : D ≤ D + q))
  have hlogq_le : Real.log (q : ℝ) ≤ Real.log ((D + q : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ D + q))
  have hlog_nn : 0 ≤ Real.log ((D + q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D + q))
  have hDq_mul : ((D / q : ℕ) : ℝ) * (q : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self D q
  have h1le : (1 : ℝ) ≤ 1 + Real.log ((D + q : ℕ) : ℝ) := by linarith
  have hNq_nn : 0 ≤ (N : ℝ) / (q : ℝ) := by positivity
  have hlogq_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ))
    linarith
  have hA1 : 6 * (N : ℝ) / (q : ℝ) ≤ 6 * (N : ℝ) / (q : ℝ) * (1 + Real.log ((D + q : ℕ) : ℝ)) :=
    le_mul_of_one_le_right (by positivity) h1le
  have hA2 : 3 * (N : ℝ) / (q : ℝ) * (1 + Real.log (D : ℝ)) ≤
      3 * (N : ℝ) / (q : ℝ) * (1 + Real.log ((D + q : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA3 : 2 * ((D / q : ℕ) : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
      2 * (D : ℝ) * (1 + Real.log ((D + q : ℕ) : ℝ)) := by
    have hstep1 : 2 * ((D / q : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (D : ℝ) := by linarith
    calc 2 * ((D / q : ℕ) : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ))
        ≤ 2 * (D : ℝ) * (1 + Real.log (q : ℝ)) := mul_le_mul_of_nonneg_right hstep1 hlogq_nn
      _ ≤ 2 * (D : ℝ) * (1 + Real.log ((D + q : ℕ) : ℝ)) := by nlinarith
  have hA4 : 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤ 6 * (q : ℝ) * (1 + Real.log ((D + q : ℕ) : ℝ)) := by nlinarith
  have hcomb : (9 * (N : ℝ) / (q : ℝ) + 2 * (D : ℝ) + 6 * (q : ℝ)) * (1 + Real.log ((D + q : ℕ) : ℝ)) =
      6 * (N : ℝ) / (q : ℝ) * (1 + Real.log ((D + q : ℕ) : ℝ)) +
      3 * (N : ℝ) / (q : ℝ) * (1 + Real.log ((D + q : ℕ) : ℝ)) +
      2 * (D : ℝ) * (1 + Real.log ((D + q : ℕ) : ℝ)) +
      6 * (q : ℝ) * (1 + Real.log ((D + q : ℕ) : ℝ)) := by ring
  linarith

/-! Section 4: Abel summation, Vaughan identity, Type I and Type II bounds -/

private lemma norm_sum_log_exp_le (K : ℕ) (hK : 1 ≤ K) (θ : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 K, (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * θ)‖ ≤
      2 * Real.log (K : ℝ) * linBound (K : ℝ) θ := by
  set T : ℕ → ℂ := fun m => ∑ j ∈ Finset.Icc 1 m, e ((j : ℝ) * θ)
  have hT_le : ∀ m ≤ K, ‖T m‖ ≤ linBound (K : ℝ) θ := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      simp only [T, show Finset.Icc 1 0 = ∅ by rfl, Finset.sum_empty, norm_zero]
      exact linBound_nonneg (Nat.cast_nonneg _) θ
    · have h1 := norm_geom_sum_Icc_le 1 m θ
      have hcard : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : m + 1 - 1 = m)
      rw [hcard] at h1
      exact le_trans h1 (linBound_mono_left (by exact_mod_cast hm) θ)
  have habel : ∑ k ∈ Finset.Icc 1 K, (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * θ) =
      (Real.log (K : ℝ) : ℂ) * T K -
      ∑ k ∈ Finset.Icc 1 (K - 1), ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * T k := by
    clear hT_le
    induction K, hK using Nat.le_induction with
    | base =>
      simp [T]
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
      have hKm : m + 1 - 1 = m := by omega
      rw [hKm]
      have hsplit : ∑ k ∈ Finset.Icc 1 m,
          ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * T k =
        (∑ k ∈ Finset.Icc 1 (m - 1),
          ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * T k) +
        ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * T m := by
        cases m with
        | zero => omega
        | succ r =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]
          simp
      rw [hsplit]
      have hTsucc : T (m + 1) = T m + e (((m + 1 : ℕ) : ℝ) * θ) := by
        simp only [T]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [hTsucc]
      push_cast
      ring
  rw [habel]
  have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  have hnorm1 : ‖(Real.log (K : ℝ) : ℂ) * T K‖ ≤ Real.log (K : ℝ) * linBound (K : ℝ) θ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogK_nn]
    exact mul_le_mul_of_nonneg_left (hT_le K le_rfl) hlogK_nn
  have hnorm2 : ‖∑ k ∈ Finset.Icc 1 (K - 1),
      ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * T k‖ ≤
      Real.log (K : ℝ) * linBound (K : ℝ) θ := by
    calc ‖∑ k ∈ Finset.Icc 1 (K - 1),
          ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * T k‖
        ≤ ∑ k ∈ Finset.Icc 1 (K - 1),
          ‖((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * T k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (K - 1),
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * linBound (K : ℝ) θ := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          have hd_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
            have : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
              Real.log_le_log hkpos (by exact_mod_cast (by omega : k ≤ k + 1))
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_nn]
          exact mul_le_mul_of_nonneg_left (hT_le k (by omega)) hd_nn
      _ = (∑ k ∈ Finset.Icc 1 (K - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) *
          linBound (K : ℝ) θ := (Finset.sum_mul _ _ _).symm
      _ = Real.log (K : ℝ) * linBound (K : ℝ) θ := by
          congr 1
          clear hnorm1 habel hT_le hlogK_nn
          induction K, hK using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            have hKm : m + 1 - 1 = m := by omega
            rw [hKm]
            cases m with
            | zero => omega
            | succ r =>
              rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]
              have hr : r + 1 - 1 = r := by omega
              rw [hr] at ih
              linarith
  calc ‖(Real.log (K : ℝ) : ℂ) * T K -
        ∑ k ∈ Finset.Icc 1 (K - 1),
          ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * T k‖
      ≤ ‖(Real.log (K : ℝ) : ℂ) * T K‖ +
        ‖∑ k ∈ Finset.Icc 1 (K - 1),
          ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * T k‖ := norm_sub_le _ _
    _ ≤ Real.log (K : ℝ) * linBound (K : ℝ) θ + Real.log (K : ℝ) * linBound (K : ℝ) θ :=
        add_le_add hnorm1 hnorm2
    _ = 2 * Real.log (K : ℝ) * linBound (K : ℝ) θ := by ring

private lemma sum_mul_exp (N : ℕ) (f g : ArithmeticFunction ℝ) (α : ℝ) :
    ∑ m ∈ Finset.Icc 1 N, (((f * g) m : ℝ) : ℂ) * e ((m : ℝ) * α) =
      ∑ d ∈ Finset.Icc 1 N, (f d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), (g k : ℂ) * e (((d * k : ℕ) : ℝ) * α) := by
  have hlhs : ∑ m ∈ Finset.Icc 1 N, (((f * g) m : ℝ) : ℂ) * e ((m : ℝ) * α) =
      ∑ m ∈ Finset.Icc 1 N, ∑ x ∈ m.divisorsAntidiagonal,
        (f x.1 : ℂ) * (g x.2 : ℂ) * e (((x.1 * x.2 : ℕ) : ℝ) * α) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Complex.ofReal_mul, (Nat.mem_divisorsAntidiagonal.mp hx).1]
  have hrhs : ∑ d ∈ Finset.Icc 1 N, (f d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), (g k : ℂ) * e (((d * k : ℕ) : ℝ) * α) =
      ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d),
        (f d : ℂ) * (g k : ℂ) * e (((d * k : ℕ) : ℝ) * α) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hlhs, hrhs]
  rw [← Finset.sum_sigma (Finset.Icc 1 N) (fun m => m.divisorsAntidiagonal)
      (fun p => (f p.2.1 : ℂ) * (g p.2.2 : ℂ) * e (((p.2.1 * p.2.2 : ℕ) : ℝ) * α)),
    ← Finset.sum_sigma (Finset.Icc 1 N) (fun d => Finset.Icc 1 (N / d))
      (fun p => (f p.1 : ℂ) * (g p.2 : ℂ) * e (((p.1 * p.2 : ℕ) : ℝ) * α))]
  refine Finset.sum_bij (fun p _ => ⟨p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp ⊢
    rcases hp with ⟨⟨hm1, hmN⟩, ⟨hmul, hm0⟩⟩
    have hd1 : 1 ≤ p.2.1 := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hmul; omega
    have hk1 : 1 ≤ p.2.2 := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
    have hdN : p.2.1 ≤ N := by nlinarith
    have hkNd : p.2.2 ≤ N / p.2.1 := (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm, hmul]; exact hmN)
    exact ⟨⟨hd1, hdN⟩, ⟨hk1, hkNd⟩⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp1 hp2
    cases p1 with
    | mk m1 x1 =>
      cases p2 with
      | mk m2 x2 =>
        cases x1 with
        | mk d1 k1 =>
          cases x2 with
          | mk d2 k2 =>
            simp only at heq hp1 hp2
            rcases heq with ⟨rfl, rfl⟩
            have hm : m1 = m2 := by linarith [hp1.2.1, hp2.2.1]
            subst hm; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hd1, hdN⟩, ⟨hk1, hkNd⟩⟩
    have hmul_le : q.1 * q.2 ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd1).mp hkNd
    have hmul_pos : 1 ≤ q.1 * q.2 := by nlinarith
    refine ⟨⟨q.1 * q.2, (q.1, q.2)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨hmul_pos, hmul_le⟩, trivial, by omega⟩
  · intro _ _; rfl

private lemma vaughan_decomp (U V : ℕ) :
    let F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ V then (μ m : ℝ) else 0, by simp⟩
    let F' : ArithmeticFunction ℝ := Λ - F
    let G' : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) - G
    Λ = F + G * ArithmeticFunction.log - (F * G) * (ζ : ArithmeticFunction ℝ) +
      F' * (G' * (ζ : ArithmeticFunction ℝ)) := by
  intro F G F' G'
  have h1 : F + F' = Λ := add_sub_cancel F Λ
  have h2 : G + G' = (μ : ArithmeticFunction ℝ) := add_sub_cancel G _
  have hlog : ArithmeticFunction.log = Λ * (ζ : ArithmeticFunction ℝ) :=
    ArithmeticFunction.vonMangoldt_mul_zeta.symm
  have hmu : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 := by
    have hz : ((μ * ζ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) = (1 : ArithmeticFunction ℝ) := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
      ext m; by_cases hm : m = 1 <;> simp [hm]
    have hcast : ((μ * ζ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) =
        (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) := by
      ext m
      simp
    rwa [hcast] at hz
  rw [hlog, ← h1]
  symm
  calc F + G * ((F + F') * (ζ : ArithmeticFunction ℝ)) -
        F * G * (ζ : ArithmeticFunction ℝ) + F' * (G' * (ζ : ArithmeticFunction ℝ))
      = F + F' * ((G + G') * (ζ : ArithmeticFunction ℝ)) := by ring
    _ = F + F' * ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) := by rw [h2]
    _ = F + F' * 1 := by rw [hmu]
    _ = F + F' := by rw [mul_one]

private lemma norm_stripping_le (n : ℕ) (hn : 4 ≤ n) (α : ℝ) :
    ‖(∑ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)) -
      (∑ m ∈ Finset.Icc 1 (2 * n), (Λ m : ℂ) * e ((m : ℝ) * α))‖ ≤
      ((3 * Nat.sqrt (2 * n) + 4 + Nat.sqrt (2 * n) * (Nat.log 2 (2 * n) + 1) : ℕ) : ℝ) *
        Real.log ((2 * n : ℕ) : ℝ) := by
  set N : ℕ := 2 * n
  have hsub : bulkPrimes n ⊆ Finset.Icc 1 N := by
    intro p hp
    simp only [bulkPrimes, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    omega
  have hval : ∀ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α) =
      (Λ p : ℂ) * e ((p : ℝ) * α) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
  rw [Finset.sum_congr rfl hval]
  have hdiff : (∑ p ∈ bulkPrimes n, (Λ p : ℂ) * e ((p : ℝ) * α)) -
      (∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * e ((m : ℝ) * α)) =
      -(∑ m ∈ (Finset.Icc 1 N) \ bulkPrimes n, (Λ m : ℂ) * e ((m : ℝ) * α)) := by
    have hadd := Finset.sum_sdiff hsub (f := fun m => (Λ m : ℂ) * e ((m : ℝ) * α))
    rw [← hadd]
    ring
  rw [hdiff, norm_neg]
  set Srem := ((Finset.Icc 1 N) \ bulkPrimes n).filter (fun m => Λ m ≠ 0)
  have hfilt : ∑ m ∈ (Finset.Icc 1 N) \ bulkPrimes n, (Λ m : ℂ) * e ((m : ℝ) * α) =
      ∑ m ∈ Srem, (Λ m : ℂ) * e ((m : ℝ) * α) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro m hm hnot
    simp only [Srem, Finset.mem_filter, not_and, not_not] at hnot
    rw [hnot hm]
    simp
  rw [hfilt]
  have hnorm_le : ‖∑ m ∈ Srem, (Λ m : ℂ) * e ((m : ℝ) * α)‖ ≤
      (Srem.card : ℝ) * Real.log (N : ℝ) := by
    calc ‖∑ m ∈ Srem, (Λ m : ℂ) * e ((m : ℝ) * α)‖
        ≤ ∑ m ∈ Srem, ‖(Λ m : ℂ) * e ((m : ℝ) * α)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Srem, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_mem : m ∈ Finset.Icc 1 N := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1
          simp only [Finset.mem_Icc] at hm_mem
          rw [norm_mul, norm_e, mul_one, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hm_mem.1) (by exact_mod_cast hm_mem.2))
      _ = (Srem.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  set A1 := Finset.Icc 1 (max 3 (Nat.sqrt N))
  set A2 := Finset.Icc (N - Nat.sqrt N) N
  set A3 := ((Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).image (fun pk => pk.1 ^ pk.2)
  have hcov : Srem ⊆ A1 ∪ (A2 ∪ A3) := by
    intro m hm
    simp only [Srem, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨⟨hm1, hmN⟩, hnotb⟩, hLne⟩
    simp only [Finset.mem_union]
    by_cases h1 : m ≤ max 3 (Nat.sqrt N)
    · left; simp only [A1, Finset.mem_Icc]; exact ⟨hm1, h1⟩
    · right
      by_cases h2 : N - Nat.sqrt N ≤ m
      · left; simp only [A2, Finset.mem_Icc]; exact ⟨h2, hmN⟩
      · right
        have hnotpr : ¬m.Prime := by
          intro hpr
          apply hnotb
          simp only [bulkPrimes, Finset.mem_filter, Finset.mem_Icc]
          have hN_eq : 2 * n = N := rfl
          rw [hN_eq]
          exact ⟨⟨by omega, by omega⟩, hpr⟩
        have hpp : IsPrimePow m := by
          by_contra hnp
          exact hLne (by simp [ArithmeticFunction.vonMangoldt_apply, hnp])
        rw [isPrimePow_nat_iff] at hpp
        rcases hpp with ⟨p, k, hp_pr, hk_pos, rfl⟩
        have hk2 : 2 ≤ k := by
          by_contra hklt
          have hk1 : k = 1 := by omega
          subst hk1
          exact hnotpr (by simpa using hp_pr)
        have hp2 : 2 ≤ p := hp_pr.two_le
        have hp_sq : p ≤ Nat.sqrt N := by
          apply Nat.le_sqrt.mpr
          have : p * p ≤ p ^ k := by
            calc p * p = p ^ 2 := (sq p).symm
              _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
          exact le_trans this hmN
        have hk_log : k ≤ Nat.log 2 N := by
          apply Nat.le_log_of_pow_le (by norm_num)
          have : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
          exact le_trans this hmN
        simp only [A3, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
        exact ⟨(p, k), ⟨⟨hp2, hp_sq⟩, ⟨hk2, hk_log⟩⟩, rfl⟩
  have hcard_le : Srem.card ≤ 3 * Nat.sqrt N + 4 + Nat.sqrt N * (Nat.log 2 N + 1) := by
    have h1 : A1.card ≤ Nat.sqrt N + 3 := by
      simp only [A1, Nat.card_Icc]; omega
    have h2 : A2.card ≤ Nat.sqrt N + 1 := by
      simp only [A2, Nat.card_Icc]; omega
    have h3 : A3.card ≤ Nat.sqrt N * (Nat.log 2 N + 1) := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      exact Nat.mul_le_mul (by omega) (by omega)
    calc Srem.card ≤ (A1 ∪ (A2 ∪ A3)).card := Finset.card_le_card hcov
      _ ≤ A1.card + (A2 ∪ A3).card := Finset.card_union_le _ _
      _ ≤ A1.card + (A2.card + A3.card) := by linarith [Finset.card_union_le A2 A3]
      _ ≤ 3 * Nat.sqrt N + 4 + Nat.sqrt N * (Nat.log 2 N + 1) := by omega
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  exact le_trans hnorm_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlog_nn)

private lemma norm_typeII_block_sq_le (N U V A q a : ℕ)
    (hN : 16 ≤ N) (hA : 1 ≤ A) (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    {α : ℝ} (hdist : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (b : ℕ → ℝ) (hb : ∀ k : ℕ, |b k| ≤ (k.divisors.card : ℝ)) :
    let I := (Finset.Icc (U + 1) (N / V)).filter (fun m => A ≤ m ∧ m < 2 * A)
    let K := N / A
    ‖∑ m ∈ I, (Λ m : ℂ) * ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 ≤
      ((A : ℝ) * (Real.log (N : ℝ)) ^ 2) *
      ((K : ℝ) * (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3) *
      ((A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) * (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))))) := by
  intro I K
  set S_inner : ℕ → ℂ := fun m => ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α)
  have hcs : ‖∑ m ∈ I, (Λ m : ℂ) * S_inner m‖ ^ 2 ≤
      (∑ m ∈ I, (Λ m) ^ 2) * (∑ m ∈ I, ‖S_inner m‖ ^ 2) := by
    have htri : ‖∑ m ∈ I, (Λ m : ℂ) * S_inner m‖ ≤ ∑ m ∈ I, Λ m * ‖S_inner m‖ := by
      calc ‖∑ m ∈ I, (Λ m : ℂ) * S_inner m‖
          ≤ ∑ m ∈ I, ‖(Λ m : ℂ) * S_inner m‖ := norm_sum_le _ _
        _ = ∑ m ∈ I, Λ m * ‖S_inner m‖ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hsq1 : ‖∑ m ∈ I, (Λ m : ℂ) * S_inner m‖ ^ 2 ≤ (∑ m ∈ I, Λ m * ‖S_inner m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact le_trans hsq1 (Finset.sum_mul_sq_le_sq_mul_sq I (fun m => Λ m) (fun m => ‖S_inner m‖))
  have hfac1 : ∑ m ∈ I, (Λ m) ^ 2 ≤ (A : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hsubA : I ⊆ Finset.Ico A (2 * A) := by
      intro m hm; simp only [I, Finset.mem_filter, Finset.mem_Ico] at hm ⊢; exact hm.2
    have hcard : I.card ≤ A := by
      have := Finset.card_le_card hsubA
      rw [Nat.card_Ico] at this; omega
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    calc ∑ m ∈ I, (Λ m) ^ 2
        ≤ ∑ _m ∈ I, (Real.log (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := by simp only [I, Finset.mem_filter, Finset.mem_Icc] at hm; omega
          have hmN : m ≤ N := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
            exact le_trans this (Nat.div_le_self N V)
          have hL := le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmN : (m : ℝ) ≤ (N : ℝ)))
          exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hL 2
      _ = (I.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  have hfac2 : ∑ m ∈ I, ‖S_inner m‖ ^ 2 ≤
      ((K : ℝ) * (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3) *
      ((A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) * (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))))) := by
    have hexp : ((∑ m ∈ I, ‖S_inner m‖ ^ 2 : ℝ) : ℂ) =
        ∑ k1 ∈ Finset.Icc 1 K, ∑ k2 ∈ Finset.Icc 1 K,
          ((b k1 * b k2 : ℝ) : ℂ) *
            ∑ m ∈ I.filter (fun m => k1 ≤ N / m ∧ k2 ≤ N / m),
              e ((m : ℝ) * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) := by
      have hterm : ∀ m ∈ I, ((‖S_inner m‖ ^ 2 : ℝ) : ℂ) =
          ∑ k1 ∈ Finset.Icc 1 K, ∑ k2 ∈ Finset.Icc 1 K,
            if k1 ≤ N / m ∧ k2 ≤ N / m then
              ((b k1 * b k2 : ℝ) : ℂ) * e ((m : ℝ) * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α)
            else 0 := by
        intro m hm
        have hmA : A ≤ m := (Finset.mem_filter.mp hm).2.1
        have hNm_le : N / m ≤ K := Nat.div_le_div_left hmA hA
        have hsubK : Finset.Icc 1 (N / m) ⊆ Finset.Icc 1 K := Finset.Icc_subset_Icc_right hNm_le
        have hsq : ((‖S_inner m‖ ^ 2 : ℝ) : ℂ) = S_inner m * starRingEnd ℂ (S_inner m) := by
          rw [Complex.mul_conj, Complex.sq_norm]
        rw [hsq]
        simp only [S_inner, map_sum, map_mul, Complex.conj_ofReal, e_conj]
        rw [Finset.sum_mul_sum]
        have hrew : ∀ k1 k2 : ℕ,
            (b k1 : ℂ) * e (((m * k1 : ℕ) : ℝ) * α) * ((b k2 : ℂ) * e (-(((m * k2 : ℕ) : ℝ) * α))) =
            ((b k1 * b k2 : ℝ) : ℂ) * e ((m : ℝ) * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) := by
          intro k1 k2
          have he : e (((m * k1 : ℕ) : ℝ) * α) * e (-(((m * k2 : ℕ) : ℝ) * α)) =
              e ((m : ℝ) * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) := by
            rw [← e_add]; congr 1; push_cast; ring
          calc (b k1 : ℂ) * e (((m * k1 : ℕ) : ℝ) * α) * ((b k2 : ℂ) * e (-(((m * k2 : ℕ) : ℝ) * α)))
              = ((b k1 : ℂ) * (b k2 : ℂ)) * (e (((m * k1 : ℕ) : ℝ) * α) * e (-(((m * k2 : ℕ) : ℝ) * α))) := by ring
            _ = ((b k1 * b k2 : ℝ) : ℂ) * e ((m : ℝ) * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) := by
                rw [he, Complex.ofReal_mul]
        rw [Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => hrew k1 k2]
        have hfiltK : (Finset.Icc 1 K).filter (fun k => k ≤ N / m) = Finset.Icc 1 (N / m) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        symm
        calc ∑ k1 ∈ Finset.Icc 1 K, ∑ k2 ∈ Finset.Icc 1 K,
              (if k1 ≤ N / m ∧ k2 ≤ N / m then
                ((b k1 * b k2 : ℝ) : ℂ) * e ((m : ℝ) * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α)
              else 0)
            = ∑ k1 ∈ Finset.Icc 1 K, (if k1 ≤ N / m then
                ∑ k2 ∈ Finset.Icc 1 K, (if k2 ≤ N / m then
                  ((b k1 * b k2 : ℝ) : ℂ) * e ((m : ℝ) * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α)
                else 0)
              else 0) := by
              refine Finset.sum_congr rfl fun k1 _ => ?_
              by_cases h1 : k1 ≤ N / m <;> simp [h1]
          _ = ∑ k1 ∈ Finset.Icc 1 (N / m), ∑ k2 ∈ Finset.Icc 1 (N / m),
                ((b k1 * b k2 : ℝ) : ℂ) * e ((m : ℝ) * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) := by
              rw [← Finset.sum_filter, hfiltK]
              refine Finset.sum_congr rfl fun k1 _ => ?_
              rw [← Finset.sum_filter, hfiltK]
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hnn_sum : 0 ≤ ∑ m ∈ I, ‖S_inner m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm_eq : ∑ m ∈ I, ‖S_inner m‖ ^ 2 = ‖((∑ m ∈ I, ‖S_inner m‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn_sum]
    have hinner_bound : ∀ k1 ∈ Finset.Icc 1 K, ∀ k2 ∈ Finset.Icc 1 K,
        ‖∑ m ∈ I.filter (fun m => k1 ≤ N / m ∧ k2 ≤ N / m),
          e ((m : ℝ) * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α)‖ ≤
        linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) := by
      intro k1 hk1 k2 hk2
      have hk1_pos : 1 ≤ k1 := (Finset.mem_Icc.mp hk1).1
      have hk2_pos : 1 ≤ k2 := (Finset.mem_Icc.mp hk2).1
      set lo : ℕ := max (U + 1) A
      set hi : ℕ := min (min (N / V) (2 * A - 1)) (min (N / k1) (N / k2))
      have hset : I.filter (fun m => k1 ≤ N / m ∧ k2 ≤ N / m) = Finset.Icc lo hi := by
        ext m
        simp only [I, Finset.mem_filter, Finset.mem_Icc, lo, hi, max_le_iff, le_min_iff]
        constructor
        · rintro ⟨⟨⟨hU, hNV⟩, ⟨hAm, hm2A⟩⟩, hk1m, hk2m⟩
          have hmpos : 0 < m := by omega
          have hmk1 : m ≤ N / k1 :=
            (Nat.le_div_iff_mul_le hk1_pos).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hmpos).mp hk1m)
          have hmk2 : m ≤ N / k2 :=
            (Nat.le_div_iff_mul_le hk2_pos).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hmpos).mp hk2m)
          exact ⟨⟨hU, hAm⟩, ⟨⟨hNV, by omega⟩, ⟨hmk1, hmk2⟩⟩⟩
        · rintro ⟨⟨hU, hAm⟩, ⟨⟨hNV, hm2A⟩, ⟨hmk1, hmk2⟩⟩⟩
          have hmpos : 0 < m := by omega
          have hk1m : k1 ≤ N / m :=
            (Nat.le_div_iff_mul_le hmpos).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk1_pos).mp hmk1)
          have hk2m : k2 ≤ N / m :=
            (Nat.le_div_iff_mul_le hmpos).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk2_pos).mp hmk2)
          exact ⟨⟨⟨hU, hNV⟩, ⟨hAm, by omega⟩⟩, hk1m, hk2m⟩
      rw [hset]
      have hrew_arg : ∀ m : ℕ,
          e ((m : ℝ) * (((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) =
          e ((m : ℝ) * ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α)) := fun m => by congr 1; ring
      rw [Finset.sum_congr rfl fun m _ => hrew_arg m]
      have hlen : hi + 1 - lo ≤ A := by
        have h1 : A ≤ lo := le_max_right _ _
        have h2 : hi ≤ 2 * A - 1 := le_trans (min_le_left _ _) (min_le_right _ _)
        omega
      exact le_trans (norm_geom_sum_Icc_le lo hi _) (linBound_mono_left (by exact_mod_cast hlen) _)
    have hstep_norm : ∑ m ∈ I, ‖S_inner m‖ ^ 2 ≤
        ∑ k1 ∈ Finset.Icc 1 K, ∑ k2 ∈ Finset.Icc 1 K,
          |b k1| * |b k2| * linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) := by
      rw [hnorm_eq, hexp]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k1 hk1 => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k2 hk2 => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hinner_bound k1 hk1 k2 hk2) (by positivity)
    have hstep_amgm : ∑ k1 ∈ Finset.Icc 1 K, ∑ k2 ∈ Finset.Icc 1 K,
          |b k1| * |b k2| * linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) ≤
        ∑ k1 ∈ Finset.Icc 1 K, (b k1) ^ 2 *
          ∑ k2 ∈ Finset.Icc 1 K, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) := by
      have hsplit : ∑ k1 ∈ Finset.Icc 1 K, ∑ k2 ∈ Finset.Icc 1 K,
            |b k1| * |b k2| * linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) ≤
          ∑ k1 ∈ Finset.Icc 1 K, ∑ k2 ∈ Finset.Icc 1 K,
            ((b k1) ^ 2 / 2 + (b k2) ^ 2 / 2) *
              linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) := by
        refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (linBound_nonneg (Nat.cast_nonneg _) _)
        have hsq : 0 ≤ (|b k1| - |b k2|) ^ 2 := sq_nonneg _
        have h1 : |b k1| ^ 2 = (b k1) ^ 2 := sq_abs _
        have h2 : |b k2| ^ 2 = (b k2) ^ 2 := sq_abs _
        nlinarith
      have hsym : ∑ k1 ∈ Finset.Icc 1 K, ∑ k2 ∈ Finset.Icc 1 K,
            ((b k1) ^ 2 / 2 + (b k2) ^ 2 / 2) *
              linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) =
          ∑ k1 ∈ Finset.Icc 1 K, (b k1) ^ 2 *
            ∑ k2 ∈ Finset.Icc 1 K, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) := by
        have hadd : ∀ k1 k2 : ℕ,
            ((b k1) ^ 2 / 2 + (b k2) ^ 2 / 2) *
              linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) =
            (b k1) ^ 2 / 2 * linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) +
            (b k2) ^ 2 / 2 * linBound (A : ℝ) ((((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℝ) * α) := by
          intro k1 k2
          have hneg : linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) =
              linBound (A : ℝ) ((((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℝ) * α) := by
            rw [← linBound_neg]
            congr 1; push_cast; ring
          rw [add_mul]
          congr 1
          rw [hneg]
        simp_rw [hadd, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.Icc 1 K) (t := Finset.Icc 1 K)
          (f := fun k1 k2 => (b k2) ^ 2 / 2 * linBound (A : ℝ) ((((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℝ) * α))]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [← Finset.mul_sum, ← add_mul]
        ring
      linarith
    have hdiff_sum : ∀ k1 ∈ Finset.Icc 1 K,
        ∑ k2 ∈ Finset.Icc 1 K, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) ≤
        (A : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 K, linBound (A : ℝ) ((h : ℝ) * α) := by
      intro k1 hk1
      simp only [Finset.mem_Icc] at hk1
      set S_eq := (Finset.Icc 1 K).filter (fun k2 => k2 = k1)
      set S_lt := (Finset.Icc 1 K).filter (fun k2 => k2 < k1)
      set S_gt := (Finset.Icc 1 K).filter (fun k2 => k1 < k2)
      have hsp : ∑ k2 ∈ Finset.Icc 1 K, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) =
          (∑ k2 ∈ S_eq, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α)) +
          (∑ k2 ∈ S_lt, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α)) +
          (∑ k2 ∈ S_gt, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α)) := by
        have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun k2 => k2 = k1)
          (fun k2 => linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α))).symm
        have h2 := (Finset.sum_filter_add_sum_filter_not
          ((Finset.Icc 1 K).filter (fun k2 => ¬(k2 = k1))) (fun k2 => k2 < k1)
          (fun k2 => linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α))).symm
        rw [Finset.filter_filter, Finset.filter_filter] at h2
        have hlt : ((Finset.Icc 1 K).filter (fun k2 => ¬(k2 = k1) ∧ k2 < k1)) = S_lt := by
          ext k2; simp only [S_lt, Finset.mem_filter, Finset.mem_Icc]; omega
        have hgt : ((Finset.Icc 1 K).filter (fun k2 => ¬(k2 = k1) ∧ ¬(k2 < k1))) = S_gt := by
          ext k2; simp only [S_gt, Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hlt, hgt] at h2
        linarith
      have heq_le : ∑ k2 ∈ S_eq, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) ≤ (A : ℝ) := by
        have hsub : S_eq ⊆ {k1} := by intro x hx; simp [(Finset.mem_filter.mp hx).2]
        calc ∑ k2 ∈ S_eq, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α)
            ≤ ∑ k2 ∈ ({k1} : Finset ℕ), linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => linBound_nonneg (Nat.cast_nonneg _) _)
          _ ≤ (A : ℝ) := by simp [linBound_le_left]
      have hlt_le : ∑ k2 ∈ S_lt, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) ≤
          ∑ h ∈ Finset.Icc 1 K, linBound (A : ℝ) ((h : ℝ) * α) := by
        have hval : ∀ k2 ∈ S_lt,
            linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) =
            linBound (A : ℝ) (((k1 - k2 : ℕ) : ℝ) * α) := by
          intro k2 hk2
          have hlt := (Finset.mem_filter.mp hk2).2
          congr 2
          push_cast [Nat.cast_sub (le_of_lt hlt)]
          rfl
        rw [Finset.sum_congr rfl hval]
        have hinj : Set.InjOn (fun k2 : ℕ => k1 - k2) (S_lt : Set ℕ) := by
          intro x hx y hy hxy
          dsimp only at hxy
          have hx1 := (Finset.mem_filter.mp hx).2
          have hy1 := (Finset.mem_filter.mp hy).2
          omega
        rw [← Finset.sum_image (f := fun h : ℕ => linBound (A : ℝ) ((h : ℝ) * α))
          (g := fun k2 : ℕ => k1 - k2) (fun x hx y hy hxy => hinj hx hy hxy)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => linBound_nonneg (Nat.cast_nonneg _) _)
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨k2, hk2, rfl⟩
        have hk2m := Finset.mem_Icc.mp (Finset.mem_filter.mp hk2).1
        have hk2l := (Finset.mem_filter.mp hk2).2
        simp only [Finset.mem_Icc]; omega
      have hgt_le : ∑ k2 ∈ S_gt, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) ≤
          ∑ h ∈ Finset.Icc 1 K, linBound (A : ℝ) ((h : ℝ) * α) := by
        have hval : ∀ k2 ∈ S_gt,
            linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) =
            linBound (A : ℝ) (((k2 - k1 : ℕ) : ℝ) * α) := by
          intro k2 hk2
          have hgt := (Finset.mem_filter.mp hk2).2
          rw [← linBound_neg]
          congr 1
          have hcast : ((k2 - k1 : ℕ) : ℝ) = (k2 : ℝ) - (k1 : ℝ) := Nat.cast_sub (le_of_lt hgt)
          rw [hcast]; push_cast; ring
        rw [Finset.sum_congr rfl hval]
        have hinj : Set.InjOn (fun k2 : ℕ => k2 - k1) (S_gt : Set ℕ) := by
          intro x hx y hy hxy
          dsimp only at hxy
          have hx1 := (Finset.mem_filter.mp hx).2
          have hy1 := (Finset.mem_filter.mp hy).2
          omega
        rw [← Finset.sum_image (f := fun h : ℕ => linBound (A : ℝ) ((h : ℝ) * α))
          (g := fun k2 : ℕ => k2 - k1) (fun x hx y hy hxy => hinj hx hy hxy)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => linBound_nonneg (Nat.cast_nonneg _) _)
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨k2, hk2, rfl⟩
        have hk2m := Finset.mem_Icc.mp (Finset.mem_filter.mp hk2).1
        have hk2g := (Finset.mem_filter.mp hk2).2
        simp only [Finset.mem_Icc]; omega
      linarith
    have hlin_K := sum_linBound_const K q a hq hcop hdist (Nat.cast_nonneg A)
    have hbk_sq : ∑ k1 ∈ Finset.Icc 1 K, (b k1) ^ 2 ≤
        (K : ℝ) * (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3 := by
      by_cases hK0 : K = 0
      · rw [hK0]; simp
      · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
        have hmax : max 1 K = K := max_eq_right hK1
        rw [hmax]
        refine le_trans ?_ (sum_divisors_card_sq_le K hK1)
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := hb k
        have h2 : |b k| ^ 2 ≤ (k.divisors.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs] using h2
    have hlin_nn : 0 ≤ (A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) *
        (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
      have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      positivity
    calc ∑ m ∈ I, ‖S_inner m‖ ^ 2
        ≤ ∑ k1 ∈ Finset.Icc 1 K, (b k1) ^ 2 *
            ∑ k2 ∈ Finset.Icc 1 K, linBound (A : ℝ) ((((k1 : ℤ) - (k2 : ℤ) : ℤ) : ℝ) * α) :=
          le_trans hstep_norm hstep_amgm
      _ ≤ ∑ k1 ∈ Finset.Icc 1 K, (b k1) ^ 2 *
            ((A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) *
              (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))))) := by
          refine Finset.sum_le_sum fun k1 hk1 => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          linarith [hdiff_sum k1 hk1, hlin_K]
      _ = (∑ k1 ∈ Finset.Icc 1 K, (b k1) ^ 2) *
            ((A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) *
              (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))))) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((K : ℝ) * (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3) *
            ((A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) *
              (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))))) :=
          mul_le_mul_of_nonneg_right hbk_sq hlin_nn
  have hfac1_nn : 0 ≤ ∑ m ∈ I, (Λ m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfac2_nn : 0 ≤ ∑ m ∈ I, ‖S_inner m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbound1_nn : 0 ≤ (A : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
  calc ‖∑ m ∈ I, (Λ m : ℂ) * S_inner m‖ ^ 2
      ≤ (∑ m ∈ I, (Λ m) ^ 2) * (∑ m ∈ I, ‖S_inner m‖ ^ 2) := hcs
    _ ≤ ((A : ℝ) * (Real.log (N : ℝ)) ^ 2) *
        (((K : ℝ) * (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3) *
        ((A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) *
          (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))))) :=
        mul_le_mul hfac1 hfac2 hfac2_nn hbound1_nn
    _ = ((A : ℝ) * (Real.log (N : ℝ)) ^ 2) *
        ((K : ℝ) * (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3) *
        ((A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) *
          (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))))) := by ring

/-! Section 5: Master Vinogradov-Vaughan bound and final assembly -/

private lemma vaughan_S0_bound (N U : ℕ) (hN : 256 ≤ N) (hU_le : U ≤ N)
    (hU_rpow : (U : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4)) (α : ℝ) :
    let F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
    ‖∑ m ∈ Finset.Icc 1 N, (F m : ℂ) * e ((m : ℝ) * α)‖ ≤
      (N : ℝ) ^ ((15 : ℝ) / 16) * (1 + Real.log (N : ℝ)) ^ 4 := by
  intro F
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL_ge1 : 1 ≤ L := by simp only [L]; linarith
  have hsubU : (Finset.Icc 1 N).filter (fun m => m ≤ U) = Finset.Icc 1 U := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hS0_eq : ∑ m ∈ Finset.Icc 1 N, (F m : ℂ) * e ((m : ℝ) * α) =
      ∑ m ∈ Finset.Icc 1 U, (Λ m : ℂ) * e ((m : ℝ) * α) := by
    simp only [F, ArithmeticFunction.coe_mk]
    rw [← hsubU, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  rw [hS0_eq]
  have h1 : ‖∑ m ∈ Finset.Icc 1 U, (Λ m : ℂ) * e ((m : ℝ) * α)‖ ≤ (U : ℝ) * Real.log (N : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc 1 U, (Λ m : ℂ) * e ((m : ℝ) * α)‖
        ≤ ∑ m ∈ Finset.Icc 1 U, ‖(Λ m : ℂ) * e ((m : ℝ) * α)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 U, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          simp only [Finset.mem_Icc] at hm
          rw [norm_mul, norm_e, mul_one, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast le_trans hm.2 hU_le))
      _ = (U : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : U + 1 - 1 = U := by omega
          rw [this]
  have hU_15 : (U : ℝ) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) :=
    le_trans hU_rpow (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
  have hlog_L4 : Real.log (N : ℝ) ≤ L ^ 4 := by
    calc Real.log (N : ℝ) ≤ L := by simp only [L]; linarith
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL_ge1 (by norm_num)
  exact le_trans h1 (mul_le_mul hU_15 hlog_L4 hlogN_nn (by positivity))

private lemma vaughan_typeI_sum_bound (N U q a : ℕ) (hN : 256 ≤ N) (hU : 4 ≤ U)
    (hU2_N : U * U ≤ N) (hq : 3 ≤ q) (hqN : q ≤ N) (hcop : Nat.Coprime a q)
    {α : ℝ} (hdist : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hNq_le : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8))
    (hq_le_rpow : (q : ℝ) ≤ 2 * (N : ℝ) ^ ((7 : ℝ) / 8))
    (hU2_rpow : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2)) :
    ∑ d ∈ Finset.Icc 1 (U * U), linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
      23 * (N : ℝ) ^ ((7 : ℝ) / 8) * (2 * (1 + Real.log (N : ℝ))) := by
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hD1 : 1 ≤ U * U := by nlinarith
  have hsum := sum_linBound_div N (U * U) q a hD1 (by omega) hcop hdist
  have hlog_Dq : 1 + Real.log (((U * U + q : ℕ) : ℝ)) ≤ 2 * L := by
    have hDq_le : U * U + q ≤ 2 * N := by omega
    have hlog_le : Real.log (((U * U + q : ℕ) : ℝ)) ≤ Real.log ((2 * N : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hDq_le)
    have hlog2N : Real.log ((2 * N : ℕ) : ℝ) = Real.log 2 + Real.log (N : ℝ) := by
      push_cast; exact Real.log_mul (by norm_num) hNpos.ne'
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    simp only [L]; linarith
  have hcoef : 9 * (N : ℝ) / (q : ℝ) + 2 * ((U * U : ℕ) : ℝ) + 6 * (q : ℝ) ≤
      23 * (N : ℝ) ^ ((7 : ℝ) / 8) := by
    have hhalf78 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have h9 : 9 * (N : ℝ) / (q : ℝ) = 9 * ((N : ℝ) / (q : ℝ)) := by ring
    linarith
  have hlog_nn : 0 ≤ 1 + Real.log (((U * U + q : ℕ) : ℝ)) := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U * U + q) : (1 : ℝ) ≤ ((U * U + q : ℕ) : ℝ))
    linarith
  exact le_trans hsum (mul_le_mul hcoef hlog_Dq hlog_nn (by positivity))

private lemma vaughan_S1_bound (N U : ℕ) (hN : 256 ≤ N) (hU : 4 ≤ U) (hU_N : U ≤ N) (α : ℝ)
    (hlogN_ge1 : 1 ≤ Real.log (N : ℝ))
    (hTypeI : ∑ d ∈ Finset.Icc 1 (U * U), linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
      23 * (N : ℝ) ^ ((7 : ℝ) / 8) * (2 * (1 + Real.log (N : ℝ)))) :
    let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (μ m : ℝ) else 0, by simp⟩
    ‖∑ m ∈ Finset.Icc 1 N, (((G * ArithmeticFunction.log) m : ℝ) : ℂ) * e ((m : ℝ) * α)‖ ≤
      25 * (N : ℝ) ^ ((15 : ℝ) / 16) * (1 + Real.log (N : ℝ)) ^ 4 := by
  intro G
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hL_ge2 : 2 ≤ L := by simp only [L]; linarith
  rw [sum_mul_exp N G ArithmeticFunction.log α]
  have hcut : ∑ d ∈ Finset.Icc 1 N, (G d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), (ArithmeticFunction.log k : ℂ) * e (((d * k : ℕ) : ℝ) * α) =
      ∑ d ∈ Finset.Icc 1 U, ((μ d : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * ((d : ℝ) * α)) := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hU_N)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hdU : d ≤ U := (Finset.mem_Icc.mp hd).2
      simp only [G, ArithmeticFunction.coe_mk, hdU, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ArithmeticFunction.log_apply]
      congr 2; push_cast; ring
    · intro d hd hnot
      simp only [Finset.mem_Icc] at hd hnot
      have hgt : ¬(d ≤ U) := by omega
      simp [G, hgt]
  rw [hcut]
  have h1 : ‖∑ d ∈ Finset.Icc 1 U, ((μ d : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * ((d : ℝ) * α))‖ ≤
      2 * Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 (U * U), linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) := by
    calc ‖∑ d ∈ Finset.Icc 1 U, ((μ d : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc 1 (N / d), (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * ((d : ℝ) * α))‖
        ≤ ∑ d ∈ Finset.Icc 1 U, ‖((μ d : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc 1 (N / d), (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * ((d : ℝ) * α))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 U, (2 * Real.log (N : ℝ)) * linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) := by
          refine Finset.sum_le_sum fun d hd => ?_
          simp only [Finset.mem_Icc] at hd
          have hmu1 : ‖((μ d : ℝ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hNd_pos : 1 ≤ N / d := Nat.div_pos (le_trans hd.2 hU_N) hd.1
          have habel := norm_sum_log_exp_le (N / d) hNd_pos ((d : ℝ) * α)
          have hlog_le : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast hNd_pos) (by exact_mod_cast Nat.div_le_self N d)
          rw [norm_mul]
          calc ‖((μ d : ℝ) : ℂ)‖ *
                ‖∑ k ∈ Finset.Icc 1 (N / d), (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * ((d : ℝ) * α))‖
              ≤ 1 * (2 * Real.log ((N / d : ℕ) : ℝ) * linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α)) :=
                mul_le_mul hmu1 habel (norm_nonneg _) zero_le_one
            _ ≤ 2 * Real.log (N : ℝ) * linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right (by linarith) (linBound_nonneg (Nat.cast_nonneg _) _)
      _ = 2 * Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 U, linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 (U * U), linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (by nlinarith))
            (fun _ _ _ => linBound_nonneg (Nat.cast_nonneg _) _)
  have h78_15 : (N : ℝ) ^ ((7 : ℝ) / 8) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hL2_ge4 : 4 ≤ L ^ 2 := by nlinarith
  have hL2_4 : 4 * 23 * L ^ 2 ≤ 25 * L ^ 4 := by
    have : 0 ≤ L ^ 2 := sq_nonneg L
    nlinarith
  have hlog_le_L : Real.log (N : ℝ) ≤ L := by simp only [L]; linarith
  calc ‖∑ d ∈ Finset.Icc 1 U, ((μ d : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N / d), (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * ((d : ℝ) * α))‖
      ≤ 2 * Real.log (N : ℝ) * (23 * (N : ℝ) ^ ((7 : ℝ) / 8) * (2 * L)) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hTypeI (by linarith))
    _ ≤ 2 * L * (23 * (N : ℝ) ^ ((15 : ℝ) / 16) * (2 * L)) :=
        mul_le_mul (by linarith)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h78_15 (by norm_num)) (by positivity))
          (by positivity) (by positivity)
    _ = (4 * 23 * L ^ 2) * (N : ℝ) ^ ((15 : ℝ) / 16) := by ring
    _ ≤ (25 * L ^ 4) * (N : ℝ) ^ ((15 : ℝ) / 16) := mul_le_mul_of_nonneg_right hL2_4 (by positivity)
    _ = 25 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 := by ring

private lemma vaughan_S2_bound (N U : ℕ) (hN : 256 ≤ N) (hU2_N : U * U ≤ N) (α : ℝ)
    (hlogN_ge1 : 1 ≤ Real.log (N : ℝ))
    (hTypeI : ∑ d ∈ Finset.Icc 1 (U * U), linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
      23 * (N : ℝ) ^ ((7 : ℝ) / 8) * (2 * (1 + Real.log (N : ℝ)))) :
    let F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (μ m : ℝ) else 0, by simp⟩
    ‖∑ m ∈ Finset.Icc 1 N, ((((F * G) * (ζ : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * e ((m : ℝ) * α)‖ ≤
      15 * (N : ℝ) ^ ((15 : ℝ) / 16) * (1 + Real.log (N : ℝ)) ^ 4 := by
  intro F G
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hL_ge2 : 2 ≤ L := by simp only [L]; linarith
  rw [sum_mul_exp N (F * G) (ζ : ArithmeticFunction ℝ) α]
  have hFG_zero : ∀ d : ℕ, U * U < d → (F * G) d = 0 := by
    intro d hd
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_cases hx1 : x.1 ≤ U
    · have hx2 : ¬(x.2 ≤ U) := by nlinarith
      simp [G, hx2]
    · simp [F, hx1]
  have hFG_abs : ∀ d ∈ Finset.Icc 1 (U * U), |(F * G) d| ≤ Real.log (N : ℝ) := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    have hdN : d ≤ N := le_trans hd.2 hU2_N
    rw [ArithmeticFunction.mul_apply]
    calc |∑ x ∈ d.divisorsAntidiagonal, F x.1 * G x.2|
        ≤ ∑ x ∈ d.divisorsAntidiagonal, |F x.1 * G x.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ d.divisorsAntidiagonal, Λ x.1 * (ζ : ArithmeticFunction ℝ) x.2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx2_ne : x.2 ≠ 0 := by
            intro h0
            have h1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
            have h2 := (Nat.mem_divisorsAntidiagonal.mp hx).2
            rw [h0, mul_zero] at h1; omega
          rw [abs_mul]
          have hF_le : |F x.1| ≤ Λ x.1 := by
            simp only [F, ArithmeticFunction.coe_mk]
            split_ifs
            · exact le_of_eq (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg)
            · rw [abs_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
          have hG_le : |G x.2| ≤ (ζ : ArithmeticFunction ℝ) x.2 := by
            have hzeta : (ζ : ArithmeticFunction ℝ) x.2 = 1 := by simp [hx2_ne]
            rw [hzeta]
            simp only [G, ArithmeticFunction.coe_mk]
            split_ifs
            · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := x.2)
            · norm_num
          exact mul_le_mul hF_le hG_le (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
      _ = (Λ * (ζ : ArithmeticFunction ℝ)) d := ArithmeticFunction.mul_apply.symm
      _ = Real.log (d : ℝ) := by rw [ArithmeticFunction.vonMangoldt_mul_zeta]; rfl
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hd.1) (by exact_mod_cast hdN)
  have hcut : ∑ d ∈ Finset.Icc 1 N, ((F * G) d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), (((ζ : ArithmeticFunction ℝ) k : ℝ) : ℂ) * e (((d * k : ℕ) : ℝ) * α) =
      ∑ d ∈ Finset.Icc 1 (U * U), ((F * G) d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), e ((k : ℝ) * ((d : ℝ) * α)) := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hU2_N)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hk0, ↓reduceIte,
        Nat.cast_one, Complex.ofReal_one, one_mul]
      congr 1; push_cast; ring
    · intro d hd hnot
      simp only [Finset.mem_Icc] at hd hnot
      rw [hFG_zero d (by omega)]; simp
  rw [hcut]
  have h1 : ‖∑ d ∈ Finset.Icc 1 (U * U), ((F * G) d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), e ((k : ℝ) * ((d : ℝ) * α))‖ ≤
      Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 (U * U), linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) := by
    calc ‖∑ d ∈ Finset.Icc 1 (U * U), ((F * G) d : ℂ) *
            ∑ k ∈ Finset.Icc 1 (N / d), e ((k : ℝ) * ((d : ℝ) * α))‖
        ≤ ∑ d ∈ Finset.Icc 1 (U * U), ‖((F * G) d : ℂ) *
            ∑ k ∈ Finset.Icc 1 (N / d), e ((k : ℝ) * ((d : ℝ) * α))‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 (U * U), Real.log (N : ℝ) * linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hg := norm_geom_sum_Icc_le 1 (N / d) ((d : ℝ) * α)
          have hc : ((N / d + 1 - 1 : ℕ) : ℝ) = ((N / d : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_sub_cancel (N / d) 1
          rw [hc] at hg
          exact mul_le_mul (hFG_abs d hd) hg (norm_nonneg _) (by linarith)
      _ = Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 (U * U), linBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) :=
          (Finset.mul_sum _ _ _).symm
  have h78_15 : (N : ℝ) ^ ((7 : ℝ) / 8) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hL2_ge4 : 4 ≤ L ^ 2 := by nlinarith
  have hL2_4 : 2 * 23 * L ^ 2 ≤ 15 * L ^ 4 := by
    have : 0 ≤ L ^ 2 := sq_nonneg L
    nlinarith
  have hlog_le_L : Real.log (N : ℝ) ≤ L := by simp only [L]; linarith
  calc ‖∑ d ∈ Finset.Icc 1 (U * U), ((F * G) d : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N / d), e ((k : ℝ) * ((d : ℝ) * α))‖
      ≤ Real.log (N : ℝ) * (23 * (N : ℝ) ^ ((7 : ℝ) / 8) * (2 * L)) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hTypeI (by linarith))
    _ ≤ L * (23 * (N : ℝ) ^ ((15 : ℝ) / 16) * (2 * L)) :=
        mul_le_mul hlog_le_L
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h78_15 (by norm_num)) (by positivity))
          (by positivity) (by positivity)
    _ = (2 * 23 * L ^ 2) * (N : ℝ) ^ ((15 : ℝ) / 16) := by ring
    _ ≤ (15 * L ^ 4) * (N : ℝ) ^ ((15 : ℝ) / 16) := mul_le_mul_of_nonneg_right hL2_4 (by positivity)
    _ = 15 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 := by ring

private lemma vaughan_S3_block_bound (N U q a j : ℕ) (hN : 256 ≤ N) (hU : 4 ≤ U)
    (hq : 3 ≤ q) (hqN : q ≤ N) (hcop : Nat.Coprime a q)
    {α : ℝ} (hdist : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hlogN_ge1 : 1 ≤ Real.log (N : ℝ))
    (hNq_le : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8))
    (hq_le_rpow : (q : ℝ) ≤ 2 * (N : ℝ) ^ ((7 : ℝ) / 8))
    (hNU_le : (N : ℝ) / (U : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4))
    (b : ℕ → ℝ) (hb : ∀ k : ℕ, |b k| ≤ (k.divisors.card : ℝ)) :
    let B := (Finset.Icc (U + 1) (N / U)).filter (fun m => 2 ^ j ≤ m ∧ m < 2 ^ (j + 1))
    ‖∑ m ∈ B, (Λ m : ℂ) * ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α)‖ ≤
      23 * (N : ℝ) ^ ((15 : ℝ) / 16) * (1 + Real.log (N : ℝ)) ^ 3 := by
  intro B
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_ge2 : 2 ≤ L := by simp only [L]; linarith
  by_cases hemp : B = ∅
  · rw [hemp, Finset.sum_empty, norm_zero]; positivity
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨m0, hm0⟩
    simp only [B, Finset.mem_filter, Finset.mem_Icc] at hm0
    set A : ℕ := 2 ^ j
    set K : ℕ := N / A
    have hA_pos : 1 ≤ A := Nat.one_le_pow j 2 (by norm_num)
    have hA_le_NU : A ≤ N / U := le_trans hm0.2.1 hm0.1.2
    have h2A_gt_U : U < 2 * A := by
      have : 2 ^ (j + 1) = 2 * A := by simp only [A, pow_succ]; ring
      omega
    have hA_le_rpow : (A : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 : (A : ℝ) ≤ (N : ℝ) / (U : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast le_trans (Nat.mul_le_mul_right U hA_le_NU) (Nat.div_mul_le_self N U)
      linarith
    have hK_le_rpow : (K : ℝ) ≤ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have hA_ge : (U : ℝ) / 2 ≤ (A : ℝ) := by
        have : (U : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast le_of_lt h2A_gt_U
        linarith
      have hKA : (K : ℝ) ≤ (N : ℝ) / (A : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self N A
      calc (K : ℝ) ≤ (N : ℝ) / (A : ℝ) := hKA
        _ ≤ (N : ℝ) / ((U : ℝ) / 2) := div_le_div_of_nonneg_left (le_of_lt hNpos) (by positivity) hA_ge
        _ = 2 * ((N : ℝ) / (U : ℝ)) := by ring
        _ ≤ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) := by linarith
    have hAK_le : (A : ℝ) * (K : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_mul_le_self N A : A * K ≤ N)
    have hsq := norm_typeII_block_sq_le N U U A q a (by omega) hA_pos (by omega) hcop hdist b hb
    have hBeq : B = (Finset.Icc (U + 1) (N / U)).filter (fun m => A ≤ m ∧ m < 2 * A) := by
      ext m
      simp only [B, Finset.mem_filter, A, pow_succ]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩
    rw [← hBeq] at hsq
    have hlogK_le : 1 + Real.log ((max 1 K : ℕ) : ℝ) ≤ L := by
      have hleN : max 1 K ≤ N := max_le (by omega) (Nat.div_le_self N A)
      have := Real.log_le_log (by positivity) (by exact_mod_cast hleN : ((max 1 K : ℕ) : ℝ) ≤ (N : ℝ))
      simp only [L]; linarith
    have hlogq_le : 1 + Real.log (q : ℝ) ≤ L := by
      have := Real.log_le_log (by positivity) (by exact_mod_cast hqN : (q : ℝ) ≤ (N : ℝ))
      simp only [L]; linarith
    have h34_78 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hA_78 : (A : ℝ) ≤ 2 * (N : ℝ) ^ ((7 : ℝ) / 8) := by linarith
    have hK_78 : (K : ℝ) ≤ 4 * (N : ℝ) ^ ((7 : ℝ) / 8) := by linarith
    have hKq_le : ((K / q : ℕ) : ℝ) ≤ (K : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self K q
    have hKqA : ((K / q : ℕ) : ℝ) * (A : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) := by
      calc ((K / q : ℕ) : ℝ) * (A : ℝ) ≤ ((K : ℝ) / (q : ℝ)) * (A : ℝ) :=
            mul_le_mul_of_nonneg_right hKq_le (Nat.cast_nonneg _)
        _ = ((A : ℝ) * (K : ℝ)) / (q : ℝ) := by ring
        _ ≤ (N : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right hAK_le (by positivity)
        _ ≤ (N : ℝ) ^ ((7 : ℝ) / 8) := hNq_le
    have hKqq : ((K / q : ℕ) : ℝ) * (q : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self K q
    have hinner_le : (A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) *
        (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
        50 * (N : ℝ) ^ ((7 : ℝ) / 8) * L := by
      have h1 : ((((K / q : ℕ) : ℝ) + 1) * (3 * (A : ℝ) + 2 * (q : ℝ) * L)) =
          3 * (((K / q : ℕ) : ℝ) * (A : ℝ)) + 3 * (A : ℝ) +
          2 * (((K / q : ℕ) : ℝ) * (q : ℝ)) * L + 2 * (q : ℝ) * L := by ring
      have h2 : ((((K / q : ℕ) : ℝ) + 1) * (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))) ≤
          ((((K / q : ℕ) : ℝ) + 1) * (3 * (A : ℝ) + 2 * (q : ℝ) * L)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
      have h1L : (1 : ℝ) ≤ L := by linarith
      have h78_nn : 0 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) := by positivity
      nlinarith
    have hlog_le_L : Real.log (N : ℝ) ≤ L := by simp only [L]; linarith
    have hlogK_nn : 0 ≤ 1 + Real.log ((max 1 K : ℕ) : ℝ) := by
      have := Real.log_nonneg (by exact_mod_cast (le_max_left 1 K) : (1 : ℝ) ≤ ((max 1 K : ℕ) : ℝ))
      linarith
    have hfac12 : ((A : ℝ) * (Real.log (N : ℝ)) ^ 2) *
        ((K : ℝ) * (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3) ≤ (N : ℝ) * L ^ 5 := by
      have hlog2 : (Real.log (N : ℝ)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hlog_le_L 2
      have hlog3 : (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3 ≤ L ^ 3 :=
        pow_le_pow_left₀ hlogK_nn hlogK_le 3
      calc ((A : ℝ) * (Real.log (N : ℝ)) ^ 2) * ((K : ℝ) * (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3)
          = ((A : ℝ) * (K : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3) := by ring
        _ ≤ (N : ℝ) * (L ^ 2 * L ^ 3) :=
            mul_le_mul hAK_le (mul_le_mul hlog2 hlog3 (by positivity) (by positivity))
              (by positivity) (le_of_lt hNpos)
        _ = (N : ℝ) * L ^ 5 := by ring
    have hinner_nn : 0 ≤ (A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) *
        (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
      have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ))
      positivity
    have hrpow_sq : (N : ℝ) * (N : ℝ) ^ ((7 : ℝ) / 8) = ((N : ℝ) ^ ((15 : ℝ) / 16)) ^ 2 := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((15 : ℝ) / 16)) 2, ← Real.rpow_mul (le_of_lt hNpos)]
      have h1 : (N : ℝ) ^ ((1 : ℝ) + (7 : ℝ) / 8) = (N : ℝ) * (N : ℝ) ^ ((7 : ℝ) / 8) := by
        rw [Real.rpow_add hNpos, Real.rpow_one]
      rw [← h1]
      congr 1; norm_num
    have hsq_final : ‖∑ m ∈ B, (Λ m : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 ≤
        (23 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 3) ^ 2 := by
      calc ‖∑ m ∈ B, (Λ m : ℂ) *
            ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2
          ≤ (((A : ℝ) * (Real.log (N : ℝ)) ^ 2) * ((K : ℝ) * (1 + Real.log ((max 1 K : ℕ) : ℝ)) ^ 3)) *
            ((A : ℝ) + 2 * ((((K / q : ℕ) : ℝ) + 1) *
              (3 * (A : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))))) := hsq
        _ ≤ ((N : ℝ) * L ^ 5) * (50 * (N : ℝ) ^ ((7 : ℝ) / 8) * L) :=
            mul_le_mul hfac12 hinner_le hinner_nn (by positivity)
        _ = 50 * ((N : ℝ) * (N : ℝ) ^ ((7 : ℝ) / 8)) * L ^ 6 := by ring
        _ = 50 * ((N : ℝ) ^ ((15 : ℝ) / 16)) ^ 2 * L ^ 6 := by rw [hrpow_sq]
        _ ≤ 529 * ((N : ℝ) ^ ((15 : ℝ) / 16)) ^ 2 * L ^ 6 := by
            have : 0 ≤ ((N : ℝ) ^ ((15 : ℝ) / 16)) ^ 2 * L ^ 6 := by positivity
            linarith
        _ = (23 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 3) ^ 2 := by ring
    have hrhs_nn : 0 ≤ 23 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 3 := by positivity
    have habs := abs_le_of_sq_le_sq hsq_final hrhs_nn
    rwa [abs_of_nonneg (norm_nonneg _)] at habs

private lemma vaughan_S3_bound (N U q a : ℕ) (hN : 256 ≤ N) (hU : 4 ≤ U)
    (hq : 3 ≤ q) (hqN : q ≤ N) (hcop : Nat.Coprime a q)
    {α : ℝ} (hdist : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hlogN_ge1 : 1 ≤ Real.log (N : ℝ))
    (hNq_le : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8))
    (hq_le_rpow : (q : ℝ) ≤ 2 * (N : ℝ) ^ ((7 : ℝ) / 8))
    (hNU_le : (N : ℝ) / (U : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4)) :
    let F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (μ m : ℝ) else 0, by simp⟩
    let F' : ArithmeticFunction ℝ := Λ - F
    let G' : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) - G
    ‖∑ m ∈ Finset.Icc 1 N, (((F' * (G' * (ζ : ArithmeticFunction ℝ))) m : ℝ) : ℂ) * e ((m : ℝ) * α)‖ ≤
      69 * (N : ℝ) ^ ((15 : ℝ) / 16) * (1 + Real.log (N : ℝ)) ^ 4 := by
  intro F G F' G'
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hF'_apply : ∀ m : ℕ, F' m = Λ m - if m ≤ U then Λ m else 0 := fun _ => rfl
  have hG'_apply : ∀ m : ℕ, G' m = (μ m : ℝ) - if m ≤ U then (μ m : ℝ) else 0 := fun _ => rfl
  set b : ℕ → ℝ := fun k => (G' * (ζ : ArithmeticFunction ℝ)) k
  have hb : ∀ k : ℕ, |b k| ≤ (k.divisors.card : ℝ) := by
    intro k
    simp only [b, ArithmeticFunction.mul_apply]
    calc |∑ x ∈ k.divisorsAntidiagonal, G' x.1 * (ζ : ArithmeticFunction ℝ) x.2|
        ≤ ∑ x ∈ k.divisorsAntidiagonal, |G' x.1 * (ζ : ArithmeticFunction ℝ) x.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ k.divisorsAntidiagonal, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx2_ne : x.2 ≠ 0 := by
            intro h0
            have h1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
            have h2 := (Nat.mem_divisorsAntidiagonal.mp hx).2
            rw [h0, mul_zero] at h1; omega
          rw [abs_mul]
          have hzeta : |(ζ : ArithmeticFunction ℝ) x.2| = 1 := by simp [hx2_ne]
          rw [hzeta, mul_one, hG'_apply]
          split_ifs
          · simp
          · rw [sub_zero]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := x.1)
      _ = (k.divisorsAntidiagonal.card : ℝ) := by simp
      _ = (k.divisors.card : ℝ) := by
          have hcard_eq : k.divisorsAntidiagonal.card = k.divisors.card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x hx
              rw [Nat.mem_divisorsAntidiagonal] at hx
              exact Nat.mem_divisors.mpr ⟨⟨x.2, hx.1.symm⟩, hx.2⟩
            · intro x1 hx1 x2 hx2 heq
              rw [Nat.mem_divisorsAntidiagonal] at hx1 hx2
              have hpos : 0 < x1.1 := Nat.pos_of_ne_zero fun h => by
                rw [h, zero_mul] at hx1; exact hx1.2 hx1.1.symm
              have h2 : x1.2 = x2.2 := Nat.eq_of_mul_eq_mul_left hpos (by rw [hx1.1, ← hx2.1, heq])
              exact Prod.ext heq h2
            · intro d hd
              rw [Nat.mem_divisors] at hd
              exact ⟨(d, k / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd.1, hd.2⟩, rfl⟩
          exact_mod_cast hcard_eq
  have hb_zero : ∀ k : ℕ, k ≤ U → b k = 0 := by
    intro k hk
    simp only [b, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hne := (Nat.mem_divisorsAntidiagonal.mp hx).2
    have hx2 : 1 ≤ x.2 := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
    have hx1 : x.1 ≤ U := by nlinarith
    rw [hG'_apply, if_pos hx1, sub_self, zero_mul]
  rw [sum_mul_exp N F' (G' * (ζ : ArithmeticFunction ℝ)) α]
  have hcut : ∑ m ∈ Finset.Icc 1 N, (F' m : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α) =
      ∑ m ∈ Finset.Icc (U + 1) (N / U), (Λ m : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α) := by
    have hsub : Finset.Icc (U + 1) (N / U) ⊆ Finset.Icc 1 N := by
      intro m hm; simp only [Finset.mem_Icc] at hm ⊢
      exact ⟨by omega, le_trans hm.2 (Nat.div_le_self N U)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hgt : ¬(m ≤ U) := by have := (Finset.mem_Icc.mp hm).1; omega
      rw [hF'_apply, if_neg hgt, sub_zero]
    · intro m hm hnot
      simp only [Finset.mem_Icc] at hm hnot
      by_cases hmU : m ≤ U
      · rw [hF'_apply, if_pos hmU, sub_self, Complex.ofReal_zero, zero_mul]
      · have hNU : N / U < m := by omega
        have hNm : N / m ≤ U := by
          by_contra hgt
          have h1 : U + 1 ≤ N / m := by omega
          have h2 : m * (U + 1) ≤ N := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le hm.1).mp h1
          have h3 : m ≤ N / U := (Nat.le_div_iff_mul_le (by omega : 0 < U)).mpr (by nlinarith)
          omega
        have hzero : ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [hb_zero k (le_trans (Finset.mem_Icc.mp hk).2 hNm)]; simp
        rw [hzero, mul_zero]
  rw [hcut]
  set B : ℕ → Finset ℕ := fun j =>
    (Finset.Icc (U + 1) (N / U)).filter (fun m => 2 ^ j ≤ m ∧ m < 2 ^ (j + 1))
  have hdyad : ∑ m ∈ Finset.Icc (U + 1) (N / U), (Λ m : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α) =
      ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ m ∈ B j, (Λ m : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext m
      simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter]
      constructor
      · intro hm
        have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hmN : m ≤ N := le_trans (Finset.mem_Icc.mp hm).2 (Nat.div_le_self N U)
        refine ⟨Nat.log 2 m, ?_, hm, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by norm_num) m⟩
        have : Nat.log 2 m ≤ Nat.log 2 N := Nat.log_mono_right hmN
        omega
      · rintro ⟨_, _, hm, _⟩; exact hm
    · intro j1 _ j2 _ hne
      change Disjoint (B j1) (B j2)
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [B, Finset.mem_filter] at hm1 hm2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  rw [hdyad]
  have hcnt : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * L := by
    have := nat_log_two_le_two_mul_log N (by omega)
    push_cast; simp only [L]; linarith
  calc ‖∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ m ∈ B j, (Λ m : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α)‖
      ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ‖∑ m ∈ B j, (Λ m : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N / m), (b k : ℂ) * e (((m * k : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 N + 1), (23 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 3) :=
        Finset.sum_le_sum fun j _ =>
          vaughan_S3_block_bound N U q a j hN hU hq hqN hcop hdist hlogN_ge1 hNq_le hq_le_rpow hNU_le b hb
    _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * (23 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 3) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (3 * L) * (23 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 3) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = 69 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 := by ring

private lemma vaughan_minor_bound (n : ℕ) (hn : 128 ≤ n) (α : ℝ) (q a : ℕ)
    (hQ2_lt : Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))) < q)
    (hq_le : q ≤ (2 * n) / Nat.sqrt (Nat.sqrt (Nat.sqrt (2 * n))))
    (hcop : Nat.Coprime a q)
    (hdist : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)‖ ≤
      120 * ((2 * n : ℕ) : ℝ) ^ ((15 : ℝ) / 16) * (1 + Real.log ((2 * n : ℕ) : ℝ)) ^ 4 := by
  set N : ℕ := 2 * n
  set Q2 : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  set U : ℕ := Nat.sqrt (Nat.sqrt N)
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hN256 : 256 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hL_ge2 : 2 ≤ L := by simp only [L]; linarith
  have hQ2_ge2 : 2 ≤ Q2 := by
    simp only [Q2]
    have h1 : 16 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    have h2 : 4 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hq_ge3 : 3 ≤ q := by omega
  have hq_le_N : q ≤ N := le_trans hq_le (Nat.div_le_self N Q2)
  have hU_ge4 : 4 ≤ U := by
    simp only [U]
    have h1 : 16 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hU_le_N : U ≤ N := le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)
  have hQ2_succ8 : N < (Q2 + 1) ^ 8 := by
    set s1 := Nat.sqrt N
    set s2 := Nat.sqrt s1
    have h3 : s2 < (Q2 + 1) ^ 2 := by simpa [sq, Q2] using Nat.lt_succ_sqrt s2
    have h2 : s1 < (s2 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt s1
    have h1 : N < (s1 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
    have h2' : s1 < (Q2 + 1) ^ 4 := by
      have : s2 + 1 ≤ (Q2 + 1) ^ 2 := by omega
      calc s1 < (s2 + 1) ^ 2 := h2
        _ ≤ ((Q2 + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left this 2
        _ = (Q2 + 1) ^ 4 := by ring
    have h1' : s1 + 1 ≤ (Q2 + 1) ^ 4 := by omega
    calc N < (s1 + 1) ^ 2 := h1
      _ ≤ ((Q2 + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left h1' 2
      _ = (Q2 + 1) ^ 8 := by ring
  have hU_succ4 : N < (U + 1) ^ 4 := by
    set s1 := Nat.sqrt N
    have h2 : s1 < (U + 1) ^ 2 := by simpa [sq, U] using Nat.lt_succ_sqrt s1
    have h1 : N < (s1 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
    have h1' : s1 + 1 ≤ (U + 1) ^ 2 := by omega
    calc N < (s1 + 1) ^ 2 := h1
      _ ≤ ((U + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1' 2
      _ = (U + 1) ^ 4 := by ring
  have hU_pow4_le : U ^ 4 ≤ N := by
    set s1 := Nat.sqrt N
    have h2 : U ^ 2 ≤ s1 := by simpa [sq, U] using Nat.sqrt_le s1
    have h1 : s1 ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    calc U ^ 4 = (U ^ 2) ^ 2 := by ring
      _ ≤ s1 ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ N := h1
  have hU2_le_N : U * U ≤ N := by
    have : U * U ≤ U ^ 4 := by nlinarith
    omega
  have hq_ge_rpow : (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ) := by
    have hN_le_q8 : (N : ℝ) ≤ (q : ℝ) ^ 8 := by
      have : N ≤ q ^ 8 := le_trans (le_of_lt hQ2_succ8) (Nat.pow_le_pow_left (by omega) 8)
      exact_mod_cast this
    have h1 := Real.rpow_le_rpow (le_of_lt hNpos) hN_le_q8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h2 : ((q : ℝ) ^ 8) ^ ((1 : ℝ) / 8) = (q : ℝ) := by
      rw [← Real.rpow_natCast (q : ℝ) 8, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    rwa [h2] at h1
  have hNq_le : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) := by
    calc (N : ℝ) / (q : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 8) :=
          div_le_div_of_nonneg_left (le_of_lt hNpos) (by positivity) hq_ge_rpow
      _ = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 8) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (1 - (1 : ℝ) / 8) := (Real.rpow_sub hNpos _ _).symm
      _ = (N : ℝ) ^ ((7 : ℝ) / 8) := by norm_num
  have hQ2_ge_rpow : (N : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (Q2 : ℝ) := by
    have hN_le : (N : ℝ) ≤ (2 * (Q2 : ℝ)) ^ 8 := by
      have : N ≤ (2 * Q2) ^ 8 := le_trans (le_of_lt hQ2_succ8) (Nat.pow_le_pow_left (by omega) 8)
      exact_mod_cast this
    have h1 := Real.rpow_le_rpow (le_of_lt hNpos) hN_le (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h2 : ((2 * (Q2 : ℝ)) ^ 8) ^ ((1 : ℝ) / 8) = 2 * (Q2 : ℝ) := by
      rw [← Real.rpow_natCast (2 * (Q2 : ℝ)) 8, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h2] at h1; linarith
  have hq_le_rpow : (q : ℝ) ≤ 2 * (N : ℝ) ^ ((7 : ℝ) / 8) := by
    have hQ2_pos : (0 : ℝ) < (Q2 : ℝ) := by positivity
    have h1 : (q : ℝ) ≤ (N : ℝ) / (Q2 : ℝ) := by
      rw [le_div_iff₀ hQ2_pos]
      exact_mod_cast le_trans (Nat.mul_le_mul_right Q2 hq_le) (Nat.div_mul_le_self N Q2)
    calc (q : ℝ) ≤ (N : ℝ) / (Q2 : ℝ) := h1
      _ ≤ (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 8) / 2) :=
          div_le_div_of_nonneg_left (le_of_lt hNpos) (by positivity) hQ2_ge_rpow
      _ = 2 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 8)) := by rw [Real.rpow_one]; ring
      _ = 2 * (N : ℝ) ^ ((7 : ℝ) / 8) := by rw [← Real.rpow_sub hNpos]; norm_num
  have hU_le_rpow : (U : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hU_pow4_le : (U : ℝ) ^ 4 ≤ (N : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((U : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = (U : ℝ) := by
      rw [← Real.rpow_natCast (U : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    rwa [h2] at h1
  have hU2_le_rpow : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : ((U * U : ℕ) : ℝ) = (U : ℝ) * (U : ℝ) := by push_cast; rfl
    rw [h1]
    calc (U : ℝ) * (U : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul hU_le_rpow hU_le_rpow (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / 4) := (Real.rpow_add hNpos _ _).symm
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
  have hU_ge_rpow : (N : ℝ) ^ ((1 : ℝ) / 4) / 2 ≤ (U : ℝ) := by
    have hN_le : (N : ℝ) ≤ (2 * (U : ℝ)) ^ 4 := by
      have : N ≤ (2 * U) ^ 4 := le_trans (le_of_lt hU_succ4) (Nat.pow_le_pow_left (by omega) 4)
      exact_mod_cast this
    have h1 := Real.rpow_le_rpow (le_of_lt hNpos) hN_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((2 * (U : ℝ)) ^ 4) ^ ((1 : ℝ) / 4) = 2 * (U : ℝ) := by
      rw [← Real.rpow_natCast (2 * (U : ℝ)) 4, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h2] at h1; linarith
  have hNU_le : (N : ℝ) / (U : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    calc (N : ℝ) / (U : ℝ) ≤ (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4) / 2) :=
          div_le_div_of_nonneg_left (le_of_lt hNpos) (by positivity) hU_ge_rpow
      _ = 2 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)) := by rw [Real.rpow_one]; ring
      _ = 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_sub hNpos]; norm_num
  have hstrip : ‖(∑ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)) -
      (∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * e ((m : ℝ) * α))‖ ≤
      10 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 := by
    have hs := norm_stripping_le n (by omega) α
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
        have : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
        exact_mod_cast this
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h3 : ((Nat.sqrt N : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = (Nat.sqrt N : ℝ) := by
        rw [← Real.rpow_natCast (Nat.sqrt N : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      rwa [h3] at h2
    have hlog2_le : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * L := by
      have := nat_log_two_le_two_mul_log N (by omega)
      push_cast; simp only [L]; linarith
    have h4_le : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have : (4 : ℝ) ≤ (Nat.sqrt N : ℝ) := by
        exact_mod_cast (Nat.le_sqrt.mpr (by omega) : 4 ≤ Nat.sqrt N)
      linarith
    have hcoef : ((3 * Nat.sqrt N + 4 + Nat.sqrt N * (Nat.log 2 N + 1) : ℕ) : ℝ) ≤
        6 * (N : ℝ) ^ ((1 : ℝ) / 2) * L := by
      push_cast
      have hprod : (Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (2 * L) :=
        mul_le_mul hsqrt_le (by exact_mod_cast hlog2_le) (by positivity) (by positivity)
      nlinarith
    have hhalf_le : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hlog_le_L : Real.log (N : ℝ) ≤ L := by simp only [L]; linarith
    calc ‖(∑ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)) -
          (∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * e ((m : ℝ) * α))‖
        ≤ ((3 * Nat.sqrt N + 4 + Nat.sqrt N * (Nat.log 2 N + 1) : ℕ) : ℝ) * Real.log (N : ℝ) := hs
      _ ≤ (6 * (N : ℝ) ^ ((1 : ℝ) / 2) * L) * L :=
          mul_le_mul hcoef hlog_le_L (by linarith) (by positivity)
      _ = 6 * (N : ℝ) ^ ((1 : ℝ) / 2) * L ^ 2 := by ring
      _ ≤ 10 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 := by
          have : 0 ≤ (N : ℝ) ^ ((15 : ℝ) / 16) := by positivity
          have : 0 ≤ L ^ 2 := sq_nonneg L
          nlinarith
  set F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
  set G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (μ m : ℝ) else 0, by simp⟩
  set F' : ArithmeticFunction ℝ := Λ - F
  set G' : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) - G
  have hvaugh : Λ = F + G * ArithmeticFunction.log - (F * G) * (ζ : ArithmeticFunction ℝ) +
      F' * (G' * (ζ : ArithmeticFunction ℝ)) := vaughan_decomp U U
  set S0 : ℂ := ∑ m ∈ Finset.Icc 1 N, (F m : ℂ) * e ((m : ℝ) * α)
  set S1 : ℂ := ∑ m ∈ Finset.Icc 1 N, (((G * ArithmeticFunction.log) m : ℝ) : ℂ) * e ((m : ℝ) * α)
  set S2 : ℂ := ∑ m ∈ Finset.Icc 1 N, ((((F * G) * (ζ : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * e ((m : ℝ) * α)
  set S3 : ℂ := ∑ m ∈ Finset.Icc 1 N, (((F' * (G' * (ζ : ArithmeticFunction ℝ))) m : ℝ) : ℂ) * e ((m : ℝ) * α)
  have hS_eq : ∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * e ((m : ℝ) * α) = S0 + S1 - S2 + S3 := by
    have hpt : ∀ m : ℕ, (Λ m : ℂ) * e ((m : ℝ) * α) =
        (F m : ℂ) * e ((m : ℝ) * α) +
        (((G * ArithmeticFunction.log) m : ℝ) : ℂ) * e ((m : ℝ) * α) -
        ((((F * G) * (ζ : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * e ((m : ℝ) * α) +
        (((F' * (G' * (ζ : ArithmeticFunction ℝ))) m : ℝ) : ℂ) * e ((m : ℝ) * α) := by
      intro m
      have hval : Λ m = F m + (G * ArithmeticFunction.log) m -
          ((F * G) * (ζ : ArithmeticFunction ℝ)) m + (F' * (G' * (ζ : ArithmeticFunction ℝ))) m := by
        have h := congrArg (fun fn : ArithmeticFunction ℝ => fn m) hvaugh
        exact h
      rw [hval]
      push_cast
      ring
    simp only [S0, S1, S2, S3]
    rw [Finset.sum_congr rfl fun m _ => hpt m]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hTypeI := vaughan_typeI_sum_bound N U q a hN256 hU_ge4 hU2_le_N hq_ge3 hq_le_N hcop hdist
    hNq_le hq_le_rpow hU2_le_rpow
  have hS0 : ‖S0‖ ≤ (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 :=
    vaughan_S0_bound N U hN256 hU_le_N hU_le_rpow α
  have hS1 : ‖S1‖ ≤ 25 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 :=
    vaughan_S1_bound N U hN256 hU_ge4 hU_le_N α hlogN_ge1 hTypeI
  have hS2 : ‖S2‖ ≤ 15 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 :=
    vaughan_S2_bound N U hN256 hU2_le_N α hlogN_ge1 hTypeI
  have hS3 : ‖S3‖ ≤ 69 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 :=
    vaughan_S3_bound N U q a hN256 hU_ge4 hq_ge3 hq_le_N hcop hdist hlogN_ge1 hNq_le hq_le_rpow hNU_le
  have hS_tot : ‖∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * e ((m : ℝ) * α)‖ ≤
      110 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 := by
    rw [hS_eq]
    calc ‖S0 + S1 - S2 + S3‖
        ≤ ‖S0 + S1 - S2‖ + ‖S3‖ := norm_add_le _ _
      _ ≤ ‖S0 + S1‖ + ‖S2‖ + ‖S3‖ := by linarith [norm_sub_le (S0 + S1) S2]
      _ ≤ ‖S0‖ + ‖S1‖ + ‖S2‖ + ‖S3‖ := by linarith [norm_add_le S0 S1]
      _ ≤ 110 * (N : ℝ) ^ ((15 : ℝ) / 16) * L ^ 4 := by linarith
  have htri : ‖∑ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)‖ ≤
      ‖(∑ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)) -
        (∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * e ((m : ℝ) * α))‖ +
      ‖∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * e ((m : ℝ) * α)‖ := by
    have := norm_add_le
      ((∑ p ∈ bulkPrimes n, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)) -
        (∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * e ((m : ℝ) * α)))
      (∑ m ∈ Finset.Icc 1 N, (Λ m : ℂ) * e ((m : ℝ) * α))
    simpa [sub_add_cancel] using this
  linarith

private lemma eventually_log4_le_rpow :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      128 ≤ n ∧
      120 * (1 + Real.log ((2 * n : ℕ) : ℝ)) ^ 4 ≤ ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 64) := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 256)) Filter.atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 256 by norm_num)).tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ ((1 : ℝ) / 256)) Filter.atTop (𝓝 0) := by
    have hr := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 256 by norm_num)
    exact tendsto_const_nhds.div_atTop hr
  have hsum : Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ ((1 : ℝ) / 256)) Filter.atTop (𝓝 0) := by
    have hadd := h1.add h0
    rw [add_zero] at hadd
    refine hadd.congr fun x => by ring
  have hpow4 : Tendsto (fun x : ℝ => ((1 + Real.log x) / x ^ ((1 : ℝ) / 256)) ^ 4) Filter.atTop (𝓝 0) := by
    have := hsum.pow 4
    simpa using this
  have hmul : Tendsto (fun x : ℝ => 120 * ((1 + Real.log x) / x ^ ((1 : ℝ) / 256)) ^ 4) Filter.atTop (𝓝 0) := by
    have := hpow4.const_mul (120 : ℝ)
    simpa using this
  have h2n : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine ⟨M, fun n hn => ?_⟩
    have : (M : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * n)
    linarith
  have hcomp := hmul.comp h2n
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hcomp) 1 zero_lt_one
  refine ⟨max 128 N₁, fun n hn => ⟨le_trans (le_max_left 128 N₁) hn, ?_⟩⟩
  have hdist := hN₁ n (le_trans (le_max_right 128 N₁) hn)
  have hN128 : 128 ≤ n := le_trans (le_max_left 128 N₁) hn
  have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hlog_nn : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
  have hnn : 0 ≤ 120 * ((1 + Real.log ((2 * n : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) ^ 4 := by
    positivity
  rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
  have hrpow4 : (((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) ^ 4 = ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 64) := by
    rw [← Real.rpow_natCast (((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) 4, ← Real.rpow_mul (le_of_lt hNpos)]
    norm_num
  rw [div_pow, hrpow4] at hdist
  have hpos64 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 64) := by positivity
  have hle1 : 120 * ((1 + Real.log ((2 * n : ℕ) : ℝ)) ^ 4 / ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 64)) ≤ 1 :=
    le_of_lt hdist
  rw [mul_div_assoc', div_le_one hpos64] at hle1
  exact hle1

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1.H2 := by
  obtain ⟨N₀, hN₀⟩ := OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2.eventually_log4_le_rpow
  refine ⟨N₀, fun n hn α q a hQ2_lt hq_le hcop hdist => ?_⟩
  rcases hN₀ n hn with ⟨h128, hlog4⟩
  change (∑ p ∈ OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2.bulkPrimes n,
      Real.log (p : ℝ) * Real.cos (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 +
    (∑ p ∈ OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2.bulkPrimes n,
      Real.log (p : ℝ) * Real.sin (2 * Real.pi * ((p : ℝ) - (n : ℝ)) * α)) ^ 2 ≤
    ((2 * n : ℕ) : ℝ) ^ ((61 : ℝ) / 32)
  rw [OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2.bulkEnergy_eq_norm_sq n α]
  have hv := OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2.vaughan_minor_bound n h128 α q a hQ2_lt hq_le hcop hdist
  have hNpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hnorm_le : ‖∑ p ∈ OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2.bulkPrimes n,
      (Real.log (p : ℝ) : ℂ) * OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2.e ((p : ℝ) * α)‖ ≤
      ((2 * n : ℕ) : ℝ) ^ ((61 : ℝ) / 64) := by
    calc ‖∑ p ∈ OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2.bulkPrimes n,
          (Real.log (p : ℝ) : ℂ) * OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H2.e ((p : ℝ) * α)‖
        ≤ 120 * ((2 * n : ℕ) : ℝ) ^ ((15 : ℝ) / 16) * (1 + Real.log ((2 * n : ℕ) : ℝ)) ^ 4 := hv
      _ = ((2 * n : ℕ) : ℝ) ^ ((15 : ℝ) / 16) * (120 * (1 + Real.log ((2 * n : ℕ) : ℝ)) ^ 4) := by ring
      _ ≤ ((2 * n : ℕ) : ℝ) ^ ((15 : ℝ) / 16) * ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 64) :=
          mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = ((2 * n : ℕ) : ℝ) ^ ((15 : ℝ) / 16 + (1 : ℝ) / 64) := (Real.rpow_add hNpos _ _).symm
      _ = ((2 * n : ℕ) : ℝ) ^ ((61 : ℝ) / 64) := by norm_num
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hrpow_sq : (((2 * n : ℕ) : ℝ) ^ ((61 : ℝ) / 64)) ^ 2 = ((2 * n : ℕ) : ℝ) ^ ((61 : ℝ) / 32) := by
    rw [← Real.rpow_natCast (((2 * n : ℕ) : ℝ) ^ ((61 : ℝ) / 64)) 2, ← Real.rpow_mul (le_of_lt hNpos)]
    norm_num
  rwa [hrpow_sq] at hsq
