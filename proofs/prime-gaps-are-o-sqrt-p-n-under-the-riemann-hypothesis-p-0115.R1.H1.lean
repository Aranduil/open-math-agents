import OMAReductions.R_prime_gaps_are_o_sqrt_p_n_under_the_riemann_hypothesis_p_0115_R1
import Mathlib

namespace OMA.P_prime_gaps_R1_H1

section Part1
open Finset Filter Topology Real

private def primesUpTo (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter Nat.Prime

private noncomputable def sieveV (n : ℕ) : ℝ :=
  ∏ p ∈ primesUpTo n, (1 - 1 / (p : ℝ))

private lemma mem_primesUpTo {n p : ℕ} : p ∈ primesUpTo n ↔ p.Prime ∧ p ≤ n := by
  simp only [primesUpTo, mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨hp, hle⟩, fun ⟨hp, hle⟩ => ⟨⟨hp.two_le, hle⟩, hp⟩⟩

private lemma primesUpTo_mono {a b : ℕ} (h : a ≤ b) : primesUpTo a ⊆ primesUpTo b := by
  intro p hp
  rw [mem_primesUpTo] at hp ⊢
  exact ⟨hp.1, hp.2.trans h⟩

private lemma primesUpTo_succ (n : ℕ) :
    primesUpTo (n + 1) =
      if (n + 1).Prime then insert (n + 1) (primesUpTo n) else primesUpTo n := by
  split_ifs with hp
  · ext p
    simp only [mem_primesUpTo, mem_insert]
    constructor
    · rintro ⟨hpp, hle⟩
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact Or.inr ⟨hpp, Nat.lt_succ_iff.mp hlt⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hpp, hle⟩)
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hpp, hle.trans (Nat.le_succ n)⟩
  · ext p
    simp only [mem_primesUpTo]
    constructor
    · rintro ⟨hpp, hle⟩
      refine ⟨hpp, Nat.lt_succ_iff.mp (lt_of_le_of_ne hle ?_)⟩
      rintro rfl; exact hp hpp
    · rintro ⟨hpp, hle⟩
      exact ⟨hpp, hle.trans (Nat.le_succ n)⟩

private lemma sieveV_pos (n : ℕ) : 0 < sieveV n := by
  unfold sieveV
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.two_le
  have hlt : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

private lemma sieveV_le_one (n : ℕ) : sieveV n ≤ 1 := by
  unfold sieveV
  refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.two_le
    have hle : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.pos
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith

private lemma sieveV_succ (n : ℕ) :
    sieveV (n + 1) =
      if (n + 1).Prime then (1 - 1 / ((n + 1 : ℕ) : ℝ)) * sieveV n else sieveV n := by
  unfold sieveV
  rw [primesUpTo_succ]
  split_ifs with hp
  · have hnot : n + 1 ∉ primesUpTo n := by
      rw [mem_primesUpTo]; omega
    rw [Finset.prod_insert hnot]
  · rfl

private lemma sieveV_antitone : Antitone sieveV := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [sieveV_succ]
  split_ifs with hp
  · have hp0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle : 1 - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    exact mul_le_of_le_one_left (sieveV_pos n).le hle
  · exact le_rfl

private lemma sieveV_telescope {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ primesUpTo b \ primesUpTo a, sieveV (p - 1) / (p : ℝ) = sieveV a - sieveV b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hsub : primesUpTo a ⊆ primesUpTo b := primesUpTo_mono hab'
      rw [primesUpTo_succ, sieveV_succ]
      split_ifs with hp
      · have hnot : b + 1 ∉ primesUpTo b := by rw [mem_primesUpTo]; omega
        have hnota : b + 1 ∉ primesUpTo a := fun h => hnot (hsub h)
        have hins : insert (b + 1) (primesUpTo b) \ primesUpTo a =
            insert (b + 1) (primesUpTo b \ primesUpTo a) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hna⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hna⟩
          · rintro (rfl | ⟨hx, hna⟩)
            · exact ⟨Or.inl rfl, hnota⟩
            · exact ⟨Or.inr hx, hna⟩
        rw [hins, Finset.sum_insert (fun h => hnot (Finset.mem_sdiff.mp h).1), ih hab']
        simp only [Nat.add_sub_cancel]
        ring
      · exact ih hab'

private lemma log_factorial_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
  constructor
  · induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ k =>
        have hk1 : 1 ≤ k + 1 := by omega
        have hih := ih hk1
        have hfac : (((k + 2).factorial : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * (((k + 1).factorial : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_succ (k + 1)
        rw [hfac, Real.log_mul (by positivity) (by positivity)]
        have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        have hlog_step : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
          have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hpos1.ne']; ring
          linarith
        rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog_step
        have hmul : ((k + 1 : ℕ) : ℝ) * (Real.log (k + 2 : ℕ) - Real.log (k + 1 : ℕ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hlog_step hpos1.le
          rwa [mul_one_div_cancel hpos1.ne'] at this
        have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hkk : (k + 1 + 1 : ℕ) = k + 2 := rfl
        rw [hkk]
        have hmul_eq : ((k + 2 : ℕ) : ℝ) * Real.log (k + 2 : ℕ) =
            (((k + 1 : ℕ) : ℝ) + 1) * Real.log (k + 2 : ℕ) :=
          congrArg (· * Real.log (k + 2 : ℕ)) hcast
        linarith
  · have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    calc Real.log (n.factorial : ℝ)
        ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos hle
      _ = (n : ℝ) * Real.log n := Real.log_pow (n : ℝ) n

private lemma sum_log_div_sq_le (n : ℕ) :
    ∑ p ∈ primesUpTo n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : primesUpTo n ⊆ Finset.Icc 2 n := Finset.filter_subset _ _
  have hterm : ∀ k ∈ Finset.Icc 2 n,
      Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      positivity
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hsq_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsq_km1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hkm1_pos
    have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have h1 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hk_pos.le]
      have h2 := Real.log_le_sub_one_of_pos hsq_k
      linarith
    have hkm1_ge : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hstep1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hk_pos (by linarith)) (mul_pos hk_pos hsq_k)]
      have hsq2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      have h1 : Real.log (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
          (2 * Real.sqrt (k : ℝ)) * ((k : ℝ) * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog_le (by positivity)
      have h2 : (2 * Real.sqrt (k : ℝ)) * ((k : ℝ) * Real.sqrt (k : ℝ)) = 2 * (k : ℝ) ^ 2 := by
        nlinarith [hsq2]
      have h3 : 2 * (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) * ((k : ℝ) - 1)) := by
        nlinarith [hkm1_ge, hk_pos]
      linarith
    have hstep2 : 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
      have hdiff_eq : 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
          1 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
        have hsq_diff : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hkm1_pos.le, hcast]; ring
        have hne : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hsq_k.ne', hsq_km1.ne', hne]
        nlinarith [hsq_diff]
      rw [hdiff_eq]
      have hsq_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by rw [hcast]; linarith)
      have hden_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by
        have h1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          calc Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)
              ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_right hsq_le hsq_k.le
            _ = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        have h2 : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by linarith
        nlinarith [mul_nonneg hsq_km1.le hsq_k.le]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hstep1.trans hstep2
  have hsum_le : ∑ p ∈ primesUpTo n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ k ∈ Finset.Icc 2 n, 8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_).trans
      (Finset.sum_le_sum hterm)
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hden0 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    exact div_nonneg hlog0 hden0
  have htelesc : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 2 m, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
        1 - 1 / Real.sqrt (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ r =>
        have hr1 : 1 ≤ r + 1 := by omega
        have hIcc : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hr1]
        rw [show r + 2 - 1 = r + 1 by omega]
        ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : primesUpTo 0 = ∅ := by
      ext p; rw [mem_primesUpTo]
      exact ⟨fun ⟨hp, hle⟩ => absurd hle (by have := hp.two_le; omega), fun h => absurd h (Finset.notMem_empty p)⟩
    rw [hempty, Finset.sum_empty]; norm_num
  · rw [← Finset.mul_sum, htelesc n hn] at hsum_le
    have hnn : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by positivity
    linarith

/-- Mertens' First Theorem with explicit constant `9`. -/
private lemma mertens_first (n : ℕ) (hn : 2 ≤ n) :
    |∑ p ∈ primesUpTo n, Real.log p / (p : ℝ) - Real.log n| ≤ 9 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Exact Legendre formula: log (n!) = ∑_{p ≤ n} padicValNat p (n!) * log p
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hpf_eq : n.factorial.primeFactors = primesUpTo n := by
    ext p
    simp only [Nat.mem_primeFactors, mem_primesUpTo, ne_eq, hfac_ne, not_false_eq_true, and_true]
    exact ⟨fun ⟨hp, hdvd⟩ => ⟨hp, (hp.dvd_factorial.mp hdvd)⟩,
      fun ⟨hp, hle⟩ => ⟨hp, hp.dvd_factorial.mpr hle⟩⟩
  have hleg : Real.log (n.factorial : ℝ) =
      ∑ p ∈ primesUpTo n, (padicValNat p n.factorial : ℝ) * Real.log p := by
    have hprod : (n.factorial : ℕ) = ∏ p ∈ primesUpTo n, p ^ (n.factorial.factorization p) := by
      rw [← hpf_eq]
      exact (Nat.prod_factorization_pow_eq_self hfac_ne).symm
    have hprodR : (n.factorial : ℝ) = ∏ p ∈ primesUpTo n, ((p : ℝ) ^ (n.factorial.factorization p)) := by
      exact_mod_cast hprod
    rw [hprodR, Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (mem_primesUpTo.mp hp).1.ne_zero))]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime := (mem_primesUpTo.mp hp).1
    rw [Real.log_pow, Nat.factorization_def n.factorial hp_prime]
  -- Bounds on padicValNat p (n!) for each prime p ≤ n
  have hval_bounds : ∀ p ∈ primesUpTo n,
      (n : ℝ) / p - 1 ≤ (padicValNat p n.factorial : ℝ) ∧
      (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp_prime := (mem_primesUpTo.mp hp).1
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hlog_lt : Nat.log p n < n + 1 := by
      calc Nat.log p n ≤ n := Nat.log_le_self p n
        _ < n + 1 := Nat.lt_succ_self n
    have hpad := padicValNat_factorial (p := p) (n := n) (b := n + 1) hlog_lt
    have hpadR : (padicValNat p n.factorial : ℝ) = ∑ k ∈ Finset.Ico 1 (n + 1), ((n / p ^ k : ℕ) : ℝ) := by
      exact_mod_cast hpad
    have h1_mem : 1 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    constructor
    · have hle1 : ((n / p : ℕ) : ℝ) ≤ (padicValNat p n.factorial : ℝ) := by
        rw [hpadR]
        have := Finset.single_le_sum (f := fun k => ((n / p ^ k : ℕ) : ℝ))
          (fun _ _ => Nat.cast_nonneg _) h1_mem
        simpa using this
      have hdiv_lb : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hdm : (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.div_add_mod n p
        have hmod : ((n % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt n hp_prime.pos
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; linarith
      linarith
    · have hsplit : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      rw [hpadR, hsplit, Finset.sum_insert (by simp), pow_one]
      have hfirst : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := by
        rw [le_div_iff₀ hp_pos]
        exact_mod_cast Nat.div_mul_le_self n p
      have hrest : ∑ k ∈ Finset.Ico 2 (n + 1), ((n / p ^ k : ℕ) : ℝ) ≤
          (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hle_div : ∑ k ∈ Finset.Ico 2 (n + 1), ((n / p ^ k : ℕ) : ℝ) ≤
            ∑ k ∈ Finset.Ico 2 (n + 1), (n : ℝ) * (1 / (p : ℝ)) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp_pos k)]
          exact_mod_cast Nat.div_mul_le_self n (p ^ k)
        refine hle_div.trans ?_
        rw [← Finset.mul_sum]
        have hgeom : ∑ k ∈ Finset.Ico 2 (n + 1), (1 / (p : ℝ)) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hr_lt : (1 / (p : ℝ)) < 1 := by rw [div_lt_one hp_pos]; linarith
          have hsub_ne : (1 / (p : ℝ)) - 1 ≠ 0 := by linarith
          have hsum_eq : ∑ k ∈ Finset.Ico 2 (n + 1), (1 / (p : ℝ)) ^ k =
              (1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (n - 1), (1 / (p : ℝ)) ^ j := by
            have hbi : ∑ j ∈ Finset.range (n - 1), (1 / (p : ℝ)) ^ (j + 2) =
                ∑ k ∈ Finset.Ico 2 (n + 1), (1 / (p : ℝ)) ^ k := by
              refine Finset.sum_bij (fun j _ => j + 2) (fun j hj => ?_) (fun _ _ _ _ h => by omega)
                (fun k hk => ⟨k - 2, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
                  by have := Finset.mem_Ico.mp hk; omega⟩) (fun _ _ => rfl)
              exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
            rw [← hbi, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsum_eq, geom_sum_eq hr_lt.ne]
          have h1m : 1 - (1 / (p : ℝ)) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp_pos.ne']
          have hnum : (1 / (p : ℝ)) ^ (n - 1) - 1 = -(1 - (1 / (p : ℝ)) ^ (n - 1)) := by ring
          have hden : (1 / (p : ℝ)) - 1 = -(1 - 1 / (p : ℝ)) := by ring
          rw [hnum, hden, neg_div_neg_eq, h1m]
          have hpow_nn : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (n - 1) := by positivity
          have hle1 : 1 - (1 / (p : ℝ)) ^ (n - 1) ≤ 1 := by linarith
          calc (1 / (p : ℝ)) ^ 2 * ((1 - (1 / (p : ℝ)) ^ (n - 1)) / (((p : ℝ) - 1) / (p : ℝ)))
              ≤ (1 / (p : ℝ)) ^ 2 * (1 / (((p : ℝ) - 1) / (p : ℝ))) := by
                have hden_pos : (0 : ℝ) < ((p : ℝ) - 1) / (p : ℝ) := div_pos (by linarith) hp_pos
                exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle1 hden_pos.le) (by positivity)
            _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
        calc (n : ℝ) * ∑ k ∈ Finset.Ico 2 (n + 1), (1 / (p : ℝ)) ^ k
            ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := mul_le_mul_of_nonneg_left hgeom hn_pos.le
          _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
      linarith
  -- Bound ∑_{p ≤ n} log p ≤ log 4 * n using Mathlib's Chebyshev.theta_le_log4_mul_x
  have htheta_le : ∑ p ∈ primesUpTo n, Real.log p ≤ Real.log 4 * (n : ℝ) := by
    have heq : ∑ p ∈ primesUpTo n, Real.log p = Chebyshev.theta (n : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc (n : ℝ), Nat.floor_natCast]
      have hfilt : (Finset.Icc 0 n).filter Nat.Prime = primesUpTo n := by
        ext p; simp only [mem_filter, mem_Icc, mem_primesUpTo]
        exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨hp, hle⟩, fun ⟨hp, hle⟩ => ⟨⟨Nat.zero_le _, hle⟩, hp⟩⟩
      rw [← hfilt, Finset.sum_filter]
    rw [heq]; exact Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h1 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  obtain ⟨hfac_lb, hfac_ub⟩ := log_factorial_bounds n (by omega)
  -- Lower bound on ∑ (log p / p):
  have hsum_lb : (n : ℝ) * Real.log n - 9 * (n : ℝ) ≤ (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / p := by
    have h1 : Real.log (n.factorial : ℝ) ≤
        (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / p +
          (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hleg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt.le)
      have h2 := mul_le_mul_of_nonneg_right (hval_bounds p hp).2 hlogp
      linarith [show (n : ℝ) * (Real.log p / p) + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) =
        ((n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p by ring]
    have h2 := sum_log_div_sq_le n
    nlinarith
  -- Upper bound on ∑ (log p / p):
  have hsum_ub : (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / p ≤ (n : ℝ) * Real.log n + 2 * (n : ℝ) := by
    have h1 : (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / p - ∑ p ∈ primesUpTo n, Real.log p ≤
        Real.log (n.factorial : ℝ) := by
      rw [hleg, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt.le)
      have h2 := mul_le_mul_of_nonneg_right (hval_bounds p hp).1 hlogp
      linarith [show (n : ℝ) * (Real.log p / p) - Real.log p = ((n : ℝ) / p - 1) * Real.log p by ring]
    nlinarith
  rw [abs_le]
  constructor
  · have : (n : ℝ) * (Real.log n - 9) ≤ (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / p := by linarith
    have := le_of_mul_le_mul_left this hn_pos
    linarith
  · have : (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / p ≤ (n : ℝ) * (Real.log n + 9) := by linarith
    have := le_of_mul_le_mul_left this hn_pos
    linarith

/-- Universal Abel summation bound for any nonnegative antitone function `f` on primes in `(a, b]`. -/
private lemma abel_sum_primes {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {f : ℕ → ℝ}
    (hf_nn : ∀ k ∈ Finset.Icc a b, 0 ≤ f k)
    (hf_anti : ∀ k ∈ Finset.Ico a b, f (k + 1) ≤ f k) :
    |∑ p ∈ primesUpTo b \ primesUpTo a, (Real.log p / (p : ℝ)) * f p -
      ∑ k ∈ Finset.Icc (a + 1) b, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k| ≤
      18 * f a := by
  let A : ℕ → ℝ := fun k => ∑ p ∈ primesUpTo k, Real.log p / (p : ℝ)
  let R : ℕ → ℝ := fun k => A k - Real.log k
  have hR_bd : ∀ k : ℕ, 2 ≤ k → |R k| ≤ 9 := fun k hk => mertens_first k hk
  -- Key telescoping identity by induction on b ≥ a
  have hident : ∀ m : ℕ, a ≤ m →
      ∑ p ∈ primesUpTo m \ primesUpTo a, (Real.log p / (p : ℝ)) * f p -
        ∑ k ∈ Finset.Icc (a + 1) m, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k =
      R m * f m - R a * f a +
        ∑ k ∈ Finset.Ico a m, R k * (f k - f (k + 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with rfl | hlt
      · simp
      · have ham : a ≤ m := Nat.lt_succ_iff.mp hlt
        have hIcc : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        have hA_diff : A (m + 1) - A m = if (m + 1).Prime then Real.log (m + 1 : ℕ) / (m + 1 : ℕ) else 0 := by
          dsimp only [A]
          rw [primesUpTo_succ]
          split_ifs with hp
          · have hnot : m + 1 ∉ primesUpTo m := by rw [mem_primesUpTo]; omega
            rw [Finset.sum_insert hnot]; ring
          · ring
        have hLHS_step : ∑ p ∈ primesUpTo (m + 1) \ primesUpTo a, (Real.log p / (p : ℝ)) * f p -
            ∑ p ∈ primesUpTo m \ primesUpTo a, (Real.log p / (p : ℝ)) * f p =
            (A (m + 1) - A m) * f (m + 1) := by
          rw [hA_diff, primesUpTo_succ]
          split_ifs with hp
          · have hnot : m + 1 ∉ primesUpTo m := by rw [mem_primesUpTo]; omega
            have hnota : m + 1 ∉ primesUpTo a := fun h => hnot (primesUpTo_mono ham h)
            have hins : insert (m + 1) (primesUpTo m) \ primesUpTo a =
                insert (m + 1) (primesUpTo m \ primesUpTo a) := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
              exact ⟨fun ⟨hx, hna⟩ => hx.elim Or.inl (fun h => Or.inr ⟨h, hna⟩),
                fun hx => hx.elim (fun h => ⟨Or.inl h, h ▸ hnota⟩) (fun ⟨h, hna⟩ => ⟨Or.inr h, hna⟩)⟩
            rw [hins, Finset.sum_insert (fun h => hnot (Finset.mem_sdiff.mp h).1)]
            ring
          · ring
        rw [hIcc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp)]
        simp only [Nat.add_sub_cancel]
        have hih := ih ham
        have hR_step : R (m + 1) - R m = (A (m + 1) - A m) - (Real.log (m + 1 : ℕ) - Real.log m) := by
          dsimp only [R]; ring
        linarith
  rw [hident b hab]
  have hsum_abs : |∑ k ∈ Finset.Ico a b, R k * (f k - f (k + 1))| ≤
      ∑ k ∈ Finset.Ico a b, 9 * (f k - f (k + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [abs_mul]
    have hdiff_nn : 0 ≤ f k - f (k + 1) := sub_nonneg.mpr (hf_anti k hk)
    rw [abs_of_nonneg hdiff_nn]
    exact mul_le_mul_of_nonneg_right (hR_bd k (ha.trans (mem_Ico.mp hk).1)) hdiff_nn
  have htelesc : ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
    clear hsum_abs hident hR_bd R A
    induction b with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have ham : a ≤ m := Nat.lt_succ_iff.mp hlt
        have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih ham (fun k hk => hf_nn k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (Nat.le_succ m)⟩))
          (fun k hk => hf_anti k (mem_Ico.mpr ⟨(mem_Ico.mp hk).1, Nat.lt_of_lt_of_le (mem_Ico.mp hk).2 (Nat.le_succ m)⟩))]
        ring
  rw [← Finset.mul_sum, htelesc] at hsum_abs
  have h1 : |R b * f b| ≤ 9 * f b := by
    rw [abs_mul, abs_of_nonneg (hf_nn b (mem_Icc.mpr ⟨hab, le_rfl⟩))]
    exact mul_le_mul_of_nonneg_right (hR_bd b (ha.trans hab)) (hf_nn b (mem_Icc.mpr ⟨hab, le_rfl⟩))
  have h2 : |R a * f a| ≤ 9 * f a := by
    rw [abs_mul, abs_of_nonneg (hf_nn a (mem_Icc.mpr ⟨le_rfl, hab⟩))]
    exact mul_le_mul_of_nonneg_right (hR_bd a ha) (hf_nn a (mem_Icc.mpr ⟨le_rfl, hab⟩))
  calc |R b * f b - R a * f a + ∑ k ∈ Finset.Ico a b, R k * (f k - f (k + 1))|
      ≤ |R b * f b - R a * f a| + |∑ k ∈ Finset.Ico a b, R k * (f k - f (k + 1))| := abs_add_le _ _
    _ ≤ (|R b * f b| + |R a * f a|) + 9 * (f a - f b) := by
        linarith [abs_sub (R b * f b) (R a * f a)]
    _ ≤ 18 * f a := by linarith

/-- Mertens' Second Theorem on intervals `(a, b]`. -/
private lemma mertens_second {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ primesUpTo b \ primesUpTo a, (1 / (p : ℝ)) -
      Real.log (Real.log b / Real.log a)| ≤ 20 / Real.log a := by
  let f : ℕ → ℝ := fun k => 1 / Real.log k
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have habel := abel_sum_primes ha hab (f := f)
    (fun k hk => by dsimp [f]; exact div_nonneg zero_le_one (hlog_pos k (ha.trans (mem_Icc.mp hk).1)).le)
    (fun k hk => by
      dsimp [f]
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (mem_Ico.mp hk).1; omega : 0 < k)
      refine one_div_le_one_div_of_le (hlog_pos k (ha.trans (mem_Ico.mp hk).1)) ?_
      exact Real.log_le_log hk0 (by exact_mod_cast Nat.le_succ k))
  have hsum_eq : ∑ p ∈ primesUpTo b \ primesUpTo a, (Real.log p / (p : ℝ)) * f p =
      ∑ p ∈ primesUpTo b \ primesUpTo a, (1 / (p : ℝ)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1.two_le
    dsimp [f]; field_simp [(hlog_pos p hp2).ne']
  rw [hsum_eq] at habel
  -- Compare ∑_{k=a+1}^b (log k - log(k-1)) / log k with log (log b / log a)
  have hmain_bd : |∑ k ∈ Finset.Icc (a + 1) b, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k -
      Real.log (Real.log b / Real.log a)| ≤ 2 / Real.log a := by
    have hlog_telesc : ∀ m : ℕ, a ≤ m →
        ∑ k ∈ Finset.Icc (a + 1) m, (Real.log (Real.log k) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) =
          Real.log (Real.log m) - Real.log (Real.log a) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with rfl | hlt
        · simp
        · have ham : a ≤ m := Nat.lt_succ_iff.mp hlt
          have hIcc : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih ham]
          simp only [Nat.add_sub_cancel]; ring
    have hinv_telesc : ∀ m : ℕ, a ≤ m →
        ∑ k ∈ Finset.Icc (a + 1) m, (1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log k) =
          1 / Real.log a - 1 / Real.log m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with rfl | hlt
        · simp
        · have ham : a ≤ m := Nat.lt_succ_iff.mp hlt
          have hIcc : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih ham]
          simp only [Nat.add_sub_cancel]; ring
    rw [Real.log_div (hlog_pos b (ha.trans hab)).ne' (hlog_pos a ha).ne', ← hlog_telesc b hab]
    have hpt : ∀ k ∈ Finset.Icc (a + 1) b,
        (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k ≤
          Real.log (Real.log k) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) ∧
        Real.log (Real.log k) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) -
          (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k ≤
          1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log k := by
      intro k hk
      have hk_ge : a + 1 ≤ k := (mem_Icc.mp hk).1
      have hkm1_ge2 : 2 ≤ k - 1 := by omega
      have hlk := hlog_pos k (by omega)
      have hlkm1 := hlog_pos (k - 1) hkm1_ge2
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hmono : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
        Real.log_le_log hkm1_pos (by exact_mod_cast Nat.sub_le k 1)
      have hdiff_le1 : Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) ≤ 1 := by
        have hcast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
        rw [← Real.log_div hk_pos.ne' hkm1_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hk_pos hkm1_pos)
        have h1 : (k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 = 1 / ((k - 1 : ℕ) : ℝ) := by
          rw [hcast]; field_simp [hkm1_pos.ne']; ring
        have h2 : 1 / ((k - 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hkm1_pos]; exact_mod_cast (by omega : 1 ≤ k - 1)
        linarith
      -- 1 - 1/u ≤ log u ≤ u - 1 for u = log k / log (k-1)
      have hlow : (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log k ≤
          Real.log (Real.log k / Real.log ((k - 1 : ℕ) : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlkm1 hlk)
        rw [Real.log_div hlkm1.ne' hlk.ne'] at h1
        rw [Real.log_div hlk.ne' hlkm1.ne']
        have h2 : 1 - Real.log ((k - 1 : ℕ) : ℝ) / Real.log k =
            (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log k := by field_simp [hlk.ne']
        linarith
      have hhigh : Real.log (Real.log k / Real.log ((k - 1 : ℕ) : ℝ)) ≤
          (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log ((k - 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlk hlkm1)
        have h2 : Real.log k / Real.log ((k - 1 : ℕ) : ℝ) - 1 =
            (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log ((k - 1 : ℕ) : ℝ) := by
          field_simp [hlkm1.ne']
        linarith
      rw [Real.log_div hlk.ne' hlkm1.ne'] at hlow hhigh
      dsimp only [f]
      rw [mul_one_div]
      refine ⟨hlow, ?_⟩
      have h3 : (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log ((k - 1 : ℕ) : ℝ) -
          (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log k =
          (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) *
            (1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log k) := by ring
      have h4 : 0 ≤ 1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log k :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hlkm1 hmono)
      nlinarith
    have hle_sum := Finset.sum_le_sum fun k hk => (hpt k hk).1
    have hdiff_sum : ∑ k ∈ Finset.Icc (a + 1) b,
        (Real.log (Real.log k) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) -
        ∑ k ∈ Finset.Icc (a + 1) b, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k ≤
        1 / Real.log a := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ k ∈ Finset.Icc (a + 1) b,
            ((Real.log (Real.log k) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) -
              (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k)
          ≤ ∑ k ∈ Finset.Icc (a + 1) b, (1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log k) :=
            Finset.sum_le_sum fun k hk => (hpt k hk).2
        _ = 1 / Real.log a - 1 / Real.log b := hinv_telesc b hab
        _ ≤ 1 / Real.log a := by linarith [show 0 < 1 / Real.log b by exact div_pos one_pos (hlog_pos b (ha.trans hab))]
    rw [abs_le]
    have hpos : 0 < 1 / Real.log a := div_pos one_pos (hlog_pos a ha)
    have htwo : 2 / Real.log a = 2 * (1 / Real.log a) := by ring
    constructor <;> linarith
  have htri : |∑ p ∈ primesUpTo b \ primesUpTo a, (1 / (p : ℝ)) - Real.log (Real.log b / Real.log a)| ≤
      |∑ p ∈ primesUpTo b \ primesUpTo a, (1 / (p : ℝ)) -
        ∑ k ∈ Finset.Icc (a + 1) b, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k| +
      |∑ k ∈ Finset.Icc (a + 1) b, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k -
        Real.log (Real.log b / Real.log a)| := by
    have := abs_add_le
      (∑ p ∈ primesUpTo b \ primesUpTo a, (1 / (p : ℝ)) -
        ∑ k ∈ Finset.Icc (a + 1) b, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k)
      (∑ k ∈ Finset.Icc (a + 1) b, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k -
        Real.log (Real.log b / Real.log a))
    simpa only [sub_add_sub_cancel] using this
  dsimp only [f] at habel
  linarith [show 18 * (1 / Real.log a) + 2 / Real.log a = 20 / Real.log a by ring]

/-- Mertens' product ratio bound on `sieveV`. -/
private lemma mertens_V_log_ratio {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |Real.log (sieveV a / sieveV b) - Real.log (Real.log b / Real.log a)| ≤ 22 / Real.log a := by
  have hlog_eq : Real.log (sieveV a / sieveV b) =
      ∑ p ∈ primesUpTo b \ primesUpTo a, -Real.log (1 - 1 / (p : ℝ)) := by
    have hprod : sieveV b = sieveV a * ∏ p ∈ primesUpTo b \ primesUpTo a, (1 - 1 / (p : ℝ)) := by
      unfold sieveV
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (primesUpTo_mono hab)]
    have hdiv : sieveV a / sieveV b = (∏ p ∈ primesUpTo b \ primesUpTo a, (1 - 1 / (p : ℝ)))⁻¹ := by
      rw [hprod, div_mul_eq_div_div, div_self (sieveV_pos a).ne', one_div]
    rw [hdiv, Real.log_inv, Real.log_prod]
    · rw [← Finset.sum_neg_distrib]
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1.two_le
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
  have hterm : ∀ p ∈ primesUpTo b \ primesUpTo a,
      0 ≤ -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) ∧
      -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1.two_le
    have h1mp : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    constructor
    · have h := Real.log_le_sub_one_of_pos h1mp
      linarith
    · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp)
      rw [Real.log_inv] at h
      have heq : (1 - 1 / (p : ℝ))⁻¹ - 1 - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp [h1mp.ne', (by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
        ring
      linarith
  have htail : ∑ p ∈ primesUpTo b \ primesUpTo a, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) ≤
      1 / (a : ℝ) := by
    have hsub : primesUpTo b \ primesUpTo a ⊆ Finset.Icc (a + 1) b := by
      intro p hp
      rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo] at hp
      rcases hp with ⟨⟨hp_p, hpb⟩, hna⟩
      have hgt : ¬ p ≤ a := fun h => hna ⟨hp_p, h⟩
      rw [mem_Icc]; omega
    have h1 : ∑ p ∈ primesUpTo b \ primesUpTo a, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) ≤
        ∑ k ∈ Finset.Icc (a + 1) b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
      refine (Finset.sum_le_sum fun p hp => (hterm p hp).2).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
        have hk2 : 2 ≤ k := by have := (mem_Icc.mp hk).1; omega
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        positivity).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk2 : 2 ≤ k := by have := (mem_Icc.mp hk).1; omega
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hne1 : (k : ℝ) ≠ 0 := by positivity
      have hne2 : (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      rw [hcast]; exact le_of_eq (by field_simp [hne1, hne2]; ring)
    have htelesc : ∀ m : ℕ, a ≤ m →
        ∑ k ∈ Finset.Icc (a + 1) m, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
          1 / (a : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with rfl | hlt
        · simp
        · have ham : a ≤ m := Nat.lt_succ_iff.mp hlt
          have hIcc : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih ham]
          simp only [Nat.add_sub_cancel]; ring
    rw [htelesc b hab] at h1
    have hnn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  have htail_nn : 0 ≤ ∑ p ∈ primesUpTo b \ primesUpTo a, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) :=
    Finset.sum_nonneg fun p hp => (hterm p hp).1
  have hinv_le : 1 / (a : ℝ) ≤ 2 / Real.log a := by
    have ha_pos : (0 : ℝ) < a := by positivity
    have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    rw [div_le_div_iff₀ ha_pos hloga]
    have := Real.log_le_sub_one_of_pos ha_pos
    linarith
  have hm2 := mertens_second ha hab
  rw [hlog_eq]
  have hdiff : ∑ p ∈ primesUpTo b \ primesUpTo a, -Real.log (1 - 1 / (p : ℝ)) -
      Real.log (Real.log b / Real.log a) =
      (∑ p ∈ primesUpTo b \ primesUpTo a, (1 / (p : ℝ)) - Real.log (Real.log b / Real.log a)) +
      ∑ p ∈ primesUpTo b \ primesUpTo a, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff]
  calc |(∑ p ∈ primesUpTo b \ primesUpTo a, (1 / (p : ℝ)) - Real.log (Real.log b / Real.log a)) +
          ∑ p ∈ primesUpTo b \ primesUpTo a, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))|
      ≤ |∑ p ∈ primesUpTo b \ primesUpTo a, (1 / (p : ℝ)) - Real.log (Real.log b / Real.log a)| +
        |∑ p ∈ primesUpTo b \ primesUpTo a, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))| := abs_add_le _ _
    _ ≤ 20 / Real.log a + 1 / (a : ℝ) := by rw [abs_of_nonneg htail_nn]; linarith
    _ ≤ 22 / Real.log a := by
        have hsum22 : 20 / Real.log a + 2 / Real.log a = 22 / Real.log a := by ring
        linarith

/-- Finite Euler product upper bound: `∏_{p ≤ M} (1 - p^{-(1+δ)})^{-1} ≤ 1 + 1/δ`. -/
private lemma finite_euler_prod_le (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∏ p ∈ primesUpTo M, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ ≤ 1 + 1 / δ := by
  have hlt1 : ∀ p ∈ primesUpTo M, (p : ℝ) ^ (-(1 + δ)) < 1 := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hpos : ∀ p ∈ primesUpTo M, 0 < (p : ℝ) ^ (-(1 + δ)) := fun p hp =>
    Real.rpow_pos_of_pos (by exact_mod_cast (mem_primesUpTo.mp hp).1.pos) _
  -- For every K : ℕ, ∏_{p ≤ M} ∑_{e ≤ K} p^{-(1+δ)e} ≤ 1 + 1/δ
  have hK_le : ∀ K : ℕ,
      ∏ p ∈ primesUpTo M, (∑ e ∈ Finset.range (K + 1), ((p : ℝ) ^ (-(1 + δ))) ^ e) ≤ 1 + 1 / δ := by
    intro K
    let P := primesUpTo M
    let val : (P → Fin (K + 1)) → ℕ := fun e => ∏ p : P, (p : ℕ) ^ (e p : ℕ)
    have hval_pos : ∀ e, 1 ≤ val e := fun e =>
      Finset.one_le_prod' fun p _ => Nat.one_le_pow _ _ (mem_primesUpTo.mp p.2).1.pos
    have hval_inj : Function.Injective val := by
      intro e₁ e₂ heq
      funext ⟨p, hp⟩
      have hp_prime := (mem_primesUpTo.mp hp).1
      have hfac := congrArg (fun m => m.factorization p) heq
      have hcomp : ∀ e : P → Fin (K + 1), (val e).factorization p = (e ⟨p, hp⟩ : ℕ) := by
        intro e
        dsimp only [val]
        rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (mem_primesUpTo.mp q.2).1.ne_zero),
          Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single ⟨p, hp⟩]
        · rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
        · intro q _ hne
          have hqp : (q : ℕ) ≠ p := fun h => hne (Subtype.ext h)
          rw [(mem_primesUpTo.mp q.2).1.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hcomp e₁, hcomp e₂] at hfac
      exact Fin.ext hfac
    have hprod_sum : ∏ p ∈ P, (∑ e ∈ Finset.range (K + 1), ((p : ℝ) ^ (-(1 + δ))) ^ e) =
        ∑ e : P → Fin (K + 1), ((val e : ℕ) : ℝ) ^ (-(1 + δ)) := by
      have h1 : ∏ p ∈ P, (∑ e ∈ Finset.range (K + 1), ((p : ℝ) ^ (-(1 + δ))) ^ e) =
          ∏ p : P, (∑ e : Fin (K + 1), (((p : ℕ) : ℝ) ^ (-(1 + δ))) ^ (e : ℕ)) := by
        rw [← Finset.prod_attach P]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Fin.sum_univ_eq_sum_range]
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [val]
      rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℕ) : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-(1 + δ))), ← Real.rpow_mul (by positivity), mul_comm]
    rw [hprod_sum]
    let Nmax := ∏ p : P, (p : ℕ) ^ K
    have hle_Nmax : ∀ e : P → Fin (K + 1), val e ≤ Nmax := fun e =>
      Finset.prod_le_prod' fun p _ =>
        Nat.pow_le_pow_right (mem_primesUpTo.mp p.2).1.pos (Nat.lt_succ_iff.mp (e p).isLt)
    have hsum_le : ∑ e : P → Fin (K + 1), ((val e : ℕ) : ℝ) ^ (-(1 + δ)) ≤
        ∑ n ∈ Finset.Icc 1 Nmax, (n : ℝ) ^ (-(1 + δ)) := by
      have himg : ∑ e : P → Fin (K + 1), ((val e : ℕ) : ℝ) ^ (-(1 + δ)) =
          ∑ n ∈ Finset.univ.image val, (n : ℝ) ^ (-(1 + δ)) := by
        rw [Finset.sum_image (fun a _ b _ h => hval_inj h)]
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨hval_pos e, hle_Nmax e⟩
    refine hsum_le.trans ?_
    -- Elementary bound ∑_{n=1}^{Nmax} n^{-(1+δ)} ≤ 1 + 1/δ via telescoping (n-1)^{-δ} - n^{-δ}
    have hN1 : 1 ≤ Nmax := Finset.one_le_prod' fun p _ => Nat.one_le_pow _ _ (mem_primesUpTo.mp p.2).1.pos
    have hIcc : Finset.Icc 1 Nmax = insert 1 (Finset.Icc 2 Nmax) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hpt : ∀ n ∈ Finset.Icc 2 Nmax,
        (n : ℝ) ^ (-(1 + δ)) ≤ ((((n - 1 : ℕ) : ℝ) ^ (-δ)) - (n : ℝ) ^ (-δ)) / δ := by
      intro n hn
      have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
      have ha : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have : 1 ≤ n - 1 := by omega
        positivity
      have hb : (0 : ℝ) < (n : ℝ) := by positivity
      have hab : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hcast : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      -- FTC on t ↦ -t^{-δ}/δ over [n-1, n]
      have hderiv : ∀ t ∈ Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ),
          HasDerivAt (fun s : ℝ => -s ^ (-δ) / δ) (t ^ (-(1 + δ))) t := by
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
        have h1 := (Real.hasDerivAt_rpow_const (p := -δ) (Or.inl ht0.ne')).neg.div_const δ
        have heq : -(-δ * t ^ (-δ - 1)) / δ = t ^ (-(1 + δ)) := by
          rw [show -δ - 1 = -(1 + δ) by ring]; field_simp [hδ.ne']
        rwa [heq] at h1
      have hcont : ContinuousOn (fun t : ℝ => t ^ (-(1 + δ))) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
        fun t ht => by
          rw [Set.uIcc_of_le hab] at ht
          exact (Real.continuousAt_rpow_const t _ (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      have hle_int : (n : ℝ) ^ (-(1 + δ)) ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-(1 + δ)) := by
        have hconst : (n : ℝ) ^ (-(1 + δ)) = ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-(1 + δ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hcast, one_mul]
        rw [hconst]
        refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hcont.intervalIntegrable fun t ht => ?_
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha ht.1) ht.2 (by linarith)
      rw [hftc] at hle_int
      linarith [show -((n : ℝ) ^ (-δ)) / δ - -(((n - 1 : ℕ) : ℝ) ^ (-δ)) / δ =
        (((n - 1 : ℕ) : ℝ) ^ (-δ) - (n : ℝ) ^ (-δ)) / δ by ring]
    have htelesc : ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Finset.Icc 2 m, ((((n - 1 : ℕ) : ℝ) ^ (-δ)) - (n : ℝ) ^ (-δ)) =
          1 - (m : ℝ) ^ (-δ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with h1 | hlt
        · have hm0 : m = 0 := by omega
          subst hm0; simp
        · have hm1 : 1 ≤ m := by omega
          have hIcc2 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc2, Finset.sum_insert (by simp), ih hm1]
          simp only [Nat.add_sub_cancel]; ring
    have h2 : ∑ n ∈ Finset.Icc 2 Nmax, (n : ℝ) ^ (-(1 + δ)) ≤ (1 - (Nmax : ℝ) ^ (-δ)) / δ := by
      calc ∑ n ∈ Finset.Icc 2 Nmax, (n : ℝ) ^ (-(1 + δ))
          ≤ ∑ n ∈ Finset.Icc 2 Nmax, ((((n - 1 : ℕ) : ℝ) ^ (-δ)) - (n : ℝ) ^ (-δ)) / δ :=
            Finset.sum_le_sum hpt
        _ = (∑ n ∈ Finset.Icc 2 Nmax, ((((n - 1 : ℕ) : ℝ) ^ (-δ)) - (n : ℝ) ^ (-δ))) / δ := by
            rw [← Finset.sum_div]
        _ = (1 - (Nmax : ℝ) ^ (-δ)) / δ := by rw [htelesc Nmax hN1]
    have hnn : 0 ≤ (Nmax : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hdiv : (1 - (Nmax : ℝ) ^ (-δ)) / δ ≤ 1 / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    linarith
  -- Send K → ∞ on the finite product
  have htend : Tendsto (fun K : ℕ => ∏ p ∈ primesUpTo M, (∑ e ∈ Finset.range (K + 1), ((p : ℝ) ^ (-(1 + δ))) ^ e))
      atTop (𝓝 (∏ p ∈ primesUpTo M, (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹)) := by
    refine tendsto_finsetProd _ fun p hp => ?_
    have hr0 := (hpos p hp).le
    have hr1 := hlt1 p hp
    have h := (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact h
  exact le_of_tendsto htend (Eventually.of_forall hK_le)

/-- Elementary Taylor lower bound: `1 - u + u^2/2 - u^3/6 + u^4/24 - u^5/120 ≤ exp(-u)` for `u ≥ 0`. -/
private lemma exp_neg_ge_taylor5 {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 ≤ Real.exp (-u) := by
  have step : ∀ {f g : ℝ → ℝ}, (∀ t ≥ 0, HasDerivAt f (g t) t) → f 0 = 0 →
      (∀ t ≥ 0, 0 ≤ g t) → ∀ t ≥ 0, 0 ≤ f t := by
    intro f g hdg hf0 hgnn t ht
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx => (hdg x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hdg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hdg x (interior_subset hx)).deriv]; exact hgnn x (interior_subset hx))
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    linarith
  have h1 : ∀ t ≥ 0, 0 ≤ 1 - Real.exp (-t) := fun t ht => by
    have : Real.exp (-t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    simpa using sub_nonneg.mpr this
  have h2 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t) :=
    step (f := fun t => Real.exp (-t) - (1 - t)) (g := fun t => 1 - Real.exp (-t))
      (fun t _ => (((hasDerivAt_id t).neg.exp).sub ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring))
      (by simp) h1
  have h3 : ∀ t ≥ 0, 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) :=
    step (f := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (g := fun t => Real.exp (-t) - (1 - t))
      (fun t _ => ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_id t).neg.exp)).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring))
      (by simp) h2
  have h4 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) :=
    step (f := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (g := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
      (fun t _ => (((hasDerivAt_id t).neg.exp).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring))
      (by simp) h3
  have h5 : ∀ t ≥ 0, 0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) :=
    step (f := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (g := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (fun t _ => ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_id t).neg.exp)).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring))
      (by simp) h4
  have h6 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) :=
    step (f := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))
      (g := fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (fun t _ => (((hasDerivAt_id t).neg.exp).sub
        ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 5 t).div_const 120))).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring))
      (by simp) h5
  linarith [h6 u hu]

/-- Midpoint lower bound for the convex function `u ↦ exp(-u) / u` on `[a, b]` (`0 < a ≤ b`). -/
private lemma integral_exp_neg_div_ge_midpoint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * (Real.exp (-((a + b) / 2)) / ((a + b) / 2)) ≤ ∫ u in a..b, Real.exp (-u) / u := by
  let m : ℝ := (a + b) / 2
  have hm : 0 < m := by dsimp [m]; linarith
  let f : ℝ → ℝ := fun u => Real.exp (-u) / u
  let df : ℝ → ℝ := fun u => -Real.exp (-u) * (1 / u + 1 / u ^ 2)
  have hdf : ∀ u > 0, HasDerivAt f (df u) u := fun u hu =>
    (((hasDerivAt_id u).neg.exp).div (hasDerivAt_id u) hu.ne').congr_deriv
      (by dsimp [df]; field_simp [hu.ne']; ring)
  -- f is convex on (0, ∞) because df is monotone (df'(u) = exp(-u)*(1/u + 2/u^2 + 2/u^3) > 0)
  have hddf : ∀ u > 0, HasDerivAt df (Real.exp (-u) * (1 / u + 2 / u ^ 2 + 2 / u ^ 3)) u := fun u hu0 =>
    (((hasDerivAt_id u).neg.exp.neg).mul
      (((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) hu0.ne').add
        ((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0.ne')))).congr_deriv
      (by simp only [Pi.neg_apply, Pi.add_apply, Pi.div_apply, id_eq]; field_simp [hu0.ne']; ring)
  have hdf_mono : MonotoneOn df (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun u hu => (hddf u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hddf u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu0 : 0 < u := interior_subset hu
        rw [(hddf u hu0).deriv]; positivity)
  have htan : ∀ u ∈ Set.Icc a b, f m + df m * (u - m) ≤ f u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
    rcases le_total m u with hmu | hum
    · have hcont : ContinuousOn f (Set.Icc m u) := fun t ht =>
        (hdf t (lt_of_lt_of_le hm ht.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (Set.Ioo m u) := fun t ht =>
        (hdf t (lt_trans hm ht.1)).differentiableAt.differentiableWithinAt
      rcases eq_or_lt_of_le hmu with rfl | hlt
      · simp
      · obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f hlt hcont hdiff
        rw [(hdf c (lt_trans hm hc.1)).deriv, eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
        have hle := hdf_mono hm (lt_trans hm hc.1) hc.1.le
        nlinarith
    · rcases eq_or_lt_of_le hum with rfl | hlt
      · simp
      · have hcont : ContinuousOn f (Set.Icc u m) := fun t ht =>
          (hdf t (lt_of_lt_of_le hu0 ht.1)).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ f (Set.Ioo u m) := fun t ht =>
          (hdf t (lt_trans hu0 ht.1)).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f hlt hcont hdiff
        rw [(hdf c (lt_trans hu0 hc.1)).deriv, eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
        have hle := hdf_mono (lt_trans hu0 hc.1) hm hc.2.le
        nlinarith
  have hcont_f : ContinuousOn f (Set.uIcc a b) := fun u hu => by
    rw [Set.uIcc_of_le hab] at hu
    exact (hdf u (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt
  have hcont_l : ContinuousOn (fun u => f m + df m * (u - m)) (Set.uIcc a b) := by fun_prop
  have hint_l : ∫ u in a..b, (f m + df m * (u - m)) = (b - a) * f m := by
    have hd : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => f m * t + df m * ((t - m) ^ 2 / 2)) (f m + df m * (u - m)) u := by
      intro u _
      exact (((hasDerivAt_id u).const_mul (f m)).add
        ((((hasDerivAt_id u).sub_const m).pow 2).div_const 2 |>.const_mul (df m))).congr_deriv
        (by simp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_l.intervalIntegrable]
    dsimp only [m]; ring
  rw [← hint_l]
  exact intervalIntegral.integral_mono_on hab hcont_l.intervalIntegrable hcont_f.intervalIntegrable htan

/-- Numeric lower bound `0.2147 ≤ ∫_{1.005}^{5.5} exp(-u) / u du`. -/
private lemma integral_exp_neg_div_lb :
    (2147 / 10000 : ℝ) ≤ ∫ u in (1005 / 1000 : ℝ)..(55 / 10 : ℝ), Real.exp (-u) / u := by
  have hf_int : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable (fun u => Real.exp (-u) / u) MeasureTheory.volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hab] at hu
    exact (Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id
      (lt_of_lt_of_le ha hu.1).ne' |>.continuousWithinAt
  -- Bound exp(-1/4) ≥ 7788 / 10000 (since (10000 / 7788)^4 = 2.71835... > exp 1!)
  have hexp_quarter : (7788 / 10000 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have he1 : Real.exp 1 < 2718281829 / 1000000000 := by
      have := Real.exp_one_lt_d9; linarith
    have hpow : Real.exp (1 / 4 : ℝ) < 10000 / 7788 := by
      by_contra h
      push Not at h
      have h4 := pow_le_pow_left₀ (by norm_num) h 4
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4; linarith
    rw [Real.exp_neg]
    calc (7788 / 10000 : ℝ) = (10000 / 7788 : ℝ)⁻¹ := by norm_num
      _ ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) hpow.le
  -- Bound exp(-1.1275) ≥ 3238 / 10000 (since 1.1275 = 1 + 0.1275 and exp(0.1275) ≤ 1 / (1 - 0.1275 + ...))
  have hexp_first : (3238 / 10000 : ℝ) ≤ Real.exp (-(11275 / 10000 : ℝ)) := by
    have he1 : Real.exp 1 < 2718281829 / 1000000000 := by
      have := Real.exp_one_lt_d9; linarith
    have h0 : Real.exp (-(1275 / 10000 : ℝ)) ≥ 88029 / 100000 := by
      have := exp_neg_ge_taylor5 (u := 1275 / 10000) (by norm_num)
      linarith
    have hsplit : Real.exp (-(11275 / 10000 : ℝ)) = (Real.exp 1)⁻¹ * Real.exp (-(1275 / 10000 : ℝ)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have hinv1 : (1000000000 / 2718281829 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      calc (1000000000 / 2718281829 : ℝ) = (2718281829 / 1000000000 : ℝ)⁻¹ := by norm_num
        _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) he1.le
    nlinarith
  have hpow_q : ∀ k : ℕ, (7788 / 10000 : ℝ) ^ k ≤ Real.exp (-((k : ℝ) / 4)) := by
    intro k
    calc (7788 / 10000 : ℝ) ^ k ≤ (Real.exp (-(1 / 4 : ℝ))) ^ k := pow_le_pow_left₀ (by norm_num) hexp_quarter k
      _ = Real.exp (-((k : ℝ) / 4)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  -- Split [1.005, 5.5] into 11 subintervals:
  -- [1.005, 1.25], [1.25, 1.5], [1.5, 1.75], [1.75, 2.0], [2.0, 2.5], [2.5, 3.0], [3.0, 3.5], [3.5, 4.0], [4.0, 4.5], [4.5, 5.0], [5.0, 5.5]
  have hsplit : ∀ {a b c : ℝ}, 0 < a → a ≤ b → b ≤ c →
      ∫ u in a..c, Real.exp (-u) / u =
        (∫ u in a..b, Real.exp (-u) / u) + (∫ u in b..c, Real.exp (-u) / u) :=
    fun ha hab hbc => (intervalIntegral.integral_add_adjacent_intervals (hf_int _ _ ha hab)
      (hf_int _ _ (lt_of_lt_of_le ha hab) hbc)).symm
  have hb0 : (245 / 1000 : ℝ) * ((3238 / 10000 : ℝ) / (11275 / 10000 : ℝ)) ≤
      ∫ u in (1005 / 1000 : ℝ)..(5 / 4 : ℝ), Real.exp (-u) / u := by
    refine le_trans ?_ (integral_exp_neg_div_ge_midpoint (by norm_num) (by norm_num))
    rw [show ((1005 / 1000 : ℝ) + 5 / 4) / 2 = 11275 / 10000 by norm_num,
      show (5 / 4 : ℝ) - 1005 / 1000 = 245 / 1000 by norm_num]
    gcongr
  have hmid : ∀ (a b : ℝ) (k : ℕ), 0 < a → a ≤ b → (a + b) / 2 = (k : ℝ) / 4 →
      (b - a) * ((7788 / 10000 : ℝ) ^ k / ((k : ℝ) / 4)) ≤ ∫ u in a..b, Real.exp (-u) / u := by
    intro a b k ha hab hmk
    refine le_trans ?_ (integral_exp_neg_div_ge_midpoint ha hab)
    rw [hmk]
    have h1 := hpow_q k
    have hk_pos : 0 < (k : ℝ) / 4 := by linarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hk_pos.le) (sub_nonneg.mpr hab)
  have hexp_eighth : (88249 / 100000 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    have h := exp_neg_ge_taylor5 (u := 1 / 8) (by norm_num)
    linarith
  have hpow_8 : ∀ k : ℕ, (88249 / 100000 : ℝ) ^ k ≤ Real.exp (-((k : ℝ) / 8)) := by
    intro k
    calc (88249 / 100000 : ℝ) ^ k ≤ (Real.exp (-(1 / 8 : ℝ))) ^ k := pow_le_pow_left₀ (by norm_num) hexp_eighth k
      _ = Real.exp (-((k : ℝ) / 8)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmid8 : ∀ (a b : ℝ) (k : ℕ), 0 < a → a ≤ b → (a + b) / 2 = (k : ℝ) / 8 →
      (b - a) * ((88249 / 100000 : ℝ) ^ k / ((k : ℝ) / 8)) ≤ ∫ u in a..b, Real.exp (-u) / u := by
    intro a b k ha hab hmk
    refine le_trans ?_ (integral_exp_neg_div_ge_midpoint ha hab)
    rw [hmk]
    have h1 := hpow_8 k
    have hk_pos : 0 < (k : ℝ) / 8 := by linarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hk_pos.le) (sub_nonneg.mpr hab)
  have h1 := hmid8 (5 / 4) (6 / 4) 11 (by norm_num) (by norm_num) (by norm_num)
  have h2 := hmid8 (6 / 4) (7 / 4) 13 (by norm_num) (by norm_num) (by norm_num)
  have h3 := hmid8 (7 / 4) (8 / 4) 15 (by norm_num) (by norm_num) (by norm_num)
  have h4a := hmid8 (8 / 4) (9 / 4) 17 (by norm_num) (by norm_num) (by norm_num)
  have h4b := hmid8 (9 / 4) (5 / 2) 19 (by norm_num) (by norm_num) (by norm_num)
  have h5 := hmid (5 / 2) (3) 11 (by norm_num) (by norm_num) (by norm_num)
  have h6 := hmid (3) (7 / 2) 13 (by norm_num) (by norm_num) (by norm_num)
  have h7 := hmid (7 / 2) (4) 15 (by norm_num) (by norm_num) (by norm_num)
  have h8 := hmid (4) (9 / 2) 17 (by norm_num) (by norm_num) (by norm_num)
  have h9 := hmid (9 / 2) (5) 19 (by norm_num) (by norm_num) (by norm_num)
  have h10 := hmid (5) (11 / 2) 21 (by norm_num) (by norm_num) (by norm_num)
  rw [hsplit (by norm_num) (by norm_num : (1005 / 1000 : ℝ) ≤ 5 / 4) (by norm_num),
      hsplit (by norm_num) (by norm_num : (5 / 4 : ℝ) ≤ 6 / 4) (by norm_num),
      hsplit (by norm_num) (by norm_num : (6 / 4 : ℝ) ≤ 7 / 4) (by norm_num),
      hsplit (by norm_num) (by norm_num : (7 / 4 : ℝ) ≤ 8 / 4) (by norm_num),
      hsplit (by norm_num) (by norm_num : (8 / 4 : ℝ) ≤ 9 / 4) (by norm_num),
      hsplit (by norm_num) (by norm_num : (9 / 4 : ℝ) ≤ 5 / 2) (by norm_num),
      hsplit (by norm_num) (by norm_num : (5 / 2 : ℝ) ≤ 3) (by norm_num),
      hsplit (by norm_num) (by norm_num : (3 : ℝ) ≤ 7 / 2) (by norm_num),
      hsplit (by norm_num) (by norm_num : (7 / 2 : ℝ) ≤ 4) (by norm_num),
      hsplit (by norm_num) (by norm_num : (4 : ℝ) ≤ 9 / 2) (by norm_num),
      hsplit (by norm_num) (by norm_num : (9 / 2 : ℝ) ≤ 5) (by norm_num)]
  norm_num at hb0 h1 h2 h3 h4a h4b h5 h6 h7 h8 h9 h10 ⊢
  linarith

/-- Helper for Mertens' Third Theorem: upper bound on `∑_{p ≤ n} (1 - p^{-δ}) / p` with `δ = 1 / log n`. -/
private lemma mertens_third_step_S1 {n : ℕ} (hn2 : 2 ≤ n) :
    let δ : ℝ := 1 / Real.log (n : ℝ)
    ∑ p ∈ primesUpTo n, (1 - (p : ℝ) ^ (-δ)) / (p : ℝ) ≤ 7969 / 10000 + 19 * δ := by
  intro δ
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog_pos n hn2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let g : ℝ → ℝ := fun t => (1 - Real.exp (-δ * t)) / t
  have hg_anti : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → g t₂ ≤ g t₁ := by
    intro t₁ t₂ ht1 ht12
    have hderiv : ∀ t > 0, HasDerivAt g ((Real.exp (-δ * t) * (1 + δ * t) - 1) / t ^ 2) t := fun t ht =>
      (((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_id t).const_mul (-δ)).exp)).div (hasDerivAt_id t) ht.ne').congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; field_simp [ht.ne']; ring)
    have hanti : AntitoneOn g (Set.Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht0 : 0 < t := interior_subset ht
          rw [(hderiv t ht0).deriv]
          refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg t)
          have h1 := Real.add_one_le_exp (δ * t)
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-δ * t)).le
          rw [← Real.exp_add, show -δ * t + δ * t = 0 by ring, Real.exp_zero] at h2
          linarith)
    exact hanti ht1 (lt_of_lt_of_le ht1 ht12) ht12
  have hg_nn : ∀ t > 0, 0 ≤ g t := fun t ht => by
    dsimp [g]
    refine div_nonneg ?_ ht.le
    have : Real.exp (-δ * t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
    simpa using sub_nonneg.mpr this
  have hg_le_δ : ∀ t > 0, g t ≤ δ := fun t ht => by
    dsimp [g]
    rw [div_le_iff₀ ht]
    have := Real.add_one_le_exp (-δ * t)
    linarith
  let f : ℕ → ℝ := fun k => g (Real.log k)
  have habel := abel_sum_primes (a := 2) (b := n) le_rfl hn2 (f := f)
    (fun k hk => hg_nn _ (hlog_pos k (mem_Icc.mp hk).1))
    (fun k hk => hg_anti _ _ (hlog_pos k (mem_Ico.mp hk).1)
      (Real.log_le_log (by exact_mod_cast (by have := (mem_Ico.mp hk).1; omega : 0 < k))
        (by exact_mod_cast Nat.le_succ k)))
  have hsplit2 : primesUpTo n = insert 2 (primesUpTo n \ primesUpTo 2) := by
    ext p; simp only [Finset.mem_insert, Finset.mem_sdiff, mem_primesUpTo]
    constructor
    · intro ⟨hp, hle⟩
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨⟨hp, hle⟩, fun ⟨_, h2'⟩ => h2 (le_antisymm h2' hp.two_le)⟩
    · rintro (rfl | ⟨h, _⟩)
      · exact ⟨Nat.prime_two, hn2⟩
      · exact h
  have hsum_eq : ∑ p ∈ primesUpTo n \ primesUpTo 2, (Real.log p / (p : ℝ)) * f p =
      ∑ p ∈ primesUpTo n \ primesUpTo 2, (1 - (p : ℝ) ^ (-δ)) / (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    dsimp only [f, g]
    rw [Real.rpow_def_of_pos hp_pos, mul_comm (Real.log (p : ℝ)) (-δ)]
    field_simp [(hlog_pos p hp2).ne', hp_pos.ne']
  rw [hsum_eq] at habel
  have hmain_int : ∑ k ∈ Finset.Icc 3 n, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k ≤
      7969 / 10000 := by
    have hterm_int : ∀ k ∈ Finset.Icc 3 n,
        (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k ≤
          ∫ t in Real.log ((k - 1 : ℕ) : ℝ)..Real.log (k : ℝ), g t := by
      intro k hk
      have hk3 : 3 ≤ k := (mem_Icc.mp hk).1
      have hkm1 : 2 ≤ k - 1 := by omega
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hle_l : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
        Real.log_le_log hkm1_pos (by exact_mod_cast Nat.sub_le k 1)
      have hcont_g : ContinuousOn g (Set.uIcc (Real.log ((k - 1 : ℕ) : ℝ)) (Real.log (k : ℝ))) := by
        intro t ht
        rw [Set.uIcc_of_le hle_l] at ht
        have ht0 : 0 < t := lt_of_lt_of_le (hlog_pos (k - 1) hkm1) ht.1
        exact (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))).div continuousAt_id ht0.ne' |>.continuousWithinAt
      have hconst : (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k =
          ∫ _ in Real.log ((k - 1 : ℕ) : ℝ)..Real.log (k : ℝ), f k := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hle_l intervalIntegrable_const hcont_g.intervalIntegrable fun t ht => ?_
      exact hg_anti t (Real.log (k : ℝ)) (lt_of_lt_of_le (hlog_pos (k - 1) hkm1) ht.1) ht.2
    have hsum_int : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Icc 3 m, (∫ t in Real.log ((k - 1 : ℕ) : ℝ)..Real.log (k : ℝ), g t) =
          ∫ t in Real.log (2 : ℕ)..Real.log (m : ℝ), g t := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with h2 | hlt
        · have hm1 : m = 1 := by omega
          subst hm1; simp
        · have hm2 : 2 ≤ m := Nat.lt_succ_iff.mp hlt
          have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih hm2]
          simp only [Nat.add_sub_cancel]
          have hg_i : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable g MeasureTheory.volume a b := fun a b ha hab =>
            ContinuousOn.intervalIntegrable fun t ht => by
              rw [Set.uIcc_of_le hab] at ht
              have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
              exact (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
                (continuousAt_const.mul continuousAt_id))).div continuousAt_id ht0.ne' |>.continuousWithinAt
          rw [add_comm]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hg_i _ _ (hlog_pos 2 le_rfl) (Real.log_le_log (by norm_num) (by exact_mod_cast hm2)))
            (hg_i _ _ (hlog_pos m hm2) (Real.log_le_log (by exact_mod_cast (by omega : 0 < m))
              (by exact_mod_cast Nat.le_succ m)))
    have hstep1 : ∑ k ∈ Finset.Icc 3 n, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k ≤
        ∫ t in Real.log (2 : ℕ)..Real.log (n : ℝ), g t := by
      calc ∑ k ∈ Finset.Icc 3 n, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f k
          ≤ ∑ k ∈ Finset.Icc 3 n, ∫ t in Real.log ((k - 1 : ℕ) : ℝ)..Real.log (k : ℝ), g t :=
            Finset.sum_le_sum hterm_int
        _ = ∫ t in Real.log (2 : ℕ)..Real.log (n : ℝ), g t := hsum_int n hn2
    let P : ℝ → ℝ := fun t => δ * (1 - (δ * t) / 2 + (δ * t) ^ 2 / 6 - (δ * t) ^ 3 / 24 + (δ * t) ^ 4 / 120)
    have hg_le_P : ∀ t ∈ Set.Icc (Real.log (2 : ℕ)) (Real.log (n : ℝ)), g t ≤ P t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (hlog_pos 2 le_rfl) ht.1
      have h5 := exp_neg_ge_taylor5 (u := δ * t) (by positivity)
      dsimp only [g, P]
      rw [div_le_iff₀ ht0, show -δ * t = -(δ * t) by ring]
      nlinarith
    have hcont_g : ContinuousOn g (Set.uIcc (Real.log (2 : ℕ)) (Real.log (n : ℝ))) := fun t ht => by
      rw [Set.uIcc_of_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))] at ht
      have ht0 : 0 < t := lt_of_lt_of_le (hlog_pos 2 le_rfl) ht.1
      exact (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul continuousAt_id))).div continuousAt_id ht0.ne' |>.continuousWithinAt
    have hcont_P : ContinuousOn P (Set.uIcc (Real.log (2 : ℕ)) (Real.log (n : ℝ))) := by fun_prop
    have hint_P : ∫ t in Real.log (2 : ℕ)..Real.log (n : ℝ), P t ≤ 7969 / 10000 := by
      let Q : ℝ → ℝ := fun t =>
        (δ * t) - (δ * t) ^ 2 / 4 + (δ * t) ^ 3 / 18 - (δ * t) ^ 4 / 96 + (δ * t) ^ 5 / 600
      have hQ_deriv : ∀ t ∈ Set.uIcc (Real.log (2 : ℕ)) (Real.log (n : ℝ)), HasDerivAt Q (P t) t := fun t _ =>
        (((((((hasDerivAt_id t).const_mul δ).sub
          ((((hasDerivAt_id t).const_mul δ).pow 2).div_const 4)).add
          ((((hasDerivAt_id t).const_mul δ).pow 3).div_const 18)).sub
          ((((hasDerivAt_id t).const_mul δ).pow 4).div_const 96)).add
          ((((hasDerivAt_id t).const_mul δ).pow 5).div_const 600))).congr_deriv
          (by simp only [id_eq, P]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ_deriv hcont_P.intervalIntegrable]
      have hδlogn : δ * Real.log (n : ℝ) = 1 := by dsimp [δ]; field_simp [hlogn_pos.ne']
      have hQ_top : Q (Real.log (n : ℝ)) = 5737 / 7200 := by
        dsimp only [Q]; rw [hδlogn]; norm_num
      have hQ_bot_nn : 0 ≤ Q (Real.log (2 : ℕ)) := by
        dsimp only [Q]
        set u := δ * Real.log (2 : ℕ)
        have hu0 : 0 ≤ u := by positivity
        have hu1 : u ≤ 1 := by
          have : Real.log (2 : ℕ) ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
          calc u ≤ δ * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left this hδ_pos.le
            _ = 1 := hδlogn
        have h2 : u ^ 2 / 4 ≤ u := by nlinarith
        have h4 : u ^ 4 / 96 ≤ u ^ 3 / 18 := by nlinarith [pow_nonneg hu0 3]
        have h5 : 0 ≤ u ^ 5 / 600 := by positivity
        linarith
      rw [hQ_top]; norm_num at hQ_bot_nn ⊢; linarith
    refine hstep1.trans ((intervalIntegral.integral_mono_on
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
      hcont_g.intervalIntegrable hcont_P.intervalIntegrable hg_le_P).trans hint_P)
  have h2_term : (1 - (2 : ℝ) ^ (-δ)) / (2 : ℝ) ≤ δ := by
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have h1 := hg_le_δ (Real.log 2) hlog2_pos
    have h2 : (1 - (2 : ℝ) ^ (-δ)) = (1 - Real.exp (-δ * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2]
    have hlog2_le : Real.log 2 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    dsimp only [g] at h1
    rw [div_le_iff₀ hlog2_pos] at h1
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hδ_pos]
  have hfa : f 2 ≤ δ := hg_le_δ _ (hlog_pos 2 le_rfl)
  rw [hsplit2, Finset.sum_insert (by simp [primesUpTo])]
  have habs := (abs_le.mp habel).2
  linarith

/-- Helper for Mertens' Third Theorem: lower bound on `∑_{n < p ≤ n^6} p^{-(1+δ)}` with `δ = 1 / log n`. -/
private lemma mertens_third_step_S2 {n : ℕ} (hn2 : 2 ≤ n) (hlogn_ge : (100000 : ℝ) ≤ Real.log (n : ℝ)) :
    let δ : ℝ := 1 / Real.log (n : ℝ)
    (2147 / 10000 : ℝ) - 18 * δ ≤ ∑ p ∈ primesUpTo (n ^ 6) \ primesUpTo n, (p : ℝ) ^ (-(1 + δ)) := by
  intro δ
  let M : ℕ := n ^ 6
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog_pos n hn2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 100000 := by
    dsimp [δ]; exact one_div_le_one_div_of_le (by norm_num) hlogn_ge
  have hnM : n ≤ M := Nat.le_self_pow (by norm_num) n
  let g2 : ℝ → ℝ := fun t => Real.exp (-δ * t) / t
  have hg2_anti : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → g2 t₂ ≤ g2 t₁ := fun t₁ t₂ ht1 ht12 =>
    div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith)) ht1 ht12
  let f2 : ℕ → ℝ := fun k => g2 (Real.log k)
  have habel := abel_sum_primes (a := n) (b := M) hn2 hnM (f := f2)
    (fun k hk => div_nonneg (Real.exp_pos _).le (hlog_pos k (hn2.trans (mem_Icc.mp hk).1)).le)
    (fun k hk => hg2_anti _ _ (hlog_pos k (hn2.trans (mem_Ico.mp hk).1))
      (Real.log_le_log (by exact_mod_cast (by have := (mem_Ico.mp hk).1; omega : 0 < k))
        (by exact_mod_cast Nat.le_succ k)))
  have hsum_eq : ∑ p ∈ primesUpTo M \ primesUpTo n, (Real.log p / (p : ℝ)) * f2 p =
      ∑ p ∈ primesUpTo M \ primesUpTo n, (p : ℝ) ^ (-(1 + δ)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    dsimp only [f2, g2]
    rw [show -(1 + δ) = -1 + (-δ) by ring, Real.rpow_add hp_pos, Real.rpow_neg_one,
      Real.rpow_def_of_pos hp_pos, mul_comm (Real.log (p : ℝ)) (-δ)]
    field_simp [(hlog_pos p hp2).ne', hp_pos.ne']
  rw [hsum_eq] at habel
  have hfn_le : f2 n ≤ δ := by
    dsimp only [f2, g2, δ]
    have : Real.exp (-(1 / Real.log n) * Real.log n) ≤ 1 := by
      have := Real.exp_le_exp.mpr (show -(1 / Real.log n) * Real.log n ≤ 0 by nlinarith [hlogn_pos])
      simpa using this
    exact div_le_div_of_nonneg_right this hlogn_pos.le
  have hmain_lb : (2147 / 10000 : ℝ) ≤
      ∑ k ∈ Finset.Icc (n + 1) M, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f2 k := by
    have hterm_lb : ∀ k ∈ Finset.Icc (n + 1) M,
        ∫ t in Real.log (k : ℝ)..Real.log ((k + 1 : ℕ) : ℝ), g2 t ≤
          (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f2 k := by
      intro k hk
      have hk3 : 3 ≤ k := by have := (mem_Icc.mp hk).1; omega
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hle_l : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log hk0 (by exact_mod_cast Nat.le_succ k)
      have hcont_g2 : ContinuousOn g2 (Set.uIcc (Real.log (k : ℝ)) (Real.log ((k + 1 : ℕ) : ℝ))) := fun t ht => by
        rw [Set.uIcc_of_le hle_l] at ht
        have ht0 : 0 < t := lt_of_lt_of_le (hlog_pos k (by omega)) ht.1
        exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).div
          continuousAt_id ht0.ne' |>.continuousWithinAt
      have h1 : ∫ t in Real.log (k : ℝ)..Real.log ((k + 1 : ℕ) : ℝ), g2 t ≤
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * f2 k := by
        have hconst : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * f2 k =
            ∫ _ in Real.log (k : ℝ)..Real.log ((k + 1 : ℕ) : ℝ), f2 k := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [hconst]
        exact intervalIntegral.integral_mono_on hle_l hcont_g2.intervalIntegrable intervalIntegrable_const
          fun t ht => hg2_anti _ _ (hlog_pos k (by omega)) ht.1
      have hlog_step : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤
          Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
        rw [← Real.log_div (by positivity) hk0.ne', ← Real.log_div hk0.ne' hkm1.ne']
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_div_iff₀ hk0 hkm1]
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hcast]; push_cast; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hlog_step
        (div_nonneg (Real.exp_pos _).le (hlog_pos k (by omega)).le))
    have hsum_int : ∀ m : ℕ, n + 1 ≤ m →
        ∑ k ∈ Finset.Icc (n + 1) m, (∫ t in Real.log (k : ℝ)..Real.log ((k + 1 : ℕ) : ℝ), g2 t) =
          ∫ t in Real.log ((n + 1 : ℕ) : ℝ)..Real.log ((m + 1 : ℕ) : ℝ), g2 t := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hm with heq | hlt
        · have hmn : m = n := by omega
          subst hmn; simp
        · have hm1 : n + 1 ≤ m := Nat.lt_succ_iff.mp hlt
          have hIcc : Finset.Icc (n + 1) (m + 1) = insert (m + 1) (Finset.Icc (n + 1) m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih hm1]
          have hg2_i : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable g2 MeasureTheory.volume a b := fun a b ha hab =>
            ContinuousOn.intervalIntegrable fun t ht => by
              rw [Set.uIcc_of_le hab] at ht
              have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
              exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).div
                continuousAt_id ht0.ne' |>.continuousWithinAt
          rw [add_comm]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hg2_i _ _ (hlog_pos (n + 1) (by omega)) (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ m + 1))))
            (hg2_i _ _ (hlog_pos (m + 1) (by omega)) (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (m + 1))))
    have hnp1M : n + 1 ≤ M := by
      have : n * 2 ≤ n ^ 6 := by
        calc n * 2 ≤ n * n := Nat.mul_le_mul_left n hn2
          _ = n ^ 2 := by ring
          _ ≤ n ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hchange : ∫ t in Real.log ((n + 1 : ℕ) : ℝ)..Real.log ((M + 1 : ℕ) : ℝ), g2 t =
        ∫ u in (δ * Real.log ((n + 1 : ℕ) : ℝ))..(δ * Real.log ((M + 1 : ℕ) : ℝ)), Real.exp (-u) / u := by
      have hcomp := intervalIntegral.integral_comp_mul_left (f := fun u => Real.exp (-u) / u)
        (a := Real.log ((n + 1 : ℕ) : ℝ)) (b := Real.log ((M + 1 : ℕ) : ℝ)) hδ_pos.ne'
      rw [smul_eq_mul] at hcomp
      have heq_f : ∀ t : ℝ, g2 t = δ * (Real.exp (-(δ * t)) / (δ * t)) := fun t => by
        dsimp only [g2]; rw [show -δ * t = -(δ * t) by ring]; field_simp [hδ_pos.ne']
      simp_rw [heq_f]
      rw [intervalIntegral.integral_const_mul, hcomp]
      field_simp [hδ_pos.ne']
    have hlo_le : δ * Real.log ((n + 1 : ℕ) : ℝ) ≤ 1005 / 1000 := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnp1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 := by
        rw [← Real.log_div hnp1.ne' hn0.ne']
        have h2 := Real.log_le_sub_one_of_pos (div_pos hnp1 hn0)
        have h3 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
          push_cast; field_simp [hn0.ne']; ring
        have h4 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hδn : δ * Real.log (n : ℝ) = 1 := by dsimp [δ]; field_simp [hlogn_pos.ne']
      nlinarith [hδ_pos, hδ_le]
    have hhi_ge : (55 / 10 : ℝ) ≤ δ * Real.log ((M + 1 : ℕ) : ℝ) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 : 6 * Real.log (n : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
        have : (n : ℝ) ^ 6 ≤ ((M + 1 : ℕ) : ℝ) := by
          dsimp only [M]; exact_mod_cast Nat.le_succ (n ^ 6)
        have h2 := Real.log_le_log (pow_pos hn0 6) this
        rwa [Real.log_pow] at h2
      have hδn : δ * Real.log (n : ℝ) = 1 := by dsimp [δ]; field_simp [hlogn_pos.ne']
      nlinarith [hδ_pos]
    have hlo_pos : 0 < δ * Real.log ((n + 1 : ℕ) : ℝ) := mul_pos hδ_pos (hlog_pos (n + 1) (by omega))
    have hint_mono : ∫ u in (1005 / 1000 : ℝ)..(55 / 10 : ℝ), Real.exp (-u) / u ≤
        ∫ u in (δ * Real.log ((n + 1 : ℕ) : ℝ))..(δ * Real.log ((M + 1 : ℕ) : ℝ)), Real.exp (-u) / u := by
      have hfi : ∀ a b : ℝ, 0 < a → a ≤ b →
          IntervalIntegrable (fun u => Real.exp (-u) / u) MeasureTheory.volume a b := fun a b ha hab =>
        ContinuousOn.intervalIntegrable fun u hu => by
          rw [Set.uIcc_of_le hab] at hu
          exact (Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id
            (lt_of_lt_of_le ha hu.1).ne' |>.continuousWithinAt
      have hnn : ∀ a b : ℝ, 0 < a → a ≤ b → 0 ≤ ∫ u in a..b, Real.exp (-u) / u := fun a b ha hab =>
        intervalIntegral.integral_nonneg hab fun u hu => div_nonneg (Real.exp_pos _).le (lt_of_lt_of_le ha hu.1).le
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hfi _ _ hlo_pos hlo_le) (hfi _ _ (by norm_num) (by norm_num : (1005 / 1000 : ℝ) ≤ 55 / 10))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hfi _ _ hlo_pos (hlo_le.trans (by norm_num : (1005 / 1000 : ℝ) ≤ 55 / 10)))
        (hfi _ _ (by norm_num) hhi_ge)
      linarith [hnn _ _ hlo_pos hlo_le, hnn _ _ (by norm_num) hhi_ge]
    calc (2147 / 10000 : ℝ)
        ≤ ∫ u in (1005 / 1000 : ℝ)..(55 / 10 : ℝ), Real.exp (-u) / u := integral_exp_neg_div_lb
      _ ≤ ∫ u in (δ * Real.log ((n + 1 : ℕ) : ℝ))..(δ * Real.log ((M + 1 : ℕ) : ℝ)), Real.exp (-u) / u := hint_mono
      _ = ∫ t in Real.log ((n + 1 : ℕ) : ℝ)..Real.log ((M + 1 : ℕ) : ℝ), g2 t := hchange.symm
      _ = ∑ k ∈ Finset.Icc (n + 1) M, ∫ t in Real.log (k : ℝ)..Real.log ((k + 1 : ℕ) : ℝ), g2 t :=
          (hsum_int M hnp1M).symm
      _ ≤ ∑ k ∈ Finset.Icc (n + 1) M, (Real.log k - Real.log ((k - 1 : ℕ) : ℝ)) * f2 k :=
          Finset.sum_le_sum hterm_lb
  have habs := (abs_le.mp habel).1
  linarith

/-- Mertens' Third Theorem lower bound: `0.558 / log n ≤ sieveV n` for all sufficiently large `n`. -/
private lemma mertens_third_lower :
    ∃ X₀ : ℕ, 100 ≤ X₀ ∧ ∀ n : ℕ, X₀ ≤ n → (558 / 1000 : ℝ) / Real.log n ≤ sieveV n := by
  let X₀ : ℕ := Nat.ceil (Real.exp 100000) + 100
  refine ⟨X₀, by omega, fun n hn => ?_⟩
  have hlogn_ge : (100000 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 100000 ≤ (n : ℝ) := by
      have : (Nat.ceil (Real.exp 100000) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp 100000) ≤ n)
      exact (Nat.le_ceil _).trans this
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
    have : Real.log (n : ℝ) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
      · have : n = 0 := by omega
        subst this; simp
      · exact Real.log_nonpos (by positivity) hn1
    linarith
  let δ : ℝ := 1 / Real.log (n : ℝ)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 100000 := by
    dsimp [δ]; exact one_div_le_one_div_of_le (by norm_num) hlogn_ge
  let M : ℕ := n ^ 6
  have hnM : n ≤ M := Nat.le_self_pow (by norm_num) n
  have heuler : ∑ p ∈ primesUpTo M, -Real.log (1 - (p : ℝ) ^ (-(1 + δ))) ≤ Real.log (1 + 1 / δ) := by
    have hprod := finite_euler_prod_le M hδ_pos
    have hpos_p : ∀ p ∈ primesUpTo M, 0 < (1 - (p : ℝ) ^ (-(1 + δ)))⁻¹ := fun p hp => by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt
      have hlt : (p : ℝ) ^ (-(1 + δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      exact inv_pos.mpr (by linarith)
    have hlog := Real.log_le_log (Finset.prod_pos hpos_p) hprod
    rw [Real.log_prod (fun p hp => (hpos_p p hp).ne')] at hlog
    simpa only [Real.log_inv] using hlog
  have hlogV : -Real.log (sieveV n) = ∑ p ∈ primesUpTo n, -Real.log (1 - 1 / (p : ℝ)) := by
    unfold sieveV
    rw [Real.log_prod, ← Finset.sum_neg_distrib]
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.two_le
    have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hsplit_M : ∑ p ∈ primesUpTo M, -Real.log (1 - (p : ℝ) ^ (-(1 + δ))) =
      ∑ p ∈ primesUpTo n, -Real.log (1 - (p : ℝ) ^ (-(1 + δ))) +
      ∑ p ∈ primesUpTo M \ primesUpTo n, -Real.log (1 - (p : ℝ) ^ (-(1 + δ))) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (primesUpTo_mono hnM)]
  have hsub_le : -Real.log (sieveV n) - Real.log (1 + 1 / δ) ≤
      ∑ p ∈ primesUpTo n, (1 - (p : ℝ) ^ (-δ)) / (p : ℝ) +
      2 * δ * ∑ p ∈ primesUpTo n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) -
      ∑ p ∈ primesUpTo M \ primesUpTo n, (p : ℝ) ^ (-(1 + δ)) := by
    have hdiff_le : ∀ p ∈ primesUpTo n,
        (-Real.log (1 - 1 / (p : ℝ))) - (-Real.log (1 - (p : ℝ) ^ (-(1 + δ)))) ≤
          (1 - (p : ℝ) ^ (-δ)) / (p : ℝ) + 2 * δ * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      let u₁ : ℝ := (p : ℝ) ^ (-(1 + δ))
      let u₂ : ℝ := 1 / (p : ℝ)
      have hu1_eq : u₁ = (p : ℝ) ^ (-δ) / (p : ℝ) := by
        dsimp only [u₁]
        rw [show -(1 + δ) = -1 + (-δ) by ring, Real.rpow_add hp_pos, Real.rpow_neg_one, inv_mul_eq_div]
      have hu12 : u₁ ≤ u₂ := by
        rw [hu1_eq]; dsimp only [u₂]
        exact div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)) hp_pos.le
      have h1mu2 : 0 < 1 - u₂ := by
        dsimp only [u₂]; have : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
        linarith
      have h1mu1 : 0 < 1 - u₁ := by linarith
      have hlog_mv : -Real.log (1 - u₂) - (-Real.log (1 - u₁)) ≤ (u₂ - u₁) / (1 - u₂) := by
        have h1 : -Real.log (1 - u₂) - (-Real.log (1 - u₁)) = Real.log ((1 - u₁) / (1 - u₂)) := by
          rw [Real.log_div h1mu1.ne' h1mu2.ne']; ring
        rw [h1]
        have h2 := Real.log_le_sub_one_of_pos (div_pos h1mu1 h1mu2)
        have h3 : (1 - u₁) / (1 - u₂) - 1 = (u₂ - u₁) / (1 - u₂) := by field_simp [h1mu2.ne']; ring
        linarith
      have hsub_u : u₂ - u₁ = (1 - (p : ℝ) ^ (-δ)) / (p : ℝ) := by
        rw [hu1_eq]; dsimp only [u₂]; ring
      have hdiv_split : (u₂ - u₁) / (1 - u₂) = (u₂ - u₁) + (u₂ - u₁) / ((p : ℝ) - 1) := by
        dsimp only [u₂]
        have hne : (p : ℝ) - 1 ≠ 0 := by linarith
        have h1m : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp_pos.ne']
        rw [h1m]; field_simp [hp_pos.ne', hne]; ring
      have h1m_p : 1 - (p : ℝ) ^ (-δ) ≤ δ * Real.log (p : ℝ) := by
        rw [Real.rpow_def_of_pos hp_pos]
        have := Real.add_one_le_exp (Real.log (p : ℝ) * -δ)
        linarith
      have herr : (u₂ - u₁) / ((p : ℝ) - 1) ≤ 2 * δ * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [hsub_u, div_div]
        have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
        rw [show 2 * δ * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) =
          (2 * δ * Real.log p) / ((p : ℝ) * ((p : ℝ) - 1)) by ring]
        refine div_le_div_of_nonneg_right ?_ hden.le
        have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
        nlinarith
      linarith
    have htail_lb : ∑ p ∈ primesUpTo M \ primesUpTo n, (p : ℝ) ^ (-(1 + δ)) ≤
        ∑ p ∈ primesUpTo M \ primesUpTo n, -Real.log (1 - (p : ℝ) ^ (-(1 + δ))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1.one_lt
      have hlt : (p : ℝ) ^ (-(1 + δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - (p : ℝ) ^ (-(1 + δ)))
      linarith
    have hsum1 := Finset.sum_le_sum hdiff_le
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    rw [hlogV]
    rw [hsplit_M] at heuler
    linarith
  have hS1_ub := mertens_third_step_S1 hn2
  have hS2_lb := mertens_third_step_S2 hn2 hlogn_ge
  have hlog_1p : Real.log (1 + 1 / δ) ≤ Real.log (Real.log (n : ℝ)) + δ := by
    have h1 : 1 + 1 / δ = Real.log (n : ℝ) * (1 + δ) := by dsimp [δ]; field_simp [hlogn_pos.ne']; ring
    rw [h1, Real.log_mul hlogn_pos.ne' (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)]
  have hsum_sq := sum_log_div_sq_le n
  have hfinal_log : -Real.log (sieveV n) ≤ Real.log (Real.log (n : ℝ)) + 583 / 1000 := by
    nlinarith [hδ_pos, hδ_le]
  have hexp_583 : (558 / 1000 : ℝ) ≤ Real.exp (-(583 / 1000 : ℝ)) := by
    have := exp_neg_ge_taylor5 (u := 583 / 1000) (by norm_num)
    linarith
  have hle_exp := Real.exp_le_exp.mpr (by linarith : -(Real.log (Real.log (n : ℝ)) + 583 / 1000) ≤ Real.log (sieveV n))
  rw [Real.exp_log (sieveV_pos n), neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hlogn_pos,
    inv_mul_eq_div] at hle_exp
  exact (div_le_div_of_nonneg_right hexp_583 hlogn_pos.le).trans hle_exp

end Part1

section Part23
open Finset Real
private lemma sieveV_zero : sieveV 0 = 1 := by
  have hempty : primesUpTo 0 = ∅ := by
    ext p; rw [mem_primesUpTo]
    exact ⟨fun ⟨hp, hle⟩ => absurd hle (by have := hp.two_le; omega), fun h => absurd h (Finset.notMem_empty p)⟩
  unfold sieveV; rw [hempty, Finset.prod_empty]

-- Section 1: Recursive Rosser-Iwaniec sieve divisor sets

mutual
private noncomputable def DMinus (w₀ : ℕ) (y : ℝ) : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 =>
    if (n + 1).Prime then
      DMinus w₀ y n ∪ (DPlus w₀ (y / ((n + 1 : ℕ) : ℝ)) n).image ((n + 1) * ·)
    else DMinus w₀ y n

private noncomputable def DPlus (w₀ : ℕ) (y : ℝ) : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 =>
    if (n + 1).Prime then
      if n + 1 ≤ w₀ ∨ ((n + 1 : ℕ) : ℝ) ^ 3 < y then
        DPlus w₀ y n ∪ (DMinus w₀ (y / ((n + 1 : ℕ) : ℝ)) n).image ((n + 1) * ·)
      else DPlus w₀ y n
    else DPlus w₀ y n
end

private lemma one_mem_D (w₀ : ℕ) :
    ∀ n : ℕ, ∀ y : ℝ, 1 ∈ DMinus w₀ y n ∧ 1 ∈ DPlus w₀ y n := by
  intro n
  induction n with
  | zero => intro y; simp [DMinus, DPlus]
  | succ n ih =>
    intro y
    constructor
    · unfold DMinus
      split_ifs
      · exact Finset.mem_union_left _ (ih y).1
      · exact (ih y).1
    · unfold DPlus
      split_ifs
      · exact Finset.mem_union_left _ (ih y).2
      · exact (ih y).2
      · exact (ih y).2

private lemma D_props (w₀ : ℕ) :
    ∀ n : ℕ, ∀ y : ℝ,
      (∀ d ∈ DMinus w₀ y n, 0 < d ∧ Squarefree d ∧ ∀ q ∈ d.primeFactors, q ≤ n) ∧
      (∀ d ∈ DPlus w₀ y n, 0 < d ∧ Squarefree d ∧ ∀ q ∈ d.primeFactors, q ≤ n) := by
  have step_mul : ∀ {n d : ℕ}, (n + 1).Prime → 0 < d → Squarefree d → (∀ q ∈ d.primeFactors, q ≤ n) →
      0 < (n + 1) * d ∧ Squarefree ((n + 1) * d) ∧ ∀ q ∈ ((n + 1) * d).primeFactors, q ≤ n + 1 := by
    intro n d hp hd hsq hpf
    have hndvd : ¬ (n + 1) ∣ d := fun h => by
      have hmem : n + 1 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, hd.ne'⟩
      have := hpf (n + 1) hmem; omega
    have hcop : Nat.Coprime (n + 1) d := hp.coprime_iff_not_dvd.mpr hndvd
    refine ⟨Nat.mul_pos hp.pos hd, (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq⟩, fun q hq => ?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero hd.ne', Finset.mem_union] at hq
    rcases hq with hq1 | hq2
    · have : q = n + 1 := by
        rw [hp.primeFactors, Finset.mem_singleton] at hq1; exact hq1
      omega
    · exact (hpf q hq2).trans (Nat.le_succ n)
  intro n
  induction n with
  | zero =>
    intro y
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩ <;>
    · simp only [DMinus, DPlus, Finset.mem_singleton] at hd
      subst hd
      exact ⟨Nat.one_pos, squarefree_one, fun q hq => by simp at hq⟩
  | succ n ih =>
    intro y
    have hsub : ∀ {d : ℕ}, (0 < d ∧ Squarefree d ∧ ∀ q ∈ d.primeFactors, q ≤ n) →
        0 < d ∧ Squarefree d ∧ ∀ q ∈ d.primeFactors, q ≤ n + 1 :=
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun q hq => (h3 q hq).trans (Nat.le_succ n)⟩
    constructor
    · intro d hd
      unfold DMinus at hd
      split_ifs at hd with hp
      · rcases Finset.mem_union.mp hd with h1 | h2
        · exact hsub ((ih y).1 d h1)
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
          obtain ⟨h1, h2, h3⟩ := (ih (y / ((n + 1 : ℕ) : ℝ))).2 e he
          exact step_mul hp h1 h2 h3
      · exact hsub ((ih y).1 d hd)
    · intro d hd
      unfold DPlus at hd
      split_ifs at hd with hp hcond
      · rcases Finset.mem_union.mp hd with h1 | h2
        · exact hsub ((ih y).2 d h1)
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
          obtain ⟨h1, h2, h3⟩ := (ih (y / ((n + 1 : ℕ) : ℝ))).1 e he
          exact step_mul hp h1 h2 h3
      · exact hsub ((ih y).2 d hd)
      · exact hsub ((ih y).2 d hd)

private lemma DMinus_subset_succ (w₀ : ℕ) (y : ℝ) (n : ℕ) :
    DMinus w₀ y n ⊆ DMinus w₀ y (n + 1) := by
  intro d hd; unfold DMinus; split_ifs
  · exact Finset.mem_union_left _ hd
  · exact hd

private lemma DPlus_subset_succ (w₀ : ℕ) (y : ℝ) (n : ℕ) :
    DPlus w₀ y n ⊆ DPlus w₀ y (n + 1) := by
  intro d hd; unfold DPlus; split_ifs
  · exact Finset.mem_union_left _ hd
  · exact hd
  · exact hd

/-- Parity-preserving closure of `DMinus` / `DPlus` under toggling a prime `p ≤ minFac d`. -/
private lemma D_toggle_closed (w₀ : ℕ) :
    ∀ n : ℕ, ∀ y : ℝ,
      (∀ d ∈ DMinus w₀ y n, Even d.primeFactors.card →
        ∀ p : ℕ, p.Prime → p ≤ n → (d = 1 ∨ p ≤ d.minFac) →
          (if p ∣ d then d / p else p * d) ∈ DMinus w₀ y n) ∧
      (∀ e ∈ DPlus w₀ y n, Odd e.primeFactors.card →
        ∀ p : ℕ, p.Prime → p ≤ n → p ≤ e.minFac →
          (if p ∣ e then e / p else p * e) ∈ DPlus w₀ y n) := by
  have minFac_le_of_pf : ∀ {d n : ℕ}, d ≠ 1 → 0 < d → (∀ q ∈ d.primeFactors, q ≤ n) → d.minFac ≤ n := by
    intro d n hd1 hd0 hpf
    have hprime := Nat.minFac_prime hd1
    have hdvd := Nat.minFac_dvd d
    exact hpf d.minFac (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, hd0.ne'⟩)
  have mul_pf_card : ∀ {n e : ℕ}, (n + 1).Prime → 0 < e → (∀ q ∈ e.primeFactors, q ≤ n) →
      ((n + 1) * e).primeFactors.card = e.primeFactors.card + 1 := by
    intro n e hp he hpf
    have hnot : n + 1 ∉ e.primeFactors := fun h => by have := hpf (n + 1) h; omega
    rw [Nat.primeFactors_mul hp.ne_zero he.ne', hp.primeFactors, Finset.singleton_union,
      Finset.card_insert_of_notMem hnot]
  have minFac_mul_eq : ∀ {n e : ℕ}, (n + 1).Prime → e ≠ 1 → 0 < e → (∀ q ∈ e.primeFactors, q ≤ n) →
      ((n + 1) * e).minFac = e.minFac := by
    intro n e hp he1 he0 hpf
    have hm_le : e.minFac ≤ n := minFac_le_of_pf he1 he0 hpf
    have hm_prime : e.minFac.Prime := Nat.minFac_prime he1
    have h1 : ((n + 1) * e).minFac ≤ e.minFac := by
      refine Nat.minFac_le_of_dvd hm_prime.two_le (dvd_mul_of_dvd_right (Nat.minFac_dvd e) (n + 1))
    have hne1 : (n + 1) * e ≠ 1 := by
      intro h; have := Nat.eq_one_of_mul_eq_one_right h; have := hp.two_le; omega
    have hq_prime := Nat.minFac_prime hne1
    have hq_dvd := Nat.minFac_dvd ((n + 1) * e)
    rcases hq_prime.dvd_mul.mp hq_dvd with hq_np1 | hq_e
    · have : ((n + 1) * e).minFac = n + 1 := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hq_np1
      omega
    · have h2 : e.minFac ≤ ((n + 1) * e).minFac := Nat.minFac_le_of_dvd hq_prime.two_le hq_e
      omega
  have toggle_mul : ∀ {n e p : ℕ}, (n + 1).Prime → p.Prime → p ≤ n →
      (if p ∣ (n + 1) * e then ((n + 1) * e) / p else p * ((n + 1) * e)) =
        (n + 1) * (if p ∣ e then e / p else p * e) := by
    intro n e p hp hpp hpn
    have hnot_dvd : ¬ p ∣ (n + 1) := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hpp hp).mp h; omega
    have hiff : p ∣ (n + 1) * e ↔ p ∣ e := by
      constructor
      · intro h; rcases hpp.dvd_mul.mp h with h1 | h2
        · exact absurd h1 hnot_dvd
        · exact h2
      · intro h; exact dvd_mul_of_dvd_right h (n + 1)
    by_cases hp_e : p ∣ e
    · rw [if_pos (hiff.mpr hp_e), if_pos hp_e]
      exact Nat.mul_div_assoc (n + 1) hp_e
    · rw [if_neg (mt hiff.mp hp_e), if_neg hp_e]; ring
  intro n
  induction n with
  | zero =>
    intro y
    refine ⟨fun d _ _ p hp hle _ => absurd hle (by have := hp.two_le; omega),
      fun e _ _ p hp hle _ => absurd hle (by have := hp.two_le; omega)⟩
  | succ n ih =>
    intro y
    constructor
    · intro d hd heven p hp hpn1 hmin
      unfold DMinus at hd
      split_ifs at hd with hnp1
      · rcases Finset.mem_union.mp hd with hleft | hright
        · obtain ⟨hd0, _, hpf⟩ := (D_props w₀ n y).1 d hleft
          rcases lt_or_eq_of_le hpn1 with hlt | rfl
          · exact DMinus_subset_succ w₀ y n ((ih y).1 d hleft heven p hp (Nat.lt_succ_iff.mp hlt) hmin)
          · have hd1 : d = 1 := by
              rcases hmin with rfl | hle
              · rfl
              · by_contra hne
                have := minFac_le_of_pf hne hd0 hpf; omega
            subst hd1
            have hndvd : ¬ (n + 1) ∣ 1 := fun h => by have := Nat.le_of_dvd Nat.one_pos h; have := hp.two_le; omega
            rw [if_neg hndvd, mul_one]
            unfold DMinus; rw [if_pos hnp1]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, (one_mem_D w₀ n _).2, by ring⟩)
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hright
          obtain ⟨he0, _, hepf⟩ := (D_props w₀ n _).2 e he
          have hcard := mul_pf_card hnp1 he0 hepf
          have hodd_e : Odd e.primeFactors.card := by
            rcases heven with ⟨k, hk⟩
            rw [hcard] at hk
            refine ⟨k - 1, ?_⟩; omega
          have he1 : e ≠ 1 := by
            rintro rfl; simp at hodd_e
          have hmf := minFac_mul_eq hnp1 he1 he0 hepf
          have hmf_le : e.minFac ≤ n := minFac_le_of_pf he1 he0 hepf
          have hp_min : p ≤ e.minFac := by
            rcases hmin with h1 | hle
            · have := Nat.eq_one_of_mul_eq_one_left h1; exact absurd this he1
            · rwa [hmf] at hle
          have hpn : p ≤ n := hp_min.trans hmf_le
          have he' := (ih (y / ((n + 1 : ℕ) : ℝ))).2 e he hodd_e p hp hpn hp_min
          rw [toggle_mul hnp1 hp hpn]
          unfold DMinus; rw [if_pos hnp1]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, he', rfl⟩)
      · have hpn : p ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hpn1 (fun h => hnp1 (by subst h; exact hp)))
        exact DMinus_subset_succ w₀ y n ((ih y).1 d hd heven p hp hpn hmin)
    · intro e he hodd p hp hpn1 hmin
      unfold DPlus at he
      split_ifs at he with hnp1 hcond
      · rcases Finset.mem_union.mp he with hleft | hright
        · obtain ⟨he0, _, hepf⟩ := (D_props w₀ n y).2 e hleft
          have he1 : e ≠ 1 := by rintro rfl; simp at hodd
          have hpn : p ≤ n := hmin.trans (minFac_le_of_pf he1 he0 hepf)
          exact DPlus_subset_succ w₀ y n ((ih y).2 e hleft hodd p hp hpn hmin)
        · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hright
          obtain ⟨hf0, _, hfpf⟩ := (D_props w₀ n _).1 f hf
          have hcard := mul_pf_card hnp1 hf0 hfpf
          have heven_f : Even f.primeFactors.card := by
            rcases hodd with ⟨k, hk⟩
            rw [hcard] at hk
            exact ⟨k, by omega⟩
          by_cases hf1 : f = 1
          · subst hf1
            rw [mul_one]
            rcases lt_or_eq_of_le hpn1 with hlt | rfl
            · have hndvd : ¬ p ∣ (n + 1) := fun h => by
                have := (Nat.prime_dvd_prime_iff_eq hp hnp1).mp h; omega
              rw [if_neg hndvd]
              have hf' := (ih (y / ((n + 1 : ℕ) : ℝ))).1 1 hf heven_f p hp (Nat.lt_succ_iff.mp hlt) (Or.inl rfl)
              have hndvd1 : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd Nat.one_pos h; have := hp.two_le; omega
              rw [if_neg hndvd1, mul_one] at hf'
              unfold DPlus; rw [if_pos hnp1, if_pos hcond]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hf', by ring⟩)
            · rw [if_pos dvd_rfl, Nat.div_self hnp1.pos]
              exact (one_mem_D w₀ (n + 1) y).2
          · have hmf := minFac_mul_eq hnp1 hf1 hf0 hfpf
            have hmf_le : f.minFac ≤ n := minFac_le_of_pf hf1 hf0 hfpf
            have hp_min : p ≤ f.minFac := by rwa [hmf] at hmin
            have hpn : p ≤ n := hp_min.trans hmf_le
            have hf' := (ih (y / ((n + 1 : ℕ) : ℝ))).1 f hf heven_f p hp hpn (Or.inr hp_min)
            rw [toggle_mul hnp1 hp hpn]
            unfold DPlus; rw [if_pos hnp1, if_pos hcond]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hf', rfl⟩)
      · obtain ⟨he0, _, hepf⟩ := (D_props w₀ n y).2 e he
        have he1 : e ≠ 1 := by rintro rfl; simp at hodd
        have hpn : p ≤ n := hmin.trans (minFac_le_of_pf he1 he0 hepf)
        exact DPlus_subset_succ w₀ y n ((ih y).2 e he hodd p hp hpn hmin)
      · obtain ⟨he0, _, hepf⟩ := (D_props w₀ n y).2 e he
        have he1 : e ≠ 1 := by rintro rfl; simp at hodd
        have hpn : p ≤ n := hmin.trans (minFac_le_of_pf he1 he0 hepf)
        exact DPlus_subset_succ w₀ y n ((ih y).2 e he hodd p hp hpn hmin)

/-- Full Condition 3 of `H1` for `U` and `V` constructed from `DMinus w₀ D z`. -/
private lemma DMinus_UV_conds (w₀ : ℕ) (D : ℝ) (z : ℕ) :
    let U := (DMinus w₀ D z).filter (fun d => Even d.primeFactors.card)
    let V := (DMinus w₀ D z).filter (fun d => Odd d.primeFactors.card)
    (∀ d ∈ U, 0 < d) ∧ (∀ d ∈ V, 0 < d) ∧
    (∀ d ∈ U, d = 1 ∨ d.minFac ≤ z) ∧
    (∀ d ∈ U, ∀ p : ℕ, p.Prime → p ≤ z → (d = 1 ∨ p ≤ d.minFac) →
      ¬ p * p ∣ d ∧ (if p ∣ d then d / p else p * d) ∈ V) := by
  intro U V
  have hU_mem : ∀ d ∈ U, d ∈ DMinus w₀ D z ∧ Even d.primeFactors.card := fun d hd => Finset.mem_filter.mp hd
  have hV_mem : ∀ d ∈ V, d ∈ DMinus w₀ D z ∧ Odd d.primeFactors.card := fun d hd => Finset.mem_filter.mp hd
  refine ⟨fun d hd => ((D_props w₀ z D).1 d (hU_mem d hd).1).1,
    fun d hd => ((D_props w₀ z D).1 d (hV_mem d hd).1).1, fun d hd => ?_, fun d hd p hp hpz hmin => ?_⟩
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · obtain ⟨hd0, _, hpf⟩ := (D_props w₀ z D).1 d (hU_mem d hd).1
      exact Or.inr (hpf d.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hd1, Nat.minFac_dvd d, hd0.ne'⟩))
  · obtain ⟨hdD, heven⟩ := hU_mem d hd
    obtain ⟨hd0, hsq, _⟩ := (D_props w₀ z D).1 d hdD
    have hnsq : ¬ p * p ∣ d := fun h => hp.ne_one (Nat.isUnit_iff.mp (hsq p h))
    refine ⟨hnsq, Finset.mem_filter.mpr ⟨(D_toggle_closed w₀ z D).1 d hdD heven p hp hpz hmin, ?_⟩⟩
    split_ifs with hdvd
    · have hpf_eq : d.primeFactors = insert p (d / p).primeFactors := by
        have hmul : p * (d / p) = d := Nat.mul_div_cancel' hdvd
        have hdp_pos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd0 hdvd) hp.pos
        conv_lhs => rw [← hmul]
        rw [Nat.primeFactors_mul hp.ne_zero hdp_pos.ne', hp.primeFactors, Finset.singleton_union]
      have hnot : p ∉ (d / p).primeFactors := by
        intro hmem
        have hdvd2 : p ∣ d / p := (Nat.mem_primeFactors.mp hmem).2.1
        have : p * p ∣ d := by
          obtain ⟨k, hk⟩ := hdvd2
          refine ⟨k, ?_⟩
          have hmul := Nat.mul_div_cancel' hdvd
          rw [hk] at hmul; linarith
        exact hnsq this
      have hcard : d.primeFactors.card = (d / p).primeFactors.card + 1 := by
        rw [hpf_eq, Finset.card_insert_of_notMem hnot]
      rcases heven with ⟨k, hk⟩; rw [hcard] at hk
      exact ⟨k - 1, by omega⟩
    · have hnot : p ∉ d.primeFactors := fun h => hdvd (Nat.mem_primeFactors.mp h).2.1
      have hcard : (p * d).primeFactors.card = d.primeFactors.card + 1 := by
        rw [Nat.primeFactors_mul hp.ne_zero hd0.ne', hp.primeFactors, Finset.singleton_union,
          Finset.card_insert_of_notMem hnot]
      rcases heven with ⟨k, hk⟩; rw [hcard, hk]; exact ⟨k, by omega⟩

-- Section 2: Sharp Divisor Upper Bound `d ≤ P₀ * max D z`

private def bigPart (w₀ d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (w₀ < ·), p

private def smallPart (w₀ d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (· ≤ w₀), p

private def P0 (w₀ : ℕ) : ℕ :=
  ∏ p ∈ primesUpTo w₀, p

private lemma P0_pos (w₀ : ℕ) : 0 < P0 w₀ :=
  Finset.prod_pos fun _ hp => (mem_primesUpTo.mp hp).1.pos

private lemma bigPart_mul_smallPart {w₀ d : ℕ} (hd : 0 < d) (hsq : Squarefree d) :
    smallPart w₀ d * bigPart w₀ d = d := by
  have hprod_pf : ∏ p ∈ d.primeFactors, p = d := by
    have h1 := Nat.prod_factorization_pow_eq_self hd.ne'
    have h2 : ∏ p ∈ d.primeFactors, p ^ d.factorization p = ∏ p ∈ d.primeFactors, p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := (Nat.mem_primeFactors.mp hp).1
      have hdvd := (Nat.mem_primeFactors.mp hp).2.1
      have hge1 : 1 ≤ d.factorization p := hpp.dvd_iff_one_le_factorization hd.ne' |>.mp hdvd
      have hle1 : d.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ d.factorization p := by omega
        have hp2 : p ^ 2 ∣ d := (hpp.pow_dvd_iff_le_factorization hd.ne').mpr h2
        rw [sq] at hp2
        exact hpp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
      have : d.factorization p = 1 := by omega
      rw [this, pow_one]
    rw [← h2]; exact h1
  unfold smallPart bigPart
  rw [← Finset.prod_union]
  · convert hprod_pf using 2
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hle : p ≤ w₀
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega

private lemma smallPart_le_P0 (w₀ d : ℕ) : smallPart w₀ d ≤ P0 w₀ := by
  unfold smallPart P0
  refine Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => ?_) (fun p hp _ => (mem_primesUpTo.mp hp).1.pos)
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
  exact mem_primesUpTo.mpr ⟨hp.1.1, hp.2⟩

private lemma bigPart_mul_prime {w₀ n e : ℕ} (hp : (n + 1).Prime) (he : 0 < e)
    (hpf : ∀ q ∈ e.primeFactors, q ≤ n) :
    bigPart w₀ ((n + 1) * e) = if w₀ < n + 1 then (n + 1) * bigPart w₀ e else bigPart w₀ e := by
  have hnot : n + 1 ∉ e.primeFactors := fun h => by have := hpf (n + 1) h; omega
  unfold bigPart
  rw [Nat.primeFactors_mul hp.ne_zero he.ne', hp.primeFactors, Finset.singleton_union,
    Finset.filter_insert]
  split_ifs with hgt
  · rw [Finset.prod_insert (fun h => hnot (Finset.mem_filter.mp h).1)]
  · rfl

private lemma D_bigPart_le (w₀ : ℕ) :
    ∀ n : ℕ, ∀ y : ℝ,
      (∀ d ∈ DPlus w₀ y n, bigPart w₀ d = 1 ∨ (bigPart w₀ d : ℝ) ≤ y) ∧
      (∀ d ∈ DMinus w₀ y n, bigPart w₀ d = 1 ∨ (bigPart w₀ d : ℝ) ≤ max y (n : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro y
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩ <;>
    · simp only [DPlus, DMinus, Finset.mem_singleton] at hd
      subst hd; exact Or.inl (by simp [bigPart])
  | succ n ih =>
    intro y
    have hmono_M : ∀ {a : ℝ}, a ≤ max y (n : ℝ) → a ≤ max y ((n + 1 : ℕ) : ℝ) := fun h =>
      h.trans (max_le_max_left y (by exact_mod_cast Nat.le_succ n))
    constructor
    · intro d hd
      unfold DPlus at hd
      split_ifs at hd with hp hcond
      · rcases Finset.mem_union.mp hd with hleft | hright
        · exact (ih y).1 d hleft
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hright
          obtain ⟨he0, _, hepf⟩ := (D_props w₀ n _).1 e he
          rw [bigPart_mul_prime hp he0 hepf]
          split_ifs with hgt
          · have hcube : ((n + 1 : ℕ) : ℝ) ^ 3 < y := hcond.resolve_left (by omega)
            have hp_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hp2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hp.two_le
            rcases (ih (y / ((n + 1 : ℕ) : ℝ))).2 e he with he1 | hele
            · rw [he1, mul_one]; right; nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]
            · right
              have hnp : (n : ℝ) ≤ y / ((n + 1 : ℕ) : ℝ) := by
                rw [le_div_iff₀ hp_pos]
                have hlt : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
                nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]
              have hmax : max (y / ((n + 1 : ℕ) : ℝ)) (n : ℝ) = y / ((n + 1 : ℕ) : ℝ) :=
                max_eq_left hnp
              rw [hmax] at hele
              rw [Nat.cast_mul]
              have := mul_le_mul_of_nonneg_left hele hp_pos.le
              rwa [mul_div_cancel₀ _ hp_pos.ne'] at this
          · have hall : e.primeFactors.filter (w₀ < ·) = ∅ := by
              ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hq; have := hepf q hq; omega
            exact Or.inl (by simp [bigPart, hall])
      · exact (ih y).1 d hd
      · exact (ih y).1 d hd
    · intro d hd
      unfold DMinus at hd
      split_ifs at hd with hp
      · rcases Finset.mem_union.mp hd with hleft | hright
        · rcases (ih y).2 d hleft with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (hmono_M h2)
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hright
          obtain ⟨he0, _, hepf⟩ := (D_props w₀ n _).2 e he
          rw [bigPart_mul_prime hp he0 hepf]
          split_ifs with hgt
          · have hp_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            rcases (ih (y / ((n + 1 : ℕ) : ℝ))).1 e he with he1 | hele
            · rw [he1, mul_one]; exact Or.inr (le_max_right y _)
            · right; rw [Nat.cast_mul]
              have := mul_le_mul_of_nonneg_left hele hp_pos.le
              rw [mul_div_cancel₀ _ hp_pos.ne'] at this
              exact this.trans (le_max_left y _)
          · have hall : e.primeFactors.filter (w₀ < ·) = ∅ := by
              ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hq; have := hepf q hq; omega
            exact Or.inl (by simp [bigPart, hall])
      · rcases (ih y).2 d hd with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (hmono_M h2)

private lemma DMinus_card_le (w₀ : ℕ) {D : ℝ} {z : ℕ} (hD : (z : ℝ) ≤ D) (hD1 : 1 ≤ D) :
    ((DMinus w₀ D z).card : ℝ) ≤ (P0 w₀ : ℝ) * D := by
  have hsub : DMinus w₀ D z ⊆ Finset.Icc 1 (Nat.floor ((P0 w₀ : ℝ) * D)) := by
    intro d hd
    obtain ⟨hd0, hsq, _⟩ := (D_props w₀ z D).1 d hd
    refine Finset.mem_Icc.mpr ⟨hd0, Nat.le_floor ?_⟩
    have hmul := bigPart_mul_smallPart (w₀ := w₀) hd0 hsq
    have hsm : (smallPart w₀ d : ℝ) ≤ (P0 w₀ : ℝ) := by exact_mod_cast smallPart_le_P0 w₀ d
    have hbg : (bigPart w₀ d : ℝ) ≤ D := by
      rcases (D_bigPart_le w₀ z D).2 d hd with h1 | h2
      · rw [h1, Nat.cast_one]; exact hD1
      · rwa [max_eq_left hD] at h2
    have hmulR : (d : ℝ) = (smallPart w₀ d : ℝ) * (bigPart w₀ d : ℝ) := by exact_mod_cast hmul.symm
    rw [hmulR]
    exact mul_le_mul hsm hbg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcard : (DMinus w₀ D z).card ≤ Nat.floor ((P0 w₀ : ℝ) * D) := by
    calc (DMinus w₀ D z).card ≤ (Finset.Icc 1 (Nat.floor ((P0 w₀ : ℝ) * D))).card := Finset.card_le_card hsub
      _ = Nat.floor ((P0 w₀ : ℝ) * D) := by simp
  calc ((DMinus w₀ D z).card : ℝ) ≤ (Nat.floor ((P0 w₀ : ℝ) * D) : ℝ) := by exact_mod_cast hcard
    _ ≤ (P0 w₀ : ℝ) * D := Nat.floor_le (by positivity)

-- Section 3: Exact Buchstab Recursion Identities for `SMinus` and `SPlus`

private noncomputable def sgn (d : ℕ) : ℝ :=
  if Even d.primeFactors.card then 1 else -1

private noncomputable def S_of (D : Finset ℕ) : ℝ :=
  ∑ d ∈ D, sgn d / (d : ℝ)

private noncomputable def SMinus (w₀ : ℕ) (y : ℝ) (n : ℕ) : ℝ :=
  S_of (DMinus w₀ y n)

private noncomputable def SPlus (w₀ : ℕ) (y : ℝ) (n : ℕ) : ℝ :=
  S_of (DPlus w₀ y n)

private lemma S_of_union_mul {n : ℕ} (hp : (n + 1).Prime) {A B : Finset ℕ}
    (hA : ∀ d ∈ A, 0 < d ∧ ∀ q ∈ d.primeFactors, q ≤ n)
    (hB : ∀ e ∈ B, 0 < e ∧ ∀ q ∈ e.primeFactors, q ≤ n) :
    S_of (A ∪ B.image ((n + 1) * ·)) = S_of A - (1 / ((n + 1 : ℕ) : ℝ)) * S_of B := by
  have hdisj : Disjoint A (B.image ((n + 1) * ·)) := by
    rw [Finset.disjoint_left]
    intro d hdA hdB
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hdB
    obtain ⟨hd0, hpf⟩ := hA _ hdA
    have hmem : n + 1 ∈ ((n + 1) * e).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, hd0.ne'⟩
    have := hpf (n + 1) hmem; omega
  unfold S_of
  rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  have himg : ∑ e ∈ B, sgn ((n + 1) * e) / (((n + 1) * e : ℕ) : ℝ) =
      -(1 / ((n + 1 : ℕ) : ℝ)) * ∑ e ∈ B, sgn e / (e : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨he0, hpf⟩ := hB e he
    have hnot : n + 1 ∉ e.primeFactors := fun h => by have := hpf (n + 1) h; omega
    have hcard : ((n + 1) * e).primeFactors.card = e.primeFactors.card + 1 := by
      rw [Nat.primeFactors_mul hp.ne_zero he0.ne', hp.primeFactors, Finset.singleton_union,
        Finset.card_insert_of_notMem hnot]
    have hsgn : sgn ((n + 1) * e) = -sgn e := by
      unfold sgn; simp only [hcard, Nat.even_add_one]
      split_ifs <;> ring
    rw [hsgn, Nat.cast_mul]; ring
  rw [himg]; ring

private lemma SMinus_succ (w₀ : ℕ) (y : ℝ) (n : ℕ) :
    SMinus w₀ y (n + 1) =
      if (n + 1).Prime then
        SMinus w₀ y n - (1 / ((n + 1 : ℕ) : ℝ)) * SPlus w₀ (y / ((n + 1 : ℕ) : ℝ)) n
      else SMinus w₀ y n := by
  change S_of (DMinus w₀ y (n + 1)) = _
  rw [DMinus]
  split_ifs with hp
  · exact S_of_union_mul hp
      (fun d hd => ⟨((D_props w₀ n y).1 d hd).1, ((D_props w₀ n y).1 d hd).2.2⟩)
      (fun e he => ⟨((D_props w₀ n _).2 e he).1, ((D_props w₀ n _).2 e he).2.2⟩)
  · rfl

private lemma SPlus_succ (w₀ : ℕ) (y : ℝ) (n : ℕ) :
    SPlus w₀ y (n + 1) =
      if (n + 1).Prime then
        if n + 1 ≤ w₀ ∨ ((n + 1 : ℕ) : ℝ) ^ 3 < y then
          SPlus w₀ y n - (1 / ((n + 1 : ℕ) : ℝ)) * SMinus w₀ (y / ((n + 1 : ℕ) : ℝ)) n
        else SPlus w₀ y n
      else SPlus w₀ y n := by
  change S_of (DPlus w₀ y (n + 1)) = _
  rw [DPlus]
  split_ifs with hp hcond
  · exact S_of_union_mul hp
      (fun d hd => ⟨((D_props w₀ n y).2 d hd).1, ((D_props w₀ n y).2 d hd).2.2⟩)
      (fun e he => ⟨((D_props w₀ n _).1 e he).1, ((D_props w₀ n _).1 e he).2.2⟩)
  · rfl
  · rfl

private lemma S_eq_sieveV_of_le (w₀ : ℕ) :
    ∀ n : ℕ, n ≤ w₀ → ∀ y : ℝ, SMinus w₀ y n = sieveV n ∧ SPlus w₀ y n = sieveV n := by
  intro n
  induction n with
  | zero =>
    intro _ y
    have h1 : S_of {1} = 1 := by simp [S_of, sgn]
    exact ⟨by unfold SMinus DMinus; rw [h1, sieveV_zero],
      by unfold SPlus DPlus; rw [h1, sieveV_zero]⟩
  | succ n ih =>
    intro hle y
    have hle' : n ≤ w₀ := by omega
    rw [SMinus_succ, SPlus_succ, sieveV_succ]
    split_ifs with hp hcond
    · rw [(ih hle' y).1, (ih hle' y).2, (ih hle' _).1, (ih hle' _).2]
      constructor <;> ring
    · exact absurd (Or.inl hle) hcond
    · exact ih hle' y

private lemma SMinus_buchstab (w₀ : ℕ) (y : ℝ) (n : ℕ) :
    sieveV n - SMinus w₀ y n =
      ∑ p ∈ primesUpTo n \ primesUpTo w₀,
        (1 / (p : ℝ)) * (SPlus w₀ (y / (p : ℝ)) (p - 1) - sieveV (p - 1)) := by
  induction n with
  | zero =>
    have h0 := (S_eq_sieveV_of_le w₀ 0 (Nat.zero_le w₀) y).1
    have hempty : primesUpTo 0 \ primesUpTo w₀ = ∅ := by
      ext p; simp only [Finset.mem_sdiff, mem_primesUpTo, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hp, hle⟩; exact absurd hle (by have := hp.two_le; omega)
    rw [h0, hempty, Finset.sum_empty, sub_self]
  | succ n ih =>
    rw [SMinus_succ, sieveV_succ, primesUpTo_succ]
    split_ifs with hp
    · by_cases hle : n + 1 ≤ w₀
      · have hmem_w : n + 1 ∈ primesUpTo w₀ := mem_primesUpTo.mpr ⟨hp, hle⟩
        have hins : insert (n + 1) (primesUpTo n) \ primesUpTo w₀ = primesUpTo n \ primesUpTo w₀ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hnw⟩
            · exact absurd hmem_w hnw
            · exact ⟨hx, hnw⟩
          · rintro ⟨hx, hnw⟩; exact ⟨Or.inr hx, hnw⟩
        rw [hins, (S_eq_sieveV_of_le w₀ n (by omega) y).1, (S_eq_sieveV_of_le w₀ n (by omega) _).2]
        have heq := ih
        rw [(S_eq_sieveV_of_le w₀ n (by omega) y).1, sub_self] at heq
        rw [← heq]; ring
      · have hnot : n + 1 ∉ primesUpTo n := by rw [mem_primesUpTo]; omega
        have hnotw : n + 1 ∉ primesUpTo w₀ := by rw [mem_primesUpTo]; omega
        have hins : insert (n + 1) (primesUpTo n) \ primesUpTo w₀ =
            insert (n + 1) (primesUpTo n \ primesUpTo w₀) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨hx, hnw⟩ => hx.elim Or.inl (fun h => Or.inr ⟨h, hnw⟩),
            fun hx => hx.elim (fun h => ⟨Or.inl h, h ▸ hnotw⟩) (fun ⟨h, hnw⟩ => ⟨Or.inr h, hnw⟩)⟩
        rw [hins, Finset.sum_insert (fun h => hnot (Finset.mem_sdiff.mp h).1), ← ih]
        simp only [Nat.add_sub_cancel]; ring
    · exact ih

private lemma SPlus_buchstab (w₀ : ℕ) (y : ℝ) (n : ℕ) :
    SPlus w₀ y n - sieveV n =
      ∑ p ∈ (primesUpTo n \ primesUpTo w₀).filter (fun p : ℕ => y ≤ (p : ℝ) ^ 3),
        sieveV (p - 1) / (p : ℝ) +
      ∑ p ∈ (primesUpTo n \ primesUpTo w₀).filter (fun p : ℕ => (p : ℝ) ^ 3 < y),
        (1 / (p : ℝ)) * (sieveV (p - 1) - SMinus w₀ (y / (p : ℝ)) (p - 1)) := by
  induction n with
  | zero =>
    have h0 := (S_eq_sieveV_of_le w₀ 0 (Nat.zero_le w₀) y).2
    have hempty : primesUpTo 0 \ primesUpTo w₀ = ∅ := by
      ext p; simp only [Finset.mem_sdiff, mem_primesUpTo, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hp, hle⟩; exact absurd hle (by have := hp.two_le; omega)
    rw [h0, hempty]; simp
  | succ n ih =>
    rw [SPlus_succ, sieveV_succ, primesUpTo_succ]
    split_ifs with hp hcond
    · by_cases hle : n + 1 ≤ w₀
      · have hmem_w : n + 1 ∈ primesUpTo w₀ := mem_primesUpTo.mpr ⟨hp, hle⟩
        have hins : insert (n + 1) (primesUpTo n) \ primesUpTo w₀ = primesUpTo n \ primesUpTo w₀ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨hx, hnw⟩ => hx.elim (fun h => absurd (h ▸ hmem_w) hnw) (fun h => ⟨h, hnw⟩),
            fun ⟨h, hnw⟩ => ⟨Or.inr h, hnw⟩⟩
        rw [hins, (S_eq_sieveV_of_le w₀ n (by omega) y).2, (S_eq_sieveV_of_le w₀ n (by omega) _).1]
        have heq := ih
        rw [(S_eq_sieveV_of_le w₀ n (by omega) y).2, sub_self] at heq
        rw [← heq]; ring
      · have hlt : ((n + 1 : ℕ) : ℝ) ^ 3 < y := hcond.resolve_left hle
        have hnot : n + 1 ∉ primesUpTo n := by rw [mem_primesUpTo]; omega
        have hnotw : n + 1 ∉ primesUpTo w₀ := by rw [mem_primesUpTo]; omega
        have hins : insert (n + 1) (primesUpTo n) \ primesUpTo w₀ =
            insert (n + 1) (primesUpTo n \ primesUpTo w₀) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨hx, hnw⟩ => hx.elim Or.inl (fun h => Or.inr ⟨h, hnw⟩),
            fun hx => hx.elim (fun h => ⟨Or.inl h, h ▸ hnotw⟩) (fun ⟨h, hnw⟩ => ⟨Or.inr h, hnw⟩)⟩
        rw [hins, Finset.filter_insert, Finset.filter_insert, if_neg (not_le.mpr hlt), if_pos hlt,
          Finset.sum_insert (fun h => hnot (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)]
        simp only [Nat.add_sub_cancel]; linarith
    · have hgt : ¬ n + 1 ≤ w₀ := fun h => hcond (Or.inl h)
      have hge : y ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := not_lt.mp (fun h => hcond (Or.inr h))
      have hnot : n + 1 ∉ primesUpTo n := by rw [mem_primesUpTo]; omega
      have hnotw : n + 1 ∉ primesUpTo w₀ := by rw [mem_primesUpTo]; omega
      have hins : insert (n + 1) (primesUpTo n) \ primesUpTo w₀ =
          insert (n + 1) (primesUpTo n \ primesUpTo w₀) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨hx, hnw⟩ => hx.elim Or.inl (fun h => Or.inr ⟨h, hnw⟩),
          fun hx => hx.elim (fun h => ⟨Or.inl h, h ▸ hnotw⟩) (fun ⟨h, hnw⟩ => ⟨Or.inr h, hnw⟩)⟩
      rw [hins, Finset.filter_insert, Finset.filter_insert, if_pos hge, if_neg (not_lt.mpr hge),
        Finset.sum_insert (fun h => hnot (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)]
      simp only [Nat.add_sub_cancel]; linarith [show sieveV n / ((n + 1 : ℕ) : ℝ) =
        (1 / ((n + 1 : ℕ) : ℝ)) * sieveV n by ring]
    · exact ih

private lemma SMinus_eq_UV_diff (w₀ : ℕ) (D : ℝ) (z : ℕ) (h : ℝ) :
    let U := (DMinus w₀ D z).filter (fun d => Even d.primeFactors.card)
    let V := (DMinus w₀ D z).filter (fun d => Odd d.primeFactors.card)
    (∑ d ∈ U, h / (d : ℝ)) - (∑ d ∈ V, h / (d : ℝ)) = h * SMinus w₀ D z := by
  intro U V
  have hpart : DMinus w₀ D z = U ∪ V := by
    ext d; simp only [U, V, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd; rcases Nat.even_or_odd d.primeFactors.card with he | ho
      · exact Or.inl ⟨hd, he⟩
      · exact Or.inr ⟨hd, ho⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro d hU hV
    exact (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hU).2) (Finset.mem_filter.mp hV).2
  unfold SMinus S_of
  rw [hpart, Finset.sum_union hdisj, mul_add, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ d ∈ U, h * (sgn d / (d : ℝ)) = ∑ d ∈ U, h / (d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have he := (Finset.mem_filter.mp hd).2
    simp only [sgn, if_pos he]; ring
  have h2 : ∑ d ∈ V, h * (sgn d / (d : ℝ)) = -(∑ d ∈ V, h / (d : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ho := (Finset.mem_filter.mp hd).2
    have hne : ¬ Even d.primeFactors.card := Nat.not_even_iff_odd.mpr ho
    simp only [sgn, if_neg hne]; ring
  rw [h1, h2]; ring

-- Section 4: Concrete 90-bin Rational Super-Solution Table (`K = 15`, `S = 100000`, `A = 5/100000`)

private def P_list : List ℕ :=
  [272583, 249266, 228691, 210403, 194040, 179313, 165989, 153876, 142816, 132678,
   123351, 114742, 106770, 99368, 92476, 86043, 80026, 74385, 69085, 64097,
   59395, 54953, 50752, 46772, 42996, 39408, 35996, 32746, 29648, 26690,
   23863, 20824, 18183, 15883, 13876, 12124, 10591, 9249, 8074, 7043,
   6140, 5348, 4653, 4043, 3509, 3042, 2632, 2274, 1961, 1688,
   1451, 1244, 1064, 909, 775, 659, 559, 474, 401, 339,
   286, 242, 204, 172, 146, 123, 104, 88, 74, 63,
   53, 45, 38, 32, 28, 24, 20, 17, 15, 13,
   11, 10, 9, 8, 7, 7, 6, 6, 5, 5]

private def Q_list : List ℕ :=
  [1000003, 1000003, 1000003, 1000003, 1000003, 1000003, 1000003, 1000003, 1000003, 1000003,
   1000003, 1000003, 1000003, 1000003, 1000003, 115371, 102813, 91771, 82026, 73394,
   65726, 58894, 52794, 47336, 42442, 38047, 34096, 30539, 27333, 24442,
   21834, 19480, 17354, 15435, 13704, 12141, 10733, 9465, 8324, 7299,
   6381, 5560, 4828, 4177, 3602, 3095, 2651, 2271, 1945, 1665,
   1425, 1219, 1042, 890, 760, 648, 552, 470, 399, 339,
   288, 244, 206, 174, 147, 124, 105, 89, 75, 63,
   53, 45, 38, 32, 27, 23, 20, 17, 15, 13,
   11, 10, 9, 8, 7, 7, 6, 6, 5, 5]

private def P_tbl (i : ℕ) : ℕ := P_list.getD i 5
private def Q_tbl (i : ℕ) : ℕ := Q_list.getD i 5

private def sumRange (f : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  (Finset.Ico lo hi).sum f

private lemma table_check_mono :
    (∀ i ∈ Finset.range 89, P_tbl (i + 1) ≤ P_tbl i ∧ Q_tbl (i + 1) ≤ Q_tbl i) ∧
    5 ≤ P_tbl 89 ∧ 5 ≤ Q_tbl 89 ∧ Q_tbl 44 = 3602 := by
  decide

private lemma table_check_P :
    ∀ i ∈ Finset.range 90,
      1003 * ((if i < 30 then (30 - i) * 2000000 else 0) +
        20 * sumRange Q_tbl (max 15 (i - 15)) 90 + 1920) + 2000 * (15 + i) ≤
      20000 * (15 + i) * P_tbl i := by
  decide

private lemma table_check_Q :
    ∀ i ∈ Finset.Ico 15 90,
      1003 * (20 * sumRange P_tbl (i - 15) 90 + 1920) + 2000 * (15 + i) ≤
      20000 * (15 + i) * Q_tbl i := by
  decide

private lemma table_check_T :
    ∀ m ∈ Finset.range 15,
      20250 * (1003 * (20 * sumRange (fun j => max (P_tbl j) (Q_tbl j)) (75 + m) 90 + 1920) +
        2000 * (105 + m)) ≤
      100000 * (105 + m) * (20250 - 1350 * (m + 1) + 45 * (m + 1) ^ 2 - (m + 1) ^ 3) := by
  decide

private lemma P_tbl_anti {i j : ℕ} (hij : i ≤ j) (hj : j < 90) : P_tbl j ≤ P_tbl i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (table_check_mono.1 j (Finset.mem_range.mpr (by omega))).1.trans
        (ih (Nat.lt_succ_iff.mp hlt) (by omega))

private lemma Q_tbl_anti {i j : ℕ} (hij : i ≤ j) (hj : j < 90) : Q_tbl j ≤ Q_tbl i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (table_check_mono.1 j (Finset.mem_range.mpr (by omega))).2.trans
        (ih (Nat.lt_succ_iff.mp hlt) (by omega))

private noncomputable def P_tilde (s : ℝ) : ℝ :=
  if s < 7 then (P_tbl (Nat.floor ((s - 1) * 15)) : ℝ) / 100000
  else (5 / 100000 : ℝ) * Real.exp (-(s - 7))

private noncomputable def Q_tilde (s : ℝ) : ℝ :=
  if s < 7 then (Q_tbl (Nat.floor ((s - 1) * 15)) : ℝ) / 100000
  else (5 / 100000 : ℝ) * Real.exp (-(s - 7))

private lemma P_tilde_ge_A {s : ℝ} (hs : s < 7) (hs1 : 1 ≤ s) : (5 / 100000 : ℝ) ≤ P_tilde s := by
  unfold P_tilde; rw [if_pos hs]
  have hlt90 : Nat.floor ((s - 1) * 15) < 90 := by
    rw [Nat.floor_lt (by linarith)]; norm_num; linarith
  have h5 : 5 ≤ P_tbl (Nat.floor ((s - 1) * 15)) :=
    table_check_mono.2.1.trans (P_tbl_anti (by omega) (by norm_num))
  exact div_le_div_of_nonneg_right (by exact_mod_cast h5) (by norm_num)

private lemma Q_tilde_ge_A {s : ℝ} (hs : s < 7) (hs1 : 1 ≤ s) : (5 / 100000 : ℝ) ≤ Q_tilde s := by
  unfold Q_tilde; rw [if_pos hs]
  have hlt90 : Nat.floor ((s - 1) * 15) < 90 := by
    rw [Nat.floor_lt (by linarith)]; norm_num; linarith
  have h5 : 5 ≤ Q_tbl (Nat.floor ((s - 1) * 15)) :=
    table_check_mono.2.2.1.trans (Q_tbl_anti (by omega) (by norm_num))
  exact div_le_div_of_nonneg_right (by exact_mod_cast h5) (by norm_num)

private lemma P_tilde_pos {s : ℝ} (hs : 1 ≤ s) : 0 < P_tilde s := by
  by_cases h7 : s < 7
  · exact lt_of_lt_of_le (by norm_num) (P_tilde_ge_A h7 hs)
  · unfold P_tilde; rw [if_neg h7]; positivity

private lemma Q_tilde_pos {s : ℝ} (hs : 1 ≤ s) : 0 < Q_tilde s := by
  by_cases h7 : s < 7
  · exact lt_of_lt_of_le (by norm_num) (Q_tilde_ge_A h7 hs)
  · unfold Q_tilde; rw [if_neg h7]; positivity

private lemma P_tilde_anti {s₁ s₂ : ℝ} (h1 : 1 ≤ s₁) (h12 : s₁ ≤ s₂) : P_tilde s₂ ≤ P_tilde s₁ := by
  by_cases h7₁ : s₁ < 7
  · by_cases h7₂ : s₂ < 7
    · unfold P_tilde; rw [if_pos h7₁, if_pos h7₂]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hlt90 : Nat.floor ((s₂ - 1) * 15) < 90 := by rw [Nat.floor_lt (by linarith)]; norm_num; linarith
      have hle : Nat.floor ((s₁ - 1) * 15) ≤ Nat.floor ((s₂ - 1) * 15) :=
        Nat.floor_mono (by linarith)
      exact_mod_cast P_tbl_anti hle hlt90
    · push Not at h7₂
      have htail : P_tilde s₂ ≤ 5 / 100000 := by
        unfold P_tilde; rw [if_neg (not_lt.mpr h7₂)]
        have : Real.exp (-(s₂ - 7)) ≤ 1 := by
          have := Real.exp_le_exp.mpr (show -(s₂ - 7) ≤ 0 by linarith); simpa using this
        nlinarith
      exact htail.trans (P_tilde_ge_A h7₁ h1)
  · push Not at h7₁
    have h7₂ : ¬ s₂ < 7 := by linarith
    unfold P_tilde; rw [if_neg (not_lt.mpr h7₁), if_neg h7₂]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

private lemma Q_tilde_anti {s₁ s₂ : ℝ} (h1 : 1 ≤ s₁) (h12 : s₁ ≤ s₂) : Q_tilde s₂ ≤ Q_tilde s₁ := by
  by_cases h7₁ : s₁ < 7
  · by_cases h7₂ : s₂ < 7
    · unfold Q_tilde; rw [if_pos h7₁, if_pos h7₂]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have hlt90 : Nat.floor ((s₂ - 1) * 15) < 90 := by rw [Nat.floor_lt (by linarith)]; norm_num; linarith
      have hle : Nat.floor ((s₁ - 1) * 15) ≤ Nat.floor ((s₂ - 1) * 15) :=
        Nat.floor_mono (by linarith)
      exact_mod_cast Q_tbl_anti hle hlt90
    · push Not at h7₂
      have htail : Q_tilde s₂ ≤ 5 / 100000 := by
        unfold Q_tilde; rw [if_neg (not_lt.mpr h7₂)]
        have : Real.exp (-(s₂ - 7)) ≤ 1 := by
          have := Real.exp_le_exp.mpr (show -(s₂ - 7) ≤ 0 by linarith); simpa using this
        nlinarith
      exact htail.trans (Q_tilde_ge_A h7₁ h1)
  · push Not at h7₁
    have h7₂ : ¬ s₂ < 7 := by linarith
    unfold Q_tilde; rw [if_neg (not_lt.mpr h7₁), if_neg h7₂]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

private lemma Q_tilde_at_395 {s : ℝ} (hs : 395 / 100 ≤ s) : Q_tilde s ≤ 3602 / 100000 := by
  refine (Q_tilde_anti (by norm_num) hs).trans ?_
  unfold Q_tilde; rw [if_pos (by norm_num : (395 / 100 : ℝ) < 7)]
  have hfl : Nat.floor (((395 / 100 : ℝ) - 1) * 15) = 44 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [hfl, table_check_mono.2.2.2]
  norm_num


private lemma sumRange_def (f : ℕ → ℕ) (lo hi : ℕ) : sumRange f lo hi = (Finset.Ico lo hi).sum f := rfl

private lemma P_tilde_def (s : ℝ) :
    P_tilde s = if s < 7 then (P_tbl (Nat.floor ((s - 1) * 15)) : ℝ) / 100000 else (5 / 100000 : ℝ) * Real.exp (-(s - 7)) := rfl

private lemma Q_tilde_def (s : ℝ) :
    Q_tilde s = if s < 7 then (Q_tbl (Nat.floor ((s - 1) * 15)) : ℝ) / 100000 else (5 / 100000 : ℝ) * Real.exp (-(s - 7)) := rfl

-- Section 5: Fixed small-prime threshold w0 and Mertens bin weight bounds

private noncomputable def w0 : ℕ := Nat.ceil (Real.exp 1000000000) + 100
private noncomputable abbrev eps0 : ℝ := 1 / 10000000

private lemma log_w0_ge : (1000000000 : ℝ) ≤ Real.log (w0 : ℝ) := by
  have h1 : Real.exp 1000000000 ≤ (w0 : ℝ) := by
    have hle : (Nat.ceil (Real.exp 1000000000) : ℝ) ≤ (w0 : ℝ) := by
      unfold w0; exact_mod_cast Nat.le_add_right _ 100
    exact (Nat.le_ceil _).trans hle
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

private lemma w0_ge_100 : 100 ≤ w0 := by unfold w0; omega

private lemma w0_ge_1e9 : (1000000000 : ℝ) ≤ (w0 : ℝ) := by
  have h1 := log_w0_ge
  have hw0_pos : (0 : ℝ) < (w0 : ℝ) := by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)
  have h2 := Real.log_le_sub_one_of_pos hw0_pos
  linarith

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h1p : 0 < 1 - x := by linarith
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ h1p h1
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_comm₀ h1p (by linarith)]
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact h2.trans h3

private lemma mertens_V_ratio_bounds {a b : ℕ} (ha : w0 ≤ a) (hab : a ≤ b) :
    (1 - eps0) * (Real.log b / Real.log a) ≤ sieveV a / sieveV b ∧
    sieveV a / sieveV b ≤ (1 + eps0) * (Real.log b / Real.log a) := by
  have ha2 : 2 ≤ a := by have := w0_ge_100; omega
  have hloga_ge : (1000000000 : ℝ) ≤ Real.log (a : ℝ) :=
    log_w0_ge.trans (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast ha))
  have hloga_pos : 0 < Real.log (a : ℝ) := by linarith
  have hlogb_pos : 0 < Real.log (b : ℝ) :=
    lt_of_lt_of_le hloga_pos (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab))
  have hm := mertens_V_log_ratio ha2 hab
  have herr_le : 22 / Real.log (a : ℝ) ≤ eps0 / 2 := by
    rw [div_le_iff₀ hloga_pos]; norm_num [eps0]; linarith
  have hVratio_pos : 0 < sieveV a / sieveV b := div_pos (sieveV_pos a) (sieveV_pos b)
  have hLratio_pos : 0 < Real.log (b : ℝ) / Real.log (a : ℝ) := div_pos hlogb_pos hloga_pos
  obtain ⟨hlo, hhi⟩ := abs_le.mp hm
  constructor
  · have h1 := Real.exp_le_exp.mpr (show Real.log (Real.log b / Real.log a) - eps0 / 2 ≤ Real.log (sieveV a / sieveV b) by linarith)
    rw [Real.exp_sub, Real.exp_log hLratio_pos, Real.exp_log hVratio_pos] at h1
    have hexp_lb : 1 - eps0 ≤ (Real.exp (eps0 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(eps0 / 2))]
    rw [div_eq_mul_inv] at h1
    calc (1 - eps0) * (Real.log b / Real.log a)
        = (Real.log b / Real.log a) * (1 - eps0) := by ring
      _ ≤ (Real.log b / Real.log a) * (Real.exp (eps0 / 2))⁻¹ := mul_le_mul_of_nonneg_left hexp_lb hLratio_pos.le
      _ ≤ sieveV a / sieveV b := h1
  · have h1 := Real.exp_le_exp.mpr (show Real.log (sieveV a / sieveV b) ≤ Real.log (Real.log b / Real.log a) + eps0 / 2 by linarith)
    rw [Real.exp_add, Real.exp_log hLratio_pos, Real.exp_log hVratio_pos] at h1
    have hexp_ub : Real.exp (eps0 / 2) ≤ 1 + eps0 := by
      have := exp_le_one_add_two_mul (x := eps0 / 2) (by norm_num [eps0]) (by norm_num [eps0])
      linarith
    calc sieveV a / sieveV b
        ≤ (Real.log b / Real.log a) * Real.exp (eps0 / 2) := h1
      _ ≤ (Real.log b / Real.log a) * (1 + eps0) := mul_le_mul_of_nonneg_left hexp_ub hLratio_pos.le
      _ = (1 + eps0) * (Real.log b / Real.log a) := by ring

private lemma log_succ_le_mul_log {a : ℕ} (ha : w0 ≤ a) :
    Real.log ((a + 1 : ℕ) : ℝ) ≤ (1 + eps0) * Real.log (a : ℝ) := by
  have ha_ge : (1000000000 : ℝ) ≤ (a : ℝ) := w0_ge_1e9.trans (by exact_mod_cast ha)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hloga_ge : (1000000000 : ℝ) ≤ Real.log (a : ℝ) :=
    log_w0_ge.trans (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast ha))
  have hdiff : Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ 1 / (a : ℝ) := by
    rw [← Real.log_div (by positivity) ha_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)) ha_pos)
    have h2 : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 = 1 / (a : ℝ) := by
      push_cast; field_simp [ha_pos.ne']; ring
    linarith
  have hsmall : 1 / (a : ℝ) ≤ eps0 * Real.log (a : ℝ) := by
    have h1 : 1 / (a : ℝ) ≤ 1 / 1000000000 := one_div_le_one_div_of_le (by norm_num) ha_ge
    nlinarith [show eps0 = 1 / 10000000 from rfl]
  have hcomb : Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ eps0 * Real.log (a : ℝ) := hdiff.trans hsmall
  have hcomb2 : Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log (a : ℝ) + eps0 * Real.log (a : ℝ) := by
    exact sub_le_iff_le_add'.mp hcomb
  rwa [add_mul, one_mul]

/-- Universal bin weight bound via telescoping and Mertens' ratio:
    for ANY `0 ≤ uL < uR` and `w₀ < w`, `y > 1`, `s = log y / log w`:
    `∑_{p ∈ (w₀, w], uL ≤ log y / log p - 1 < uR} V(p-1) / (p * V(w))
       ≤ ((1 + 3*eps0) / s) * ((uR - uL) + 3 * eps0 * (uL + 1))`. -/
private lemma bin_weight_le {w : ℕ} {y uL uR : ℝ} (hw : w0 < w) (hy : 1 < y)
    (huL : 0 ≤ uL) (huLR : uL < uR) :
    let s := Real.log y / Real.log (w : ℝ)
    let B := (primesUpTo w \ primesUpTo w0).filter
      (fun p : ℕ => uL ≤ Real.log y / Real.log (p : ℝ) - 1 ∧ Real.log y / Real.log (p : ℝ) - 1 < uR)
    ∑ p ∈ B, sieveV (p - 1) / ((p : ℝ) * sieveV w) ≤
      ((1 + 3 * eps0) / s) * ((uR - uL) + 3 * eps0 * (uL + 1)) := by
  intro s B
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by have := w0_ge_100; omega : 0 < w)
  have hlogw_pos : 0 < Real.log (w : ℝ) :=
    lt_of_lt_of_le (by linarith [log_w0_ge] : (0 : ℝ) < Real.log (w0 : ℝ))
      (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast hw.le))
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  have hs_pos : 0 < s := div_pos hlogy_pos hlogw_pos
  by_cases hne : B.Nonempty
  · let pmin := B.min' hne
    let pmax := B.max' hne
    have hpmin_mem : pmin ∈ B := Finset.min'_mem B hne
    have hpmax_mem : pmax ∈ B := Finset.max'_mem B hne
    have hpmin_gt : w0 < pmin := by
      have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hpmin_mem).1
      rw [mem_primesUpTo] at h1
      by_contra hle; exact h1.2 (mem_primesUpTo.mpr ⟨h1.1.1, by omega⟩)
    have hpmax_le : pmax ≤ w := (mem_primesUpTo.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpmax_mem).1).1).2
    have hpmin_le_max : pmin ≤ pmax := Finset.min'_le B pmax hpmax_mem
    let a := pmin - 1
    let b := pmax
    have ha_ge : w0 ≤ a := by dsimp [a]; omega
    have hab : a ≤ b := by dsimp [a, b]; omega
    have hbw : b ≤ w := hpmax_le
    have hsub : B ⊆ primesUpTo b \ primesUpTo a := by
      intro p hp
      have hp_sdiff := (Finset.mem_filter.mp hp).1
      have hp_prime := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp_sdiff).1).1
      have hge_min : pmin ≤ p := Finset.min'_le B p hp
      have hle_max : p ≤ pmax := Finset.le_max' B p hp
      rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
      exact ⟨⟨hp_prime, hle_max⟩, fun ⟨_, h⟩ => by omega⟩
    have hsum_le : ∑ p ∈ B, sieveV (p - 1) / ((p : ℝ) * sieveV w) ≤ (sieveV a - sieveV b) / sieveV w := by
      have h1 : ∑ p ∈ B, sieveV (p - 1) / ((p : ℝ) * sieveV w) =
          (∑ p ∈ B, sieveV (p - 1) / (p : ℝ)) / sieveV w := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ (sieveV_pos w).le
      calc ∑ p ∈ B, sieveV (p - 1) / (p : ℝ)
          ≤ ∑ p ∈ primesUpTo b \ primesUpTo a, sieveV (p - 1) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
              div_nonneg (sieveV_pos _).le (Nat.cast_nonneg _)
        _ = sieveV a - sieveV b := sieveV_telescope hab
    -- Bound (sieveV a - sieveV b) / sieveV w = (sieveV a / sieveV w) * (1 - sieveV b / sieveV a)
    have hloga_pos : 0 < Real.log (a : ℝ) :=
      lt_of_lt_of_le (by linarith [log_w0_ge] : (0 : ℝ) < Real.log (w0 : ℝ))
        (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast ha_ge))
    have hlogb_pos : 0 < Real.log (b : ℝ) :=
      lt_of_lt_of_le hloga_pos (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < a)) (by exact_mod_cast hab))
    have hlogpmin_pos : 0 < Real.log (pmin : ℝ) :=
      lt_of_lt_of_le hloga_pos (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < a)) (by exact_mod_cast (by omega : a ≤ pmin)))
    -- From pmin ∈ B: log y / log pmin - 1 < uR => log y / (uR + 1) < log pmin ≤ (1 + eps0) * log a
    have hloga_lb : Real.log y / (uR + 1) ≤ (1 + eps0) * Real.log (a : ℝ) := by
      have hlt : Real.log y / Real.log (pmin : ℝ) - 1 < uR := (Finset.mem_filter.mp hpmin_mem).2.2
      have h1 : Real.log y / (uR + 1) < Real.log (pmin : ℝ) := by
        rw [div_lt_iff₀ (by linarith)]; rw [sub_lt_iff_lt_add, div_lt_iff₀ hlogpmin_pos] at hlt; linarith
      have hpmin_eq : pmin = a + 1 := by dsimp [a]; omega
      have h2 := log_succ_le_mul_log ha_ge
      rw [← hpmin_eq] at h2
      exact h1.le.trans h2
    -- From pmax ∈ B: uL ≤ log y / log b - 1 => log b ≤ log y / (uL + 1)
    have hlogb_ub : Real.log (b : ℝ) ≤ Real.log y / (uL + 1) := by
      have hge : uL ≤ Real.log y / Real.log (b : ℝ) - 1 := (Finset.mem_filter.mp hpmax_mem).2.1
      rw [le_div_iff₀ (by linarith)]
      rw [le_sub_iff_add_le, le_div_iff₀ hlogb_pos] at hge; linarith
    -- Factor 1: sieveV a / sieveV w ≤ (1 + 3*eps0) * (uR + 1) / s
    have hF1 : sieveV a / sieveV w ≤ (1 + 3 * eps0) * (uR + 1) / s := by
      have hm1 := (mertens_V_ratio_bounds ha_ge (hab.trans hbw)).2
      have hlog_inv : Real.log (w : ℝ) / Real.log (a : ℝ) ≤ (1 + eps0) * (uR + 1) / s := by
        dsimp only [s]
        have h1 : (1 : ℝ) / Real.log (a : ℝ) ≤ (1 + eps0) * (uR + 1) / Real.log y := by
          rw [div_le_div_iff₀ hloga_pos hlogy_pos]
          have := (div_le_iff₀ (by linarith : 0 < uR + 1)).mp hloga_lb
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hlogw_pos.le
        have heq1 : Real.log (w : ℝ) * (1 / Real.log (a : ℝ)) = Real.log (w : ℝ) / Real.log (a : ℝ) := by ring
        have heq2 : Real.log (w : ℝ) * ((1 + eps0) * (uR + 1) / Real.log y) =
            (1 + eps0) * (uR + 1) / (Real.log y / Real.log (w : ℝ)) := by
          field_simp [hlogy_pos.ne', hlogw_pos.ne']
        linarith
      have hsq : (1 + eps0) * (1 + eps0) ≤ 1 + 3 * eps0 := by norm_num [eps0]
      calc sieveV a / sieveV w
          ≤ (1 + eps0) * (Real.log (w : ℝ) / Real.log (a : ℝ)) := hm1
        _ ≤ (1 + eps0) * ((1 + eps0) * (uR + 1) / s) := mul_le_mul_of_nonneg_left hlog_inv (by norm_num [eps0])
        _ = ((1 + eps0) * (1 + eps0)) * ((uR + 1) / s) := by ring
        _ ≤ (1 + 3 * eps0) * ((uR + 1) / s) := mul_le_mul_of_nonneg_right hsq (div_nonneg (by linarith) hs_pos.le)
        _ = (1 + 3 * eps0) * (uR + 1) / s := by ring
    -- Factor 2: 1 - sieveV b / sieveV a ≤ ((uR - uL) + 3 * eps0 * (uL + 1)) / (uR + 1)
    have huLp : 0 < uL + 1 := by linarith
    have huRp : 0 < uR + 1 := by linarith
    have hF2 : 1 - sieveV b / sieveV a ≤ ((uR - uL) + 3 * eps0 * (uL + 1)) / (uR + 1) := by
      have hm2 := (mertens_V_ratio_bounds ha_ge hab).2
      have hba_ratio : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ (1 + eps0) * (uR + 1) / (uL + 1) := by
        have h1 : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ (Real.log y / (uL + 1)) / (Real.log y / ((1 + eps0) * (uR + 1))) := by
          refine div_le_div₀ (div_nonneg hlogy_pos.le huLp.le) hlogb_ub
            (div_pos hlogy_pos (mul_pos (by norm_num [eps0]) huRp)) ?_
          rw [div_le_iff₀ (mul_pos (by norm_num [eps0]) huRp)]
          have := (div_le_iff₀ huRp).mp hloga_lb
          linarith
        have heq : (Real.log y / (uL + 1)) / (Real.log y / ((1 + eps0) * (uR + 1))) =
            (1 + eps0) * (uR + 1) / (uL + 1) := by
          field_simp [hlogy_pos.ne', huLp.ne', huRp.ne']
        linarith
      have hVaVb : sieveV a / sieveV b ≤ (1 + 3 * eps0) * (uR + 1) / (uL + 1) := by
        have hsq : (1 + eps0) * (1 + eps0) ≤ 1 + 3 * eps0 := by norm_num [eps0]
        calc sieveV a / sieveV b
            ≤ (1 + eps0) * (Real.log (b : ℝ) / Real.log (a : ℝ)) := hm2
          _ ≤ (1 + eps0) * ((1 + eps0) * (uR + 1) / (uL + 1)) :=
              mul_le_mul_of_nonneg_left hba_ratio (by norm_num [eps0])
          _ = ((1 + eps0) * (1 + eps0)) * ((uR + 1) / (uL + 1)) := by ring
          _ ≤ (1 + 3 * eps0) * ((uR + 1) / (uL + 1)) :=
              mul_le_mul_of_nonneg_right hsq (div_nonneg huRp.le huLp.le)
          _ = (1 + 3 * eps0) * (uR + 1) / (uL + 1) := by ring
      have hVbVa : (1 - 3 * eps0) * ((uL + 1) / (uR + 1)) ≤ sieveV b / sieveV a := by
        have hinv := inv_anti₀ (div_pos (sieveV_pos a) (sieveV_pos b)) hVaVb
        rw [inv_div, inv_div] at hinv
        have h1 : (1 - 3 * eps0) * ((uL + 1) / (uR + 1)) ≤ (uL + 1) / ((1 + 3 * eps0) * (uR + 1)) := by
          rw [div_mul_eq_div_div_swap, div_eq_mul_inv (uL + 1) (uR + 1),
            div_eq_mul_inv ((uL + 1) * (uR + 1)⁻¹) (1 + 3 * eps0), mul_comm ((uL + 1) * (uR + 1)⁻¹)]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg huLp.le (inv_nonneg.mpr huRp.le))
          rw [le_inv_comm₀ (by norm_num [eps0]) (by norm_num [eps0])]
          norm_num [eps0]
        exact h1.trans hinv
      have hlin : 1 - (1 - 3 * eps0) * ((uL + 1) / (uR + 1)) = ((uR - uL) + 3 * eps0 * (uL + 1)) / (uR + 1) := by
        field_simp [huRp.ne']; ring
      linarith
    have hfact : (sieveV a - sieveV b) / sieveV w = (sieveV a / sieveV w) * (1 - sieveV b / sieveV a) := by
      field_simp [(sieveV_pos w).ne', (sieveV_pos a).ne']
    have hF2_nn : 0 ≤ 1 - sieveV b / sieveV a := by
      rw [sub_nonneg, div_le_one (sieveV_pos a)]; exact sieveV_antitone hab
    refine hsum_le.trans ?_
    rw [hfact]
    calc (sieveV a / sieveV w) * (1 - sieveV b / sieveV a)
        ≤ ((1 + 3 * eps0) * (uR + 1) / s) * (((uR - uL) + 3 * eps0 * (uL + 1)) / (uR + 1)) :=
          mul_le_mul hF1 hF2 hF2_nn (div_nonneg (mul_nonneg (by norm_num [eps0]) huRp.le) hs_pos.le)
      _ = ((1 + 3 * eps0) / s) * ((uR - uL) + 3 * eps0 * (uL + 1)) := by
          field_simp [huRp.ne', hs_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have : 0 ≤ uR - uL := by linarith
    have : 0 ≤ uL + 1 := by linarith
    positivity

/-- Tail geometric sum bound: for any `M : ℕ`, `0 < r < 1`:
    `∑ m ∈ range M, r ^ m ≤ 1 / (1 - r)` and `∑ m ∈ range M, (m : ℝ) * r ^ m ≤ r / (1 - r) ^ 2`. -/
private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ m ∈ Finset.range M, r ^ m ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1 : (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
    field_simp [(by linarith : r - 1 ≠ 0), (by linarith : 1 - r ≠ 0)]; ring
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 M]) (by linarith)

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {A B : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ A ∪ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h1 : A ∪ B = A ∪ (B \ A) := (Finset.union_sdiff_self_eq_union).symm
  rw [h1, Finset.sum_union disjoint_sdiff_self_right]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    fun x hx _ => hf x (Finset.mem_union_right A hx))

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    refine (sum_union_le_of_nonneg (fun x hx => hf x (by rwa [Finset.biUnion_insert]))).trans ?_
    exact add_le_add le_rfl (ih fun x hx => hf x (by rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ hx))

private lemma linear_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ m ∈ Finset.range M, (m : ℝ) * r ^ m ≤ r / (1 - r) ^ 2 := by
  have hexact : ∀ K : ℕ, (1 - r) * ∑ m ∈ Finset.range K, (m : ℝ) * r ^ m =
      (∑ m ∈ Finset.range K, r ^ (m + 1)) - (K : ℝ) * r ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ihK =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ihK]
      push_cast; ring
  have h1 := hexact M
  have h2 : ∑ m ∈ Finset.range M, r ^ (m + 1) = r * ∑ m ∈ Finset.range M, r ^ m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  have hnn : 0 ≤ (M : ℝ) * r ^ M := by positivity
  have hident : (1 - r) * ∑ m ∈ Finset.range M, (m : ℝ) * r ^ m ≤ r * ∑ m ∈ Finset.range M, r ^ m := by
    linarith
  have h3 : (1 - r) * ∑ m ∈ Finset.range M, (m : ℝ) * r ^ m ≤ r * (1 / (1 - r)) :=
    hident.trans (mul_le_mul_of_nonneg_left (geom_sum_le_inv hr0 hr1 M) hr0)
  rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - r))]
  have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - r)
  have heq : (1 - r) * (r * (1 / (1 - r))) = r := by field_simp [(by linarith : 1 - r ≠ 0)]
  linarith [show (∑ m ∈ Finset.range M, (m : ℝ) * r ^ m) * (1 - r) ^ 2 =
    (1 - r) * ((1 - r) * ∑ m ∈ Finset.range M, (m : ℝ) * r ^ m) by ring]

private lemma exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 6067 / 10000 := by
  have h1 : (633 / 384 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  rw [Real.exp_neg]
  have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 633 / 384) h1
  norm_num at h2 ⊢; linarith

/-- Bound on tail prime sum `{p ∈ (w₀, w] : u(p) ≥ u0}` weighted by `exp(-(u(p) - u0))`. -/
private lemma tail_exp_sum_le {w : ℕ} {y u0 : ℝ} (hw : w0 < w) (hy : 1 < y) (hu0 : 7 ≤ u0) :
    let s := Real.log y / Real.log (w : ℝ)
    let T := (primesUpTo w \ primesUpTo w0).filter (fun p : ℕ => u0 ≤ Real.log y / Real.log (p : ℝ) - 1)
    ∑ p ∈ T, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - u0)) ≤
      ((1 + 3 * eps0) / s) * (1272 / 1000 + 8 * eps0 * (u0 + 3)) := by
  intro s T
  have hlogw_pos : 0 < Real.log (w : ℝ) :=
    lt_of_lt_of_le (by linarith [log_w0_ge] : (0 : ℝ) < Real.log (w0 : ℝ))
      (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast hw.le))
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  have hs_pos : 0 < s := div_pos hlogy_pos hlogw_pos
  -- All p ∈ T have u(p) < M/2 + u0 for large enough M : ℕ
  let M : ℕ := Nat.ceil (2 * (Real.log y / Real.log (w0 : ℝ))) + 2
  let bin : ℕ → Finset ℕ := fun m =>
    (primesUpTo w \ primesUpTo w0).filter (fun p : ℕ =>
      u0 + (m : ℝ) / 2 ≤ Real.log y / Real.log (p : ℝ) - 1 ∧
      Real.log y / Real.log (p : ℝ) - 1 < u0 + ((m + 1 : ℕ) : ℝ) / 2)
  have hcover : T ⊆ (Finset.range M).biUnion bin := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_sdiff := hp.1
    have hp_gt : w0 < p := by
      have h1 := Finset.mem_sdiff.mp hp_sdiff
      rw [mem_primesUpTo] at h1
      by_contra hle; exact h1.2 (mem_primesUpTo.mpr ⟨h1.1.1, by omega⟩)
    let u := Real.log y / Real.log (p : ℝ) - 1
    let m := Nat.floor (2 * (u - u0))
    refine Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hu_lt : u < Real.log y / Real.log (w0 : ℝ) := by
        dsimp only [u]
        have hlogp_gt : Real.log (w0 : ℝ) < Real.log (p : ℝ) :=
          Real.log_lt_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast hp_gt)
        have hdiv : Real.log y / Real.log (p : ℝ) ≤ Real.log y / Real.log (w0 : ℝ) :=
          div_le_div_of_nonneg_left hlogy_pos.le (by linarith [log_w0_ge]) hlogp_gt.le
        linarith
      have hm_le : (m : ℝ) ≤ 2 * (u - u0) := Nat.floor_le (by linarith [hp.2])
      have hM_ge : 2 * (Real.log y / Real.log (w0 : ℝ)) + 1 < (M : ℝ) := by
        dsimp only [M]; push_cast; linarith [Nat.le_ceil (2 * (Real.log y / Real.log (w0 : ℝ)))]
      have hm_lt : (m : ℝ) < (M : ℝ) := by linarith
      exact_mod_cast hm_lt
    · rw [Finset.mem_filter]
      refine ⟨hp_sdiff, ?_, ?_⟩
      · have h1 : (m : ℝ) ≤ 2 * (u - u0) := Nat.floor_le (by linarith [hp.2])
        linarith
      · have h1 : 2 * (u - u0) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        push_cast; linarith
  have hsum_part : ∑ p ∈ T, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
      Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - u0)) ≤
      ∑ m ∈ Finset.range M, ∑ p ∈ bin m,
        (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - u0)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcover fun p _ _ => by
      exact mul_nonneg (div_nonneg (sieveV_pos _).le (mul_nonneg (Nat.cast_nonneg _) (sieveV_pos _).le))
        (Real.exp_pos _).le).trans ?_
    exact sum_biUnion_le_of_nonneg fun p _ =>
      mul_nonneg (div_nonneg (sieveV_pos _).le (mul_nonneg (Nat.cast_nonneg _) (sieveV_pos _).le))
        (Real.exp_pos _).le
  have hbin_bd : ∀ m ∈ Finset.range M,
      ∑ p ∈ bin m, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
        Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - u0)) ≤
      ((1 + 3 * eps0) / s) * ((1 / 2 + 3 * eps0 * (u0 + 1)) * (6067 / 10000 : ℝ) ^ m +
        (3 / 2 * eps0) * (m : ℝ) * (6067 / 10000 : ℝ) ^ m) := by
    intro m _
    have hexp_m : Real.exp (-((m : ℝ) / 2)) ≤ (6067 / 10000 : ℝ) ^ m := by
      calc Real.exp (-((m : ℝ) / 2)) = (Real.exp (-(1 / 2 : ℝ))) ^ m := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (6067 / 10000 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_half_le m
    have h1 : ∑ p ∈ bin m, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
        Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - u0)) ≤
        (∑ p ∈ bin m, sieveV (p - 1) / ((p : ℝ) * sieveV w)) * (6067 / 10000 : ℝ) ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      have hge := (Finset.mem_filter.mp hp).2.1
      have hexp_p : Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - u0)) ≤ (6067 / 10000 : ℝ) ^ m :=
        (Real.exp_le_exp.mpr (by linarith)).trans hexp_m
      exact mul_le_mul_of_nonneg_left hexp_p
        (div_nonneg (sieveV_pos _).le (mul_nonneg (Nat.cast_nonneg _) (sieveV_pos _).le))
    have hbw := bin_weight_le hw hy (uL := u0 + (m : ℝ) / 2) (uR := u0 + ((m + 1 : ℕ) : ℝ) / 2)
      (by positivity) (by push_cast; linarith)
    have hdiff : (u0 + ((m + 1 : ℕ) : ℝ) / 2) - (u0 + (m : ℝ) / 2) = 1 / 2 := by push_cast; ring
    rw [hdiff] at hbw
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right hbw (pow_nonneg (by norm_num : (0 : ℝ) ≤ 6067 / 10000) m)
    refine h2.trans (le_of_eq ?_); ring
  refine hsum_part.trans ((Finset.sum_le_sum hbin_bd).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin_pull : ∑ m ∈ Finset.range M, 3 / 2 * eps0 * (m : ℝ) * (6067 / 10000 : ℝ) ^ m =
      (3 / 2 * eps0) * ∑ m ∈ Finset.range M, (m : ℝ) * (6067 / 10000 : ℝ) ^ m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hlin_pull]
  have hg1 := geom_sum_le_inv (r := 6067 / 10000) (by norm_num) (by norm_num) M
  have hg2 := linear_geom_sum_le (r := 6067 / 10000) (by norm_num) (by norm_num) M
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num [eps0]) hs_pos.le)
  have hcoeff1 : (1 / (1 - 6067 / 10000 : ℝ)) ≤ 2544 / 1000 := by norm_num
  have hcoeff2 : (6067 / 10000 : ℝ) / (1 - 6067 / 10000) ^ 2 ≤ 4 := by norm_num
  have h_a : (1 / 2 + 3 * eps0 * (u0 + 1)) * (∑ m ∈ Finset.range M, (6067 / 10000 : ℝ) ^ m) ≤
      (1 / 2 + 3 * eps0 * (u0 + 1)) * (2544 / 1000) :=
    mul_le_mul_of_nonneg_left (hg1.trans hcoeff1) (by positivity)
  have h_b : 3 / 2 * eps0 * (∑ m ∈ Finset.range M, (m : ℝ) * (6067 / 10000 : ℝ) ^ m) ≤
      3 / 2 * eps0 * 4 :=
    mul_le_mul_of_nonneg_left (hg2.trans hcoeff2) (by norm_num [eps0])
  norm_num [eps0] at h_a h_b ⊢
  linarith

-- Helper: bound sum over finite bins [1 + j/15, 1 + (j+1)/15) for j ∈ Ico j0 90 plus tail [7, ∞)
private lemma finite_and_tail_bound {w : ℕ} {y s_lo : ℝ} (hw : w0 < w) (hy : 1 < y)
    (hs_lo : 1 ≤ s_lo) (hs_ge : s_lo ≤ Real.log y / Real.log (w : ℝ))
    (j0 : ℕ) (_hj0 : j0 ≤ 90)
    (F_tbl : ℕ → ℕ) (F_tilde : ℝ → ℝ)
    (hF_eq : ∀ s : ℝ, F_tilde s = if s < 7 then (F_tbl (Nat.floor ((s - 1) * 15)) : ℝ) / 100000 else (5 / 100000 : ℝ) * Real.exp (-(s - 7)))
    (hF_nn : ∀ s : ℝ, 1 ≤ s → 0 ≤ F_tilde s)
    (S : Finset ℕ) (hS_sub : S ⊆ primesUpTo w \ primesUpTo w0)
    (hS_lb : ∀ p ∈ S, 1 + (j0 : ℝ) / 15 ≤ Real.log y / Real.log (p : ℝ) - 1) :
    ∑ p ∈ S, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * F_tilde (Real.log y / Real.log (p : ℝ) - 1) ≤
      (1003 / 1000 : ℝ) * ((1 / s_lo) * ((sumRange F_tbl j0 90 : ℝ) / (15 * 100000) + (128 / 100) * (5 / 100000))) := by
  let s := Real.log y / Real.log (w : ℝ)
  have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs_ge
  let binF : ℕ → Finset ℕ := fun j =>
    (primesUpTo w \ primesUpTo w0).filter (fun p : ℕ =>
      1 + (j : ℝ) / 15 ≤ Real.log y / Real.log (p : ℝ) - 1 ∧
      Real.log y / Real.log (p : ℝ) - 1 < 1 + ((j + 1 : ℕ) : ℝ) / 15)
  let T := (primesUpTo w \ primesUpTo w0).filter (fun p : ℕ => 7 ≤ Real.log y / Real.log (p : ℝ) - 1)
  have hcover : S ⊆ (Finset.Ico j0 90).biUnion binF ∪ T := by
    intro p hp
    have hp_sdiff := hS_sub hp
    have hge := hS_lb p hp
    by_cases h7 : Real.log y / Real.log (p : ℝ) - 1 < 7
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ?_)
      let j := Nat.floor ((Real.log y / Real.log (p : ℝ) - 1 - 1) * 15)
      have hj0_nn : (0 : ℝ) ≤ (j0 : ℝ) / 15 := by positivity
      refine ⟨j, Finset.mem_Ico.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨hp_sdiff, ?_, ?_⟩⟩
      · exact Nat.le_floor (by linarith)
      · rw [Nat.floor_lt (by linarith)]; norm_num; linarith
      · have := Nat.floor_le (show 0 ≤ (Real.log y / Real.log (p : ℝ) - 1 - 1) * 15 by linarith)
        linarith
      · have := Nat.lt_floor_add_one ((Real.log y / Real.log (p : ℝ) - 1 - 1) * 15)
        push_cast; linarith
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_sdiff, not_lt.mp h7⟩)
  have hterm_nn : ∀ p ∈ (Finset.Ico j0 90).biUnion binF ∪ T,
      0 ≤ (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * F_tilde (Real.log y / Real.log (p : ℝ) - 1) := by
    intro p hp
    refine mul_nonneg (div_nonneg (sieveV_pos _).le (mul_nonneg (Nat.cast_nonneg _) (sieveV_pos _).le)) (hF_nn _ ?_)
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h1
      have hlo := (Finset.mem_filter.mp hj).2.1
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) / 15 := by positivity
      linarith
    · have := (Finset.mem_filter.mp h2).2; linarith
  have hsplit : ∑ p ∈ S, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * F_tilde (Real.log y / Real.log (p : ℝ) - 1) ≤
      (∑ j ∈ Finset.Ico j0 90, ∑ p ∈ binF j,
        (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * F_tilde (Real.log y / Real.log (p : ℝ) - 1)) +
      ∑ p ∈ T, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * F_tilde (Real.log y / Real.log (p : ℝ) - 1) := by
    calc ∑ p ∈ S, _ ≤ ∑ p ∈ (Finset.Ico j0 90).biUnion binF ∪ T, _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun p hp _ => hterm_nn p hp
      _ ≤ (∑ p ∈ (Finset.Ico j0 90).biUnion binF, _) + ∑ p ∈ T, _ :=
            sum_union_le_of_nonneg hterm_nn
      _ ≤ _ := add_le_add (sum_biUnion_le_of_nonneg fun p hp =>
            hterm_nn p (Finset.mem_union_left _ hp)) le_rfl
  -- Bound each finite bin j ∈ Ico j0 90
  have hfin_j : ∀ j ∈ Finset.Ico j0 90,
      ∑ p ∈ binF j, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * F_tilde (Real.log y / Real.log (p : ℝ) - 1) ≤
        (1003 / 1000 : ℝ) * ((1 / s_lo) * ((F_tbl j : ℝ) / (15 * 100000))) := by
    intro j hj
    have hj90 : j < 90 := (Finset.mem_Ico.mp hj).2
    have hconst : ∑ p ∈ binF j, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * F_tilde (Real.log y / Real.log (p : ℝ) - 1) =
        (∑ p ∈ binF j, sieveV (p - 1) / ((p : ℝ) * sieveV w)) * ((F_tbl j : ℝ) / 100000) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hp).2
      have h7 : Real.log y / Real.log (p : ℝ) - 1 < 7 := by
        have : (j + 1 : ℝ) ≤ 90 := by exact_mod_cast hj90
        push_cast at hhi; linarith
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) / 15 := by positivity
      have hfl : Nat.floor ((Real.log y / Real.log (p : ℝ) - 1 - 1) * 15) = j := by
        rw [Nat.floor_eq_iff (by linarith)]
        push_cast at hhi; constructor <;> linarith
      rw [hF_eq, if_pos h7, hfl]
    rw [hconst]
    have hbw := bin_weight_le hw hy (uL := 1 + (j : ℝ) / 15) (uR := 1 + ((j + 1 : ℕ) : ℝ) / 15)
      (by positivity) (by push_cast; linarith)
    have hdiff : (1 + ((j + 1 : ℕ) : ℝ) / 15) - (1 + (j : ℝ) / 15) = 1 / 15 := by push_cast; ring
    have huL_le : 1 + (j : ℝ) / 15 + 1 ≤ 8 := by
      have : (j : ℝ) ≤ 90 := by exact_mod_cast hj90.le
      linarith
    have hbw2 : ∑ p ∈ binF j, sieveV (p - 1) / ((p : ℝ) * sieveV w) ≤ (1003 / 1000 : ℝ) * (1 / (15 * s_lo)) := by
      have hs_inv : 1 / s ≤ 1 / s_lo := one_div_le_one_div_of_le (by linarith) hs_ge
      calc ∑ p ∈ binF j, sieveV (p - 1) / ((p : ℝ) * sieveV w)
          ≤ ((1 + 3 * eps0) / s) * (1 / 15 + 3 * eps0 * (1 + (j : ℝ) / 15 + 1)) := by rwa [hdiff] at hbw
        _ ≤ ((1 + 3 * eps0) / s_lo) * (1 / 15 + 3 * eps0 * 8) := by
            refine mul_le_mul ?_ (by nlinarith [show (0 : ℝ) ≤ eps0 by norm_num [eps0]]) (by positivity) (by positivity)
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hs_inv) (by norm_num [eps0])
        _ ≤ (1003 / 1000 : ℝ) * (1 / (15 * s_lo)) := by
            rw [show ((1 + 3 * eps0) / s_lo) * (1 / 15 + 3 * eps0 * 8) =
              ((1 + 3 * eps0) * (1 + 360 * eps0)) * (1 / (15 * s_lo)) by ring]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            norm_num [eps0]
    calc (∑ p ∈ binF j, sieveV (p - 1) / ((p : ℝ) * sieveV w)) * ((F_tbl j : ℝ) / 100000)
        ≤ ((1003 / 1000 : ℝ) * (1 / (15 * s_lo))) * ((F_tbl j : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_right hbw2 (by positivity)
      _ = (1003 / 1000 : ℝ) * ((1 / s_lo) * ((F_tbl j : ℝ) / (15 * 100000))) := by ring
  -- Bound the tail T (u ≥ 7)
  have htail_bd : ∑ p ∈ T, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * F_tilde (Real.log y / Real.log (p : ℝ) - 1) ≤
      (1003 / 1000 : ℝ) * ((1 / s_lo) * ((128 / 100) * (5 / 100000))) := by
    have heq : ∑ p ∈ T, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * F_tilde (Real.log y / Real.log (p : ℝ) - 1) =
        (5 / 100000 : ℝ) * ∑ p ∈ T, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
          Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - 7)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h7 : ¬ Real.log y / Real.log (p : ℝ) - 1 < 7 := not_lt.mpr (Finset.mem_filter.mp hp).2
      rw [hF_eq, if_neg h7]; ring
    rw [heq]
    have ht := tail_exp_sum_le hw hy (u0 := 7) le_rfl
    have hs_inv : 1 / s ≤ 1 / s_lo := one_div_le_one_div_of_le (by linarith) hs_ge
    calc (5 / 100000 : ℝ) * ∑ p ∈ T, _
        ≤ (5 / 100000 : ℝ) * (((1 + 3 * eps0) / s) * (1272 / 1000 + 8 * eps0 * (7 + 3))) :=
          mul_le_mul_of_nonneg_left ht (by norm_num)
      _ ≤ (5 / 100000 : ℝ) * (((1 + 3 * eps0) / s_lo) * (1272 / 1000 + 8 * eps0 * (7 + 3))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by norm_num [eps0])) (by norm_num)
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hs_inv) (by norm_num [eps0])
      _ ≤ (1003 / 1000 : ℝ) * ((1 / s_lo) * ((128 / 100) * (5 / 100000))) := by
          rw [show (5 / 100000 : ℝ) * (((1 + 3 * eps0) / s_lo) * (1272 / 1000 + 8 * eps0 * (7 + 3))) =
            ((1 + 3 * eps0) * (1272 / 1000 + 80 * eps0)) * ((1 / s_lo) * (5 / 100000)) by ring]
          rw [show (1003 / 1000 : ℝ) * ((1 / s_lo) * ((128 / 100) * (5 / 100000))) =
            ((1003 / 1000) * (128 / 100)) * ((1 / s_lo) * (5 / 100000)) by ring]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          norm_num [eps0]
  have hsum_fin : ∑ j ∈ Finset.Ico j0 90, (1003 / 1000 : ℝ) * ((1 / s_lo) * ((F_tbl j : ℝ) / (15 * 100000))) =
      (1003 / 1000 : ℝ) * ((1 / s_lo) * ((sumRange F_tbl j0 90 : ℝ) / (15 * 100000))) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, sumRange_def, Nat.cast_sum]
  calc ∑ p ∈ S, _
      ≤ (∑ j ∈ Finset.Ico j0 90, _) + ∑ p ∈ T, _ := hsplit
    _ ≤ (∑ j ∈ Finset.Ico j0 90, (1003 / 1000 : ℝ) * ((1 / s_lo) * ((F_tbl j : ℝ) / (15 * 100000)))) +
        (1003 / 1000 : ℝ) * ((1 / s_lo) * ((128 / 100) * (5 / 100000))) :=
          add_le_add (Finset.sum_le_sum hfin_j) htail_bd
    _ = _ := by rw [hsum_fin]; ring

/-- Bound on the first sum `∑_{p ∈ (w₀, w], p^3 ≥ y} V(p-1)/(p V(w))` in `SPlus`. -/
private lemma first_sum_SPlus_le {w : ℕ} {y s_lo : ℝ} (hw : w0 < w) (hy : 1 < y)
    (hs_lo : 1 ≤ s_lo) (hs_ge : s_lo ≤ Real.log y / Real.log (w : ℝ)) :
    let F := (primesUpTo w \ primesUpTo w0).filter (fun p : ℕ => y ≤ (p : ℝ) ^ 3)
    ∑ p ∈ F, sieveV (p - 1) / ((p : ℝ) * sieveV w) ≤
      (1003 / 1000 : ℝ) * max 0 (3 / s_lo - 1) + 1 / 1000000 := by
  intro F
  let s := Real.log y / Real.log (w : ℝ)
  have hlogw_pos : 0 < Real.log (w : ℝ) :=
    lt_of_lt_of_le (by linarith [log_w0_ge] : (0 : ℝ) < Real.log (w0 : ℝ))
      (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast hw.le))
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  by_cases hne : F.Nonempty
  · by_cases hs3 : 3 ≤ s_lo
    · -- Every p ∈ F satisfies p^3 ≥ y = w^s ≥ w^3, so p = w! Thus F ⊆ {w}!
      have hF_sub : F ⊆ {w} := by
        intro p hp
        have hp_le : p ≤ w := (mem_primesUpTo.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).2
        have hcube : y ≤ (p : ℝ) ^ 3 := (Finset.mem_filter.mp hp).2
        have hlogp : Real.log y ≤ 3 * Real.log (p : ℝ) := by
          have := Real.log_le_log (by linarith) hcube
          rwa [Real.log_pow] at this
        have hlogw_le : Real.log (w : ℝ) ≤ Real.log (p : ℝ) := by
          have : 3 * Real.log (w : ℝ) ≤ Real.log y := by
            have := (le_div_iff₀ hlogw_pos).mp (hs3.trans hs_ge); linarith
          linarith
        have hw_le : (w : ℝ) ≤ (p : ℝ) := by
          by_contra hlt; push Not at hlt
          have := Real.log_lt_log (by exact_mod_cast (mem_primesUpTo.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).1.pos) hlt
          linarith
        have hw_le_p : w ≤ p := by exact_mod_cast hw_le
        have : p = w := by omega
        exact Finset.mem_singleton.mpr this
      have hsum_le : ∑ p ∈ F, sieveV (p - 1) / ((p : ℝ) * sieveV w) ≤
          sieveV (w - 1) / ((w : ℝ) * sieveV w) := by
        calc ∑ p ∈ F, _ ≤ ∑ p ∈ ({w} : Finset ℕ), sieveV (p - 1) / ((p : ℝ) * sieveV w) :=
              Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ =>
                div_nonneg (sieveV_pos _).le (mul_nonneg (Nat.cast_nonneg _) (sieveV_pos _).le)
          _ = sieveV (w - 1) / ((w : ℝ) * sieveV w) := Finset.sum_singleton _ _
      have hw_gt : (1000000000 : ℝ) < (w : ℝ) := lt_of_le_of_lt w0_ge_1e9 (by exact_mod_cast hw)
      have hratio : sieveV (w - 1) / ((w : ℝ) * sieveV w) ≤ 1 / ((w : ℝ) - 1) := by
        have hw_succ : sieveV w = if w.Prime then (1 - 1 / (w : ℝ)) * sieveV (w - 1) else sieveV (w - 1) := by
          have := sieveV_succ (w - 1); rwa [Nat.sub_add_cancel (by have := w0_ge_100; omega : 1 ≤ w)] at this
        rw [hw_succ]
        split_ifs with hwp
        · exact le_of_eq (by field_simp [(sieveV_pos _).ne', (by linarith : (w : ℝ) ≠ 0), (by linarith : (w : ℝ) - 1 ≠ 0)])
        · rw [show sieveV (w - 1) / ((w : ℝ) * sieveV (w - 1)) = 1 / (w : ℝ) by
            field_simp [(sieveV_pos _).ne', (by linarith : (w : ℝ) ≠ 0)]]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have htiny : 1 / ((w : ℝ) - 1) ≤ 1 / 1000000 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hmax_nn : 0 ≤ (1003 / 1000 : ℝ) * max 0 (3 / s_lo - 1) := by positivity
      linarith
    · push Not at hs3
      let pmin := F.min' hne
      have hpmin_mem : pmin ∈ F := Finset.min'_mem F hne
      have hpmin_gt : w0 < pmin := by
        have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hpmin_mem).1
        rw [mem_primesUpTo] at h1
        by_contra hle; exact h1.2 (mem_primesUpTo.mpr ⟨h1.1.1, by omega⟩)
      let a := pmin - 1
      have ha_ge : w0 ≤ a := by dsimp [a]; omega
      have haw : a ≤ w := by
        have := (mem_primesUpTo.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpmin_mem).1).1).2
        dsimp [a]; omega
      have hsub : F ⊆ primesUpTo w \ primesUpTo a := by
        intro p hp
        have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
        have hmin := Finset.min'_le F p hp
        rw [Finset.mem_sdiff]
        exact ⟨h1.1, fun h => by have := (mem_primesUpTo.mp h).2; omega⟩
      have hsum_le : ∑ p ∈ F, sieveV (p - 1) / ((p : ℝ) * sieveV w) ≤ sieveV a / sieveV w - 1 := by
        have h1 : ∑ p ∈ F, sieveV (p - 1) / ((p : ℝ) * sieveV w) =
            (∑ p ∈ F, sieveV (p - 1) / (p : ℝ)) / sieveV w := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h1]
        have h2 : (∑ p ∈ F, sieveV (p - 1) / (p : ℝ)) ≤ sieveV a - sieveV w := by
          calc ∑ p ∈ F, sieveV (p - 1) / (p : ℝ)
              ≤ ∑ p ∈ primesUpTo w \ primesUpTo a, sieveV (p - 1) / (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                  div_nonneg (sieveV_pos _).le (Nat.cast_nonneg _)
            _ = sieveV a - sieveV w := sieveV_telescope haw
        calc (∑ p ∈ F, sieveV (p - 1) / (p : ℝ)) / sieveV w
            ≤ (sieveV a - sieveV w) / sieveV w := div_le_div_of_nonneg_right h2 (sieveV_pos w).le
          _ = sieveV a / sieveV w - 1 := by rw [sub_div, div_self (sieveV_pos w).ne']
      have hloga_pos : 0 < Real.log (a : ℝ) :=
        lt_of_lt_of_le (by linarith [log_w0_ge] : (0 : ℝ) < Real.log (w0 : ℝ))
          (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast ha_ge))
      have hloga_lb : Real.log y / 3 ≤ (1 + eps0) * Real.log (a : ℝ) := by
        have hcube : y ≤ (pmin : ℝ) ^ 3 := (Finset.mem_filter.mp hpmin_mem).2
        have hlogp : Real.log y ≤ 3 * Real.log (pmin : ℝ) := by
          have := Real.log_le_log (by linarith) hcube; rw [Real.log_pow] at this; push_cast at this; exact this
        have hpmin_eq : pmin = a + 1 := by dsimp [a]; omega
        have hsucc := log_succ_le_mul_log ha_ge
        rw [← hpmin_eq] at hsucc
        have h1 : Real.log y / 3 ≤ Real.log (pmin : ℝ) := by linarith
        exact h1.trans hsucc
      have hratio : sieveV a / sieveV w ≤ (1 + 3 * eps0) * (3 / s_lo) := by
        have hm := (mertens_V_ratio_bounds ha_ge haw).2
        have hlog_ub : Real.log (w : ℝ) / Real.log (a : ℝ) ≤ (1 + eps0) * (3 / s_lo) := by
          rw [div_le_iff₀ hloga_pos]
          have h1 : s_lo * Real.log (w : ℝ) ≤ Real.log y := (le_div_iff₀ hlogw_pos).mp hs_ge
          have h1b : Real.log y ≤ 3 * ((1 + eps0) * Real.log (a : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hloga_lb (by norm_num : (0 : ℝ) ≤ 3)
            rwa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at this
          have h2 : s_lo * Real.log (w : ℝ) ≤ 3 * ((1 + eps0) * Real.log (a : ℝ)) := h1.trans h1b
          have := div_le_div_of_nonneg_right h2 (by linarith : 0 ≤ s_lo)
          rw [mul_div_cancel_left₀ _ (by linarith : s_lo ≠ 0)] at this
          linarith [show 3 * ((1 + eps0) * Real.log (a : ℝ)) / s_lo = (1 + eps0) * (3 / s_lo) * Real.log (a : ℝ) by ring]
        have hsq : (1 + eps0) * (1 + eps0) ≤ 1 + 3 * eps0 := by norm_num [eps0]
        calc sieveV a / sieveV w
            ≤ (1 + eps0) * (Real.log (w : ℝ) / Real.log (a : ℝ)) := hm
          _ ≤ (1 + eps0) * ((1 + eps0) * (3 / s_lo)) := mul_le_mul_of_nonneg_left hlog_ub (by norm_num [eps0])
          _ = ((1 + eps0) * (1 + eps0)) * (3 / s_lo) := by ring
          _ ≤ (1 + 3 * eps0) * (3 / s_lo) := mul_le_mul_of_nonneg_right hsq (by positivity)
      have hmax : max (0 : ℝ) (3 / s_lo - 1) = 3 / s_lo - 1 := by
        refine max_eq_right ?_; rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
      rw [hmax]
      have h3_le : 3 / s_lo ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
      have herr : 3 * eps0 * (3 / s_lo) ≤ 1 / 1000000 := by
        calc 3 * eps0 * (3 / s_lo) ≤ 3 * eps0 * 3 := mul_le_mul_of_nonneg_left h3_le (by norm_num [eps0])
          _ ≤ 1 / 1000000 := by norm_num [eps0]
      have h3m1_nn : 0 ≤ 3 / s_lo - 1 := by rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

-- Section 6: Main Strong Induction for Rosser-Iwaniec Sieve Bounds

private lemma sieve_step_ge_8 {w : ℕ} {y : ℝ} (hw : w0 < w) (hy : 1 < y)
    (hs8 : 8 ≤ Real.log y / Real.log (w : ℝ)) :
    let T := primesUpTo w \ primesUpTo w0
    ∑ p ∈ T, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
      ((5 / 100000 : ℝ) * Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - 7))) ≤
      (5 / 100000 : ℝ) * Real.exp (-(Real.log y / Real.log (w : ℝ) - 7)) := by
  intro T
  let s := Real.log y / Real.log (w : ℝ)
  have hlogw_pos : 0 < Real.log (w : ℝ) :=
    lt_of_lt_of_le (by linarith [log_w0_ge] : (0 : ℝ) < Real.log (w0 : ℝ))
      (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast hw.le))
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  have hsub : T ⊆ (primesUpTo w \ primesUpTo w0).filter (fun p : ℕ => s - 1 ≤ Real.log y / Real.log (p : ℝ) - 1) := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨hp, ?_⟩
    have hp_le : p ≤ w := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).2
    have hp_gt : w0 < p := by
      have h1 := Finset.mem_sdiff.mp hp; rw [mem_primesUpTo] at h1
      by_contra hle; exact h1.2 (mem_primesUpTo.mpr ⟨h1.1.1, by omega⟩)
    have hlogp_pos : 0 < Real.log (p : ℝ) :=
      lt_of_lt_of_le (by linarith [log_w0_ge] : (0 : ℝ) < Real.log (w0 : ℝ))
        (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast hp_gt.le))
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (w : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < p)) (by exact_mod_cast hp_le)
    have := div_le_div_of_nonneg_left hlogy_pos.le hlogp_pos hlogp_le
    linarith
  have hrewrite : ∑ p ∈ T, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
      ((5 / 100000 : ℝ) * Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - 7))) =
      ((5 / 100000 : ℝ) * Real.exp (-(s - 7))) * Real.exp 1 *
        ∑ p ∈ T, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
          Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - (s - 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hexp : Real.exp (-(s - 7)) * Real.exp 1 * Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - (s - 1))) =
        Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - 7)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  rw [hrewrite]
  have ht := tail_exp_sum_le hw hy (u0 := s - 1) (by linarith)
  have hsum_le : ∑ p ∈ T, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
      Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - (s - 1))) ≤
      ((1 + 3 * eps0) / s) * (1272 / 1000 + 8 * eps0 * (s - 1 + 3)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (div_nonneg (sieveV_pos _).le (mul_nonneg (Nat.cast_nonneg _) (sieveV_pos _).le))
        (Real.exp_pos _).le).trans ht
  have he1 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hfactor : Real.exp 1 * (((1 + 3 * eps0) / s) * (1272 / 1000 + 8 * eps0 * (s - 1 + 3))) ≤ 1 := by
    have h1 : ((1 + 3 * eps0) / s) * (1272 / 1000 + 8 * eps0 * (s - 1 + 3)) =
        (1 + 3 * eps0) * ((1272 / 1000 + 16 * eps0) / s + 8 * eps0) := by
      field_simp [(by linarith : s ≠ 0)]; ring
    have h2 : (1272 / 1000 + 16 * eps0) / s ≤ (1272 / 1000 + 16 * eps0) / 8 :=
      div_le_div_of_nonneg_left (by norm_num [eps0]) (by norm_num) hs8
    have h3 : (1 + 3 * eps0) * ((1272 / 1000 + 16 * eps0) / 8 + 8 * eps0) ≤ 1 / 3 := by
      norm_num [eps0]
    rw [h1]
    have h4 : (1 + 3 * eps0) * ((1272 / 1000 + 16 * eps0) / s + 8 * eps0) ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_left (by linarith) (by norm_num [eps0])).trans h3
    nlinarith [Real.exp_pos 1]
  have hA_nn : 0 ≤ (5 / 100000 : ℝ) * Real.exp (-(s - 7)) := by positivity
  calc ((5 / 100000 : ℝ) * Real.exp (-(s - 7))) * Real.exp 1 * ∑ p ∈ T, _
      ≤ ((5 / 100000 : ℝ) * Real.exp (-(s - 7))) * (Real.exp 1 *
          (((1 + 3 * eps0) / s) * (1272 / 1000 + 8 * eps0 * (s - 1 + 3)))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos 1).le) hA_nn
    _ ≤ ((5 / 100000 : ℝ) * Real.exp (-(s - 7))) * 1 := mul_le_mul_of_nonneg_left hfactor hA_nn
    _ = (5 / 100000 : ℝ) * Real.exp (-(s - 7)) := mul_one _

/-- Main strong induction: Rosser-Iwaniec upper and lower sieve bounds for all `n` and `y > 1`. -/
private lemma sieve_main_induction :
    ∀ n : ℕ, ∀ y : ℝ, w0 < n → 1 < y →
      (1 ≤ Real.log y / Real.log (n : ℝ) →
        SPlus w0 y n - sieveV n ≤ sieveV n * P_tilde (Real.log y / Real.log (n : ℝ))) ∧
      (2 ≤ Real.log y / Real.log (n : ℝ) →
        sieveV n - SMinus w0 y n ≤ sieveV n * Q_tilde (Real.log y / Real.log (n : ℝ))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h w ih =>
    intro y hw hy
    let s := Real.log y / Real.log (w : ℝ)
    have hlogw_pos : 0 < Real.log (w : ℝ) :=
      lt_of_lt_of_le (by linarith [log_w0_ge] : (0 : ℝ) < Real.log (w0 : ℝ))
        (Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < w0)) (by exact_mod_cast hw.le))
    have hlogy_pos : 0 < Real.log y := Real.log_pos hy
    -- Helper to apply IH to a prime p ∈ primesUpTo w \ primesUpTo w0
    have hIH_Q : ∀ p ∈ (primesUpTo w \ primesUpTo w0).filter (fun p : ℕ => (p : ℝ) ^ 3 < y),
        sieveV (p - 1) - SMinus w0 (y / (p : ℝ)) (p - 1) ≤
          sieveV (p - 1) * Q_tilde (Real.log y / Real.log (p : ℝ) - 1) := by
      intro p hp
      have hp_sdiff := (Finset.mem_filter.mp hp).1
      have hp_cube : (p : ℝ) ^ 3 < y := (Finset.mem_filter.mp hp).2
      have hp_prime := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp_sdiff).1).1
      have hp_le : p ≤ w := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp_sdiff).1).2
      have hp_gt : w0 < p := by
        have h1 := Finset.mem_sdiff.mp hp_sdiff; rw [mem_primesUpTo] at h1
        by_contra hle; exact h1.2 (mem_primesUpTo.mpr ⟨h1.1.1, by omega⟩)
      have hlogp_pos : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      have hu_ge2 : 2 ≤ Real.log y / Real.log (p : ℝ) - 1 := by
        have h1 := Real.log_lt_log (pow_pos (by exact_mod_cast hp_prime.pos) 3) hp_cube
        rw [Real.log_pow] at h1; push_cast at h1
        rw [le_sub_iff_add_le, le_div_iff₀ hlogp_pos]; linarith
      by_cases hpm1 : w0 < p - 1
      · have hyp_gt1 : 1 < y / (p : ℝ) := by
          rw [one_lt_div (by exact_mod_cast hp_prime.pos)]
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
          nlinarith [sq_nonneg (p : ℝ)]
        have hlogpm1_pos : 0 < Real.log ((p - 1 : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by have := w0_ge_100; omega : 1 < p - 1))
        have hlogpm1_le : Real.log ((p - 1 : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < p - 1))
            (by exact_mod_cast Nat.sub_le p 1)
        have hlogyp : Real.log (y / (p : ℝ)) = Real.log y - Real.log (p : ℝ) :=
          Real.log_div (by linarith) (by exact_mod_cast hp_prime.ne_zero)
        have hs'_ge : Real.log y / Real.log (p : ℝ) - 1 ≤ Real.log (y / (p : ℝ)) / Real.log ((p - 1 : ℕ) : ℝ) := by
          rw [hlogyp]
          have h1 : Real.log y / Real.log (p : ℝ) - 1 = (Real.log y - Real.log (p : ℝ)) / Real.log (p : ℝ) := by
            field_simp [hlogp_pos.ne']
          rw [h1]
          exact div_le_div_of_nonneg_left (by rw [← hlogyp]; exact (Real.log_pos hyp_gt1).le) hlogpm1_pos hlogpm1_le
        have hsub_ih := (ih (p - 1) (by omega) (y / (p : ℝ)) hpm1 hyp_gt1).2 (hu_ge2.trans hs'_ge)
        exact hsub_ih.trans (mul_le_mul_of_nonneg_left (Q_tilde_anti (by linarith) hs'_ge) (sieveV_pos _).le)
      · rw [(S_eq_sieveV_of_le w0 (p - 1) (by omega) _).1, sub_self]
        exact mul_nonneg (sieveV_pos _).le (Q_tilde_pos (by linarith)).le
    have hIH_P : ∀ p ∈ primesUpTo w \ primesUpTo w0, 2 ≤ s →
        SPlus w0 (y / (p : ℝ)) (p - 1) - sieveV (p - 1) ≤
          sieveV (p - 1) * P_tilde (Real.log y / Real.log (p : ℝ) - 1) := by
      intro p hp hs2
      have hp_prime := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1
      have hp_le : p ≤ w := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).2
      have hp_gt : w0 < p := by
        have h1 := Finset.mem_sdiff.mp hp; rw [mem_primesUpTo] at h1
        by_contra hle; exact h1.2 (mem_primesUpTo.mpr ⟨h1.1.1, by omega⟩)
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log (w : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp_prime.pos) (by exact_mod_cast hp_le)
      have hu_ge1 : 1 ≤ Real.log y / Real.log (p : ℝ) - 1 := by
        have : s ≤ Real.log y / Real.log (p : ℝ) := div_le_div_of_nonneg_left hlogy_pos.le hlogp_pos hlogp_le
        linarith
      by_cases hpm1 : w0 < p - 1
      · have hyp_gt1 : 1 < y / (p : ℝ) := by
          rw [one_lt_div (by exact_mod_cast hp_prime.pos)]
          have hlogyp_pos : 0 < Real.log y - Real.log (p : ℝ) := by
            have := (le_sub_iff_add_le.mp hu_ge1)
            have := (le_div_iff₀ hlogp_pos).mp this; linarith
          by_contra hle; push Not at hle
          have := Real.log_le_log (by linarith) hle; linarith
        have hlogpm1_pos : 0 < Real.log ((p - 1 : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by have := w0_ge_100; omega : 1 < p - 1))
        have hlogpm1_le : Real.log ((p - 1 : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by have := w0_ge_100; omega : 0 < p - 1))
            (by exact_mod_cast Nat.sub_le p 1)
        have hlogyp : Real.log (y / (p : ℝ)) = Real.log y - Real.log (p : ℝ) :=
          Real.log_div (by linarith) (by exact_mod_cast hp_prime.ne_zero)
        have hs'_ge : Real.log y / Real.log (p : ℝ) - 1 ≤ Real.log (y / (p : ℝ)) / Real.log ((p - 1 : ℕ) : ℝ) := by
          rw [hlogyp]
          have h1 : Real.log y / Real.log (p : ℝ) - 1 = (Real.log y - Real.log (p : ℝ)) / Real.log (p : ℝ) := by
            field_simp [hlogp_pos.ne']
          rw [h1]
          exact div_le_div_of_nonneg_left (by rw [← hlogyp]; exact (Real.log_pos hyp_gt1).le) hlogpm1_pos hlogpm1_le
        have hsub_ih := (ih (p - 1) (by omega) (y / (p : ℝ)) hpm1 hyp_gt1).1 (hu_ge1.trans hs'_ge)
        exact hsub_ih.trans (mul_le_mul_of_nonneg_left (P_tilde_anti (by linarith) hs'_ge) (sieveV_pos _).le)
      · rw [(S_eq_sieveV_of_le w0 (p - 1) (by omega) _).2, sub_self]
        exact mul_nonneg (sieveV_pos _).le (P_tilde_pos (by linarith)).le
    -- Shared helper for the [7, 8) tail band
    have hband78 : ∀ (F_tbl : ℕ → ℕ) (F_tilde : ℝ → ℝ),
        (∀ s : ℝ, F_tilde s = if s < 7 then (F_tbl (Nat.floor ((s - 1) * 15)) : ℝ) / 100000 else (5 / 100000 : ℝ) * Real.exp (-(s - 7))) →
        (∀ j : ℕ, F_tbl j ≤ max (P_tbl j) (Q_tbl j)) →
        (∀ s : ℝ, 1 ≤ s → 0 ≤ F_tilde s) →
        7 ≤ s → s < 8 →
        ∀ S ⊆ primesUpTo w \ primesUpTo w0,
        (∀ p ∈ S, s - 1 ≤ Real.log y / Real.log (p : ℝ) - 1) →
        ∑ p ∈ S, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * F_tilde (Real.log y / Real.log (p : ℝ) - 1) + 1 / 1000000 ≤
          (5 / 100000 : ℝ) * Real.exp (-(s - 7)) := by
      intro F_tbl F_tilde hF_eq hF_le hF_nn hs7 hs8 S hS_sub hS_lb
      let m := Nat.floor ((s - 7) * 15)
      have hm15 : m < 15 := by rw [Nat.floor_lt (by linarith)]; norm_num; linarith
      have hs_lo_le : 7 + (m : ℝ) / 15 ≤ s := by
        have := Nat.floor_le (show 0 ≤ (s - 7) * 15 by linarith); linarith
      have hs_hi_ge : s ≤ 7 + ((m + 1 : ℕ) : ℝ) / 15 := by
        have := Nat.lt_floor_add_one ((s - 7) * 15); push_cast; linarith
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) / 15 := by positivity
      have hft := finite_and_tail_bound hw hy (s_lo := 7 + (m : ℝ) / 15) (by linarith) hs_lo_le
        (j0 := 75 + m) (by omega) F_tbl F_tilde hF_eq hF_nn S hS_sub (fun p hp => by
          have := hS_lb p hp; push_cast; linarith)
      have hsum_le_max : sumRange F_tbl (75 + m) 90 ≤ sumRange (fun j => max (P_tbl j) (Q_tbl j)) (75 + m) 90 := by
        rw [sumRange_def, sumRange_def]; exact Finset.sum_le_sum fun j _ => hF_le j
      have hchk := table_check_T m (Finset.mem_range.mpr hm15)
      -- Convert hchk from ℕ to ℝ and combine with exp_neg_ge_taylor5 at u = (m+1)/15
      have hexp_lb : ((20250 - 1350 * (m + 1) + 45 * (m + 1) ^ 2 - (m + 1) ^ 3 : ℕ) : ℝ) / 20250 ≤ Real.exp (-(s - 7)) := by
        let u : ℝ := ((m + 1 : ℕ) : ℝ) / 15
        have hu0 : 0 ≤ u := by positivity
        have hu1 : u ≤ 1 := by
          have : ((m + 1 : ℕ) : ℝ) ≤ 15 := by exact_mod_cast hm15
          dsimp only [u]; rw [div_le_one (by norm_num)]; linarith
        have ht5 := exp_neg_ge_taylor5 hu0
        have h45 : 0 ≤ u ^ 4 / 24 - u ^ 5 / 120 := by
          have : u ^ 4 / 24 - u ^ 5 / 120 = u ^ 4 * (5 - u) / 120 := by ring
          rw [this]; exact div_nonneg (mul_nonneg (pow_nonneg hu0 4) (by linarith)) (by norm_num)
        have h3 : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by linarith
        have hle_exp : Real.exp (-u) ≤ Real.exp (-(s - 7)) := Real.exp_le_exp.mpr (by dsimp only [u]; linarith)
        have hnat_sub : ((20250 - 1350 * (m + 1) + 45 * (m + 1) ^ 2 - (m + 1) ^ 3 : ℕ) : ℝ) / 20250 =
            1 - u + u ^ 2 / 2 - u ^ 3 / 6 := by
          have hle1 : 1350 * (m + 1) ≤ 20250 := by omega
          have hle2 : (m + 1) ^ 3 ≤ 20250 - 1350 * (m + 1) + 45 * (m + 1) ^ 2 := by
            have h45m : m + 1 ≤ 45 := by omega
            have hcube : (m + 1) ^ 3 ≤ 45 * (m + 1) ^ 2 := by
              calc (m + 1) ^ 3 = (m + 1) * (m + 1) ^ 2 := by ring
                _ ≤ 45 * (m + 1) ^ 2 := Nat.mul_le_mul_right _ h45m
            omega
          rw [Nat.cast_sub hle2, Nat.cast_add, Nat.cast_sub hle1]
          dsimp only [u]; push_cast; ring
        linarith
      have hchkR : (20250 : ℝ) * (1003 * (20 * (sumRange (fun j => max (P_tbl j) (Q_tbl j)) (75 + m) 90 : ℝ) + 1920) +
          2000 * ((105 + m : ℕ) : ℝ)) ≤
          100000 * ((105 + m : ℕ) : ℝ) * ((20250 - 1350 * (m + 1) + 45 * (m + 1) ^ 2 - (m + 1) ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hchk
      have hsumR : (sumRange F_tbl (75 + m) 90 : ℝ) ≤ (sumRange (fun j => max (P_tbl j) (Q_tbl j)) (75 + m) 90 : ℝ) := by
        exact_mod_cast hsum_le_max
      have hden_pos : (0 : ℝ) < ((105 + m : ℕ) : ℝ) := by positivity
      have hs_lo_eq : 7 + (m : ℝ) / 15 = ((105 + m : ℕ) : ℝ) / 15 := by push_cast; ring
      have hnum_le : (1003 / 1000 : ℝ) * ((1 / (7 + (m : ℝ) / 15)) *
          ((sumRange F_tbl (75 + m) 90 : ℝ) / (15 * 100000) + (128 / 100) * (5 / 100000))) + 1 / 1000000 ≤
          (5 / 100000 : ℝ) * (((20250 - 1350 * (m + 1) + 45 * (m + 1) ^ 2 - (m + 1) ^ 3 : ℕ) : ℝ) / 20250) := by
        rw [hs_lo_eq]
        have hstep : (1003 / 1000 : ℝ) * ((1 / (((105 + m : ℕ) : ℝ) / 15)) *
            ((sumRange F_tbl (75 + m) 90 : ℝ) / (15 * 100000) + (128 / 100) * (5 / 100000))) + 1 / 1000000 ≤
            (1003 / 1000 : ℝ) * ((1 / (((105 + m : ℕ) : ℝ) / 15)) *
            ((sumRange (fun j => max (P_tbl j) (Q_tbl j)) (75 + m) 90 : ℝ) / (15 * 100000) + (128 / 100) * (5 / 100000))) + 1 / 1000000 := by
          gcongr
        refine hstep.trans ?_
        have hmul_pos : (0 : ℝ) < 20250 * 2000000000 * ((105 + m : ℕ) : ℝ) := by positivity
        rw [← mul_le_mul_iff_right₀ hmul_pos]
        have hL : 20250 * 2000000000 * ((105 + m : ℕ) : ℝ) *
            ((1003 / 1000 : ℝ) * ((1 / (((105 + m : ℕ) : ℝ) / 15)) *
              ((sumRange (fun j => max (P_tbl j) (Q_tbl j)) (75 + m) 90 : ℝ) / (15 * 100000) +
                (128 / 100) * (5 / 100000))) + 1 / 1000000) =
            20250 * (1003 * (20 * (sumRange (fun j => max (P_tbl j) (Q_tbl j)) (75 + m) 90 : ℝ) + 1920) +
              2000 * ((105 + m : ℕ) : ℝ)) := by
          field_simp [hden_pos.ne']; ring
        have hR : 20250 * 2000000000 * ((105 + m : ℕ) : ℝ) *
            ((5 / 100000 : ℝ) * (((20250 - 1350 * (m + 1) + 45 * (m + 1) ^ 2 - (m + 1) ^ 3 : ℕ) : ℝ) / 20250)) =
            100000 * ((105 + m : ℕ) : ℝ) * ((20250 - 1350 * (m + 1) + 45 * (m + 1) ^ 2 - (m + 1) ^ 3 : ℕ) : ℝ) := by
          ring
        rw [hL, hR]; exact hchkR
      linarith [mul_le_mul_of_nonneg_left hexp_lb (by norm_num : (0 : ℝ) ≤ 5 / 100000)]
    constructor
    · -- Part A: Upper sieve SPlus - V ≤ V * P_tilde s for s ≥ 1
      intro hs1
      rw [SPlus_buchstab]
      have hdiv : (SPlus w0 y w - sieveV w ≤ sieveV w * P_tilde s) ↔
          (SPlus w0 y w - sieveV w) / sieveV w ≤ P_tilde s := by
        rw [div_le_iff₀ (sieveV_pos w), mul_comm]
      rw [← SPlus_buchstab, hdiv, SPlus_buchstab, add_div, Finset.sum_div, Finset.sum_div]
      let F1 := (primesUpTo w \ primesUpTo w0).filter (fun p : ℕ => y ≤ (p : ℝ) ^ 3)
      let F2 := (primesUpTo w \ primesUpTo w0).filter (fun p : ℕ => (p : ℝ) ^ 3 < y)
      have hsum1_eq : ∑ p ∈ F1, (sieveV (p - 1) / (p : ℝ)) / sieveV w =
          ∑ p ∈ F1, sieveV (p - 1) / ((p : ℝ) * sieveV w) :=
        Finset.sum_congr rfl fun _ _ => by ring
      have hsum2_le : ∑ p ∈ F2, (1 / (p : ℝ) * (sieveV (p - 1) - SMinus w0 (y / (p : ℝ)) (p - 1))) / sieveV w ≤
          ∑ p ∈ F2, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * Q_tilde (Real.log y / Real.log (p : ℝ) - 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h1 := hIH_Q p hp
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ (p : ℝ)))
        have h3 := div_le_div_of_nonneg_right h2 (sieveV_pos w).le
        convert h3 using 1; ring
      rw [hsum1_eq]
      refine (add_le_add le_rfl hsum2_le).trans ?_
      -- Split into s < 7, 7 ≤ s < 8, and 8 ≤ s!
      by_cases hs7 : s < 7
      · let i := Nat.floor ((s - 1) * 15)
        have hi90 : i < 90 := by rw [Nat.floor_lt (by linarith)]; norm_num; linarith
        have hs_lo_le : 1 + (i : ℝ) / 15 ≤ s := by
          have := Nat.floor_le (show 0 ≤ (s - 1) * 15 by linarith); linarith
        have hi_nn : (0 : ℝ) ≤ (i : ℝ) / 15 := by positivity
        have h1 := first_sum_SPlus_le hw hy (s_lo := 1 + (i : ℝ) / 15) (by linarith) hs_lo_le
        have hF2_lb : ∀ p ∈ F2, 1 + ((max 15 (i - 15) : ℕ) : ℝ) / 15 ≤ Real.log y / Real.log (p : ℝ) - 1 := by
          intro p hp
          have hp_sdiff := (Finset.mem_filter.mp hp).1
          have hp_cube := (Finset.mem_filter.mp hp).2
          have hp_prime := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp_sdiff).1).1
          have hp_le := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp_sdiff).1).2
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
          have hu2 : 2 ≤ Real.log y / Real.log (p : ℝ) - 1 := by
            have := Real.log_lt_log (pow_pos (by exact_mod_cast hp_prime.pos) 3) hp_cube
            rw [Real.log_pow] at this; push_cast at this; rw [le_sub_iff_add_le, le_div_iff₀ hlogp_pos]; linarith
          have hu_s : s - 1 ≤ Real.log y / Real.log (p : ℝ) - 1 := by
            have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
            have hpw : (p : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp_le
            have := div_le_div_of_nonneg_left hlogy_pos.le hlogp_pos (Real.log_le_log hp0 hpw)
            linarith
          by_cases h15 : i ≤ 30
          · have : max 15 (i - 15) = 15 := by omega
            rw [this]; push_cast; linarith
          · have : max 15 (i - 15) = i - 15 := by omega
            rw [this, Nat.cast_sub (by omega : 15 ≤ i)]; push_cast; linarith
        have h2 := finite_and_tail_bound hw hy (s_lo := 1 + (i : ℝ) / 15) (by linarith) hs_lo_le
          (j0 := max 15 (i - 15)) (by omega) Q_tbl Q_tilde Q_tilde_def (fun _ hs => (Q_tilde_pos hs).le)
          F2 (Finset.filter_subset _ _) hF2_lb
        rw [P_tilde_def, if_pos hs7]
        have hchk := table_check_P i (Finset.mem_range.mpr hi90)
        have hchkR : (1003 : ℝ) * (((if i < 30 then (30 - i) * 2000000 else 0 : ℕ) : ℝ) +
            20 * (sumRange Q_tbl (max 15 (i - 15)) 90 : ℝ) + 1920) + 2000 * ((15 + i : ℕ) : ℝ) ≤
            20000 * ((15 + i : ℕ) : ℝ) * (P_tbl i : ℝ) := by exact_mod_cast hchk
        have hmax_eq : max (0 : ℝ) (3 / (1 + (i : ℝ) / 15) - 1) =
            ((if i < 30 then (30 - i) * 2000000 else 0 : ℕ) : ℝ) / (2000000 * ((15 + i : ℕ) : ℝ)) := by
          have hden : (0 : ℝ) < ((15 + i : ℕ) : ℝ) := by positivity
          split_ifs with hi30
          · rw [Nat.cast_mul, Nat.cast_sub hi30.le]
            rw [max_eq_right (by
              have : (i : ℝ) < 30 := by exact_mod_cast hi30
              rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith)]
            push_cast; field_simp [hden.ne', (by positivity : (15 + (i : ℝ)) ≠ 0)]; ring
          · push Not at hi30
            rw [Nat.cast_zero, zero_div, max_eq_left]
            have : (30 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi30
            rw [sub_nonpos, div_le_one (by positivity)]; linarith
        refine (add_le_add h1 h2).trans ?_
        rw [hmax_eq]
        have hden : (0 : ℝ) < ((15 + i : ℕ) : ℝ) := by positivity
        have hs_lo_eq : 1 + (i : ℝ) / 15 = ((15 + i : ℕ) : ℝ) / 15 := by push_cast; ring
        rw [hs_lo_eq]
        rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 2000000000 * ((15 + i : ℕ) : ℝ) by positivity)]
        have hL : 2000000000 * ((15 + i : ℕ) : ℝ) *
            ((1003 / 1000 : ℝ) * (((if i < 30 then (30 - i) * 2000000 else 0 : ℕ) : ℝ) /
                (2000000 * ((15 + i : ℕ) : ℝ))) + 1 / 1000000 +
              (1003 / 1000 : ℝ) * ((1 / (((15 + i : ℕ) : ℝ) / 15)) *
                ((sumRange Q_tbl (max 15 (i - 15)) 90 : ℝ) / (15 * 100000) + (128 / 100) * (5 / 100000)))) =
            1003 * (((if i < 30 then (30 - i) * 2000000 else 0 : ℕ) : ℝ) +
              20 * (sumRange Q_tbl (max 15 (i - 15)) 90 : ℝ) + 1920) + 2000 * ((15 + i : ℕ) : ℝ) := by
          field_simp [hden.ne']; ring
        have hR : 2000000000 * ((15 + i : ℕ) : ℝ) * ((P_tbl i : ℝ) / 100000) =
            20000 * ((15 + i : ℕ) : ℝ) * (P_tbl i : ℝ) := by ring
        rw [hL, hR]; exact hchkR
      · push Not at hs7
        have hF1_le : ∑ p ∈ F1, sieveV (p - 1) / ((p : ℝ) * sieveV w) ≤ 1 / 1000000 := by
          have h1 := first_sum_SPlus_le hw hy (s_lo := 7) (by norm_num) hs7
          have hmax0 : max (0 : ℝ) (3 / 7 - 1) = 0 := max_eq_left (by norm_num)
          rw [hmax0, mul_zero, zero_add] at h1; exact h1
        rw [P_tilde_def, if_neg (not_lt.mpr hs7)]
        by_cases hs8 : s < 8
        · have hlb : ∀ p ∈ F2, s - 1 ≤ Real.log y / Real.log (p : ℝ) - 1 := fun p hp => by
            have hp_sdiff := (Finset.mem_filter.mp hp).1
            have hp_prime := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp_sdiff).1).1
            have hp_le := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp_sdiff).1).2
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
            have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
            have hpw : (p : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp_le
            have := div_le_div_of_nonneg_left hlogy_pos.le (Real.log_pos hp1) (Real.log_le_log hp0 hpw)
            linarith
          have hb := hband78 Q_tbl Q_tilde Q_tilde_def (fun j => le_max_right _ _)
            (fun _ hs => (Q_tilde_pos hs).le) hs7 hs8 F2 (Finset.filter_subset _ _) hlb
          linarith
        · push Not at hs8
          have hF1_empty : F1 = ∅ := by
            ext p; simp only [F1, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hp hcube
            have hp_prime := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1
            have hp_le : p ≤ w := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).2
            have h1 := Real.log_le_log (by linarith) hcube
            rw [Real.log_pow] at h1; push_cast at h1
            have h2 : 8 * Real.log (w : ℝ) ≤ Real.log y := (le_div_iff₀ hlogw_pos).mp hs8
            have h3 : Real.log (p : ℝ) ≤ Real.log (w : ℝ) :=
              Real.log_le_log (by exact_mod_cast hp_prime.pos) (by exact_mod_cast hp_le)
            linarith
          rw [hF1_empty, Finset.sum_empty, zero_add]
          have hQ_tail : ∑ p ∈ F2, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * Q_tilde (Real.log y / Real.log (p : ℝ) - 1) ≤
              ∑ p ∈ primesUpTo w \ primesUpTo w0, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
                ((5 / 100000 : ℝ) * Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - 7))) := by
            have hfilt_sub : F2 ⊆ primesUpTo w \ primesUpTo w0 := Finset.filter_subset _ _
            have hcongr : ∑ p ∈ F2, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * Q_tilde (Real.log y / Real.log (p : ℝ) - 1) =
                ∑ p ∈ F2, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
                  ((5 / 100000 : ℝ) * Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - 7))) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hp_sdiff := (Finset.mem_filter.mp hp).1
              have hp_prime := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp_sdiff).1).1
              have hp_le := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp_sdiff).1).2
              have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
              have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
              have hpw : (p : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp_le
              have hu7 : 7 ≤ Real.log y / Real.log (p : ℝ) - 1 := by
                have := div_le_div_of_nonneg_left hlogy_pos.le (Real.log_pos hp1) (Real.log_le_log hp0 hpw)
                linarith
              rw [Q_tilde_def, if_neg (not_lt.mpr hu7)]
            rw [hcongr]
            exact Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun _ _ _ =>
              mul_nonneg (div_nonneg (sieveV_pos _).le (mul_nonneg (Nat.cast_nonneg _) (sieveV_pos _).le))
                (by positivity)
          exact hQ_tail.trans (sieve_step_ge_8 hw hy hs8)
    · -- Part B: Lower sieve V - SMinus ≤ V * Q_tilde s for s ≥ 2
      intro hs2
      have hdiv : (sieveV w - SMinus w0 y w ≤ sieveV w * Q_tilde s) ↔
          (sieveV w - SMinus w0 y w) / sieveV w ≤ Q_tilde s := by
        rw [div_le_iff₀ (sieveV_pos w), mul_comm]
      rw [hdiv, SMinus_buchstab, Finset.sum_div]
      have hsum_le : ∑ p ∈ primesUpTo w \ primesUpTo w0,
          (1 / (p : ℝ) * (SPlus w0 (y / (p : ℝ)) (p - 1) - sieveV (p - 1))) / sieveV w ≤
          ∑ p ∈ primesUpTo w \ primesUpTo w0,
            (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * P_tilde (Real.log y / Real.log (p : ℝ) - 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h1 := hIH_P p hp hs2
        have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ (p : ℝ)))
        have h3 := div_le_div_of_nonneg_right h2 (sieveV_pos w).le
        convert h3 using 1; ring
      refine hsum_le.trans ?_
      by_cases hs7 : s < 7
      · let i := Nat.floor ((s - 1) * 15)
        have hi15 : 15 ≤ i := Nat.le_floor (by norm_num; linarith)
        have hi90 : i < 90 := by rw [Nat.floor_lt (by linarith)]; norm_num; linarith
        have hs_lo_le : 1 + (i : ℝ) / 15 ≤ s := by
          have := Nat.floor_le (show 0 ≤ (s - 1) * 15 by linarith); linarith
        have hlb : ∀ p ∈ primesUpTo w \ primesUpTo w0,
            1 + ((i - 15 : ℕ) : ℝ) / 15 ≤ Real.log y / Real.log (p : ℝ) - 1 := by
          intro p hp
          have hp_prime := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1
          have hp_le := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).2
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
          have hpw : (p : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp_le
          have := div_le_div_of_nonneg_left hlogy_pos.le (Real.log_pos hp1) (Real.log_le_log hp0 hpw)
          rw [Nat.cast_sub hi15]; push_cast; linarith
        have hi_nn : (0 : ℝ) ≤ (i : ℝ) / 15 := by positivity
        have h2 := finite_and_tail_bound hw hy (s_lo := 1 + (i : ℝ) / 15) (by linarith) hs_lo_le
          (j0 := i - 15) (by omega) P_tbl P_tilde P_tilde_def (fun _ hs => (P_tilde_pos hs).le)
          (primesUpTo w \ primesUpTo w0) subset_rfl hlb
        rw [Q_tilde_def, if_pos hs7]
        have hchk := table_check_Q i (Finset.mem_Ico.mpr ⟨hi15, hi90⟩)
        have hchkR : (1003 : ℝ) * (20 * (sumRange P_tbl (i - 15) 90 : ℝ) + 1920) + 2000 * ((15 + i : ℕ) : ℝ) ≤
            20000 * ((15 + i : ℕ) : ℝ) * (Q_tbl i : ℝ) := by exact_mod_cast hchk
        refine h2.trans ?_
        have hden : (0 : ℝ) < ((15 + i : ℕ) : ℝ) := by positivity
        have hs_lo_eq : 1 + (i : ℝ) / 15 = ((15 + i : ℕ) : ℝ) / 15 := by push_cast; ring
        rw [hs_lo_eq]
        rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 2000000000 * ((15 + i : ℕ) : ℝ) by positivity)]
        have hL : 2000000000 * ((15 + i : ℕ) : ℝ) *
            ((1003 / 1000 : ℝ) * ((1 / (((15 + i : ℕ) : ℝ) / 15)) *
              ((sumRange P_tbl (i - 15) 90 : ℝ) / (15 * 100000) + (128 / 100) * (5 / 100000)))) =
            1003 * (20 * (sumRange P_tbl (i - 15) 90 : ℝ) + 1920) := by
          field_simp [hden.ne']; ring
        have hR : 2000000000 * ((15 + i : ℕ) : ℝ) * ((Q_tbl i : ℝ) / 100000) =
            20000 * ((15 + i : ℕ) : ℝ) * (Q_tbl i : ℝ) := by ring
        rw [hL, hR]; linarith
      · push Not at hs7
        rw [Q_tilde_def, if_neg (not_lt.mpr hs7)]
        by_cases hs8 : s < 8
        · have hlb : ∀ p ∈ primesUpTo w \ primesUpTo w0, s - 1 ≤ Real.log y / Real.log (p : ℝ) - 1 := fun p hp => by
            have hp_prime := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1
            have hp_le := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).2
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
            have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
            have hpw : (p : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp_le
            have := div_le_div_of_nonneg_left hlogy_pos.le (Real.log_pos hp1) (Real.log_le_log hp0 hpw)
            linarith
          have hb := hband78 P_tbl P_tilde P_tilde_def (fun j => le_max_left _ _)
            (fun _ hs => (P_tilde_pos hs).le) hs7 hs8 (primesUpTo w \ primesUpTo w0) subset_rfl hlb
          linarith
        · push Not at hs8
          have hP_tail : ∑ p ∈ primesUpTo w \ primesUpTo w0,
              (sieveV (p - 1) / ((p : ℝ) * sieveV w)) * P_tilde (Real.log y / Real.log (p : ℝ) - 1) =
              ∑ p ∈ primesUpTo w \ primesUpTo w0, (sieveV (p - 1) / ((p : ℝ) * sieveV w)) *
                ((5 / 100000 : ℝ) * Real.exp (-(Real.log y / Real.log (p : ℝ) - 1 - 7))) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp_prime := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1
            have hp_le := (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).2
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
            have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
            have hpw : (p : ℝ) ≤ (w : ℝ) := by exact_mod_cast hp_le
            have hu7 : 7 ≤ Real.log y / Real.log (p : ℝ) - 1 := by
              have := div_le_div_of_nonneg_left hlogy_pos.le (Real.log_pos hp1) (Real.log_le_log hp0 hpw)
              linarith
            rw [P_tilde_def, if_neg (not_lt.mpr hu7)]
          rw [hP_tail]
          exact sieve_step_ge_8 hw hy hs8

-- Section 7: Final assembly of H1

private lemma H1_proof :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      let x := t ^ 2
      let h := 64 * t
      let y := x + h
      let L := (h : ℝ) / Real.log x
      ∃ U V : Finset ℕ,
        (∀ d ∈ U, 0 < d) ∧ (∀ d ∈ V, 0 < d) ∧
        (∀ d ∈ U, d = 1 ∨ d.minFac ^ 8 ≤ y) ∧
        (∀ d ∈ U, ∀ p : ℕ, p.Prime → p ^ 8 ≤ y → (d = 1 ∨ p ≤ d.minFac) →
          ¬ p * p ∣ d ∧ (if p ∣ d then d / p else p * d) ∈ V) ∧
        85 * L < 20 * ((∑ d ∈ U, ((h : ℝ) / d - 1)) - (∑ d ∈ V, ((h : ℝ) / d + 1))) := by
  obtain ⟨X₀, hX₀_ge, hM3⟩ := mertens_third_lower
  -- Pick N large enough that:
  --   log t ≥ max(10^6, 1000 * log (P0 w0) + 1000), t^(1/4) ≥ max(w0 + 10, X₀ + 10)
  let B0 : ℝ := max (10000000 : ℝ) (max (1000 * Real.log (P0 w0 : ℝ) + 1000)
    (4 * Real.log ((max w0 X₀ + 10 : ℕ) : ℝ) + 100))
  let N : ℕ := Nat.ceil (Real.exp B0) + 100
  refine ⟨N, fun t ht => ?_⟩
  have hlogt_ge : B0 ≤ Real.log (t : ℝ) := by
    have h1 : Real.exp B0 ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp B0) ≤ t))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogt_1e6 : (10000000 : ℝ) ≤ Real.log (t : ℝ) := (le_max_left _ _).trans hlogt_ge
  have hlogt_P0 : 1000 * Real.log (P0 w0 : ℝ) + 1000 ≤ Real.log (t : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlogt_ge
  have hlogt_wX : 4 * Real.log ((max w0 X₀ + 10 : ℕ) : ℝ) + 100 ≤ Real.log (t : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogt_ge
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    by_contra hle; push Not at hle
    have : t = 0 := by exact_mod_cast (le_antisymm hle (Nat.cast_nonneg t))
    subst this; simp at hlogt_1e6; linarith
  have ht_ge_64 : 64 ≤ t := by
    by_contra hlt
    have h1 : Real.log (t : ℝ) ≤ (t : ℝ) := by linarith [Real.log_le_sub_one_of_pos ht_pos]
    have h2 : (t : ℝ) ≤ 64 := by exact_mod_cast (by omega : t ≤ 64)
    linarith
  let x := t ^ 2
  let h := 64 * t
  let y := x + h
  let L := (h : ℝ) / Real.log x
  let z : ℕ := Nat.floor ((y : ℝ) ^ ((1 : ℝ) / 8))
  let D : ℝ := (t : ℝ) / ((P0 w0 : ℝ) * (Real.log (t : ℝ)) ^ 2)
  let U := (DMinus w0 D z).filter (fun d => Even d.primeFactors.card)
  let V := (DMinus w0 D z).filter (fun d => Odd d.primeFactors.card)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by dsimp [y, x, h]; positivity
  -- Equivalence: m ≤ z ↔ m^8 ≤ y
  have hle_z_iff : ∀ m : ℕ, m ≤ z ↔ m ^ 8 ≤ y := by
    intro m
    have hpow : ((y : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = (y : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
    constructor
    · intro hm
      have h1 : (m : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 8) :=
        (by exact_mod_cast hm : (m : ℝ) ≤ (z : ℝ)).trans (Nat.floor_le (by positivity))
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg m) h1 8
      rw [hpow] at h2
      exact_mod_cast h2
    · intro hm8
      refine Nat.le_floor ?_
      have h1 : (m : ℝ) ^ 8 ≤ ((y : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 := by rw [hpow]; exact_mod_cast hm8
      by_contra hlt; push Not at hlt
      have h2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 8 ≠ 0)
      linarith
  obtain ⟨hU_pos, hV_pos, hU_mf, hU_c3⟩ := DMinus_UV_conds w0 D z
  refine ⟨U, V, hU_pos, hV_pos, fun d hd => (hU_mf d hd).imp id (hle_z_iff _).mp,
    fun d hd p hp hp8 hmin => hU_c3 d hd p hp ((hle_z_iff p).mpr hp8) hmin, ?_⟩
  -- Now prove the main quantitative inequality!
  -- Step 1: Bounds on z and log z
  have hy_ge : (t : ℝ) ^ 2 ≤ (y : ℝ) := by dsimp [y, x, h]; push_cast; nlinarith
  have hy_le : (y : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by
    dsimp [y, x, h]; push_cast
    have ht64 : (64 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_64
    nlinarith
  have hz_ge_real : (t : ℝ) ^ ((1 : ℝ) / 4) - 1 ≤ (z : ℝ) := by
    have h1 : (t : ℝ) ^ ((1 : ℝ) / 4) ≤ (y : ℝ) ^ ((1 : ℝ) / 8) := by
      have hsq : (t : ℝ) ^ ((1 : ℝ) / 4) = ((t : ℝ) ^ 2) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
      rw [hsq]; exact Real.rpow_le_rpow (by positivity) hy_ge (by norm_num)
    linarith [Nat.sub_one_lt_floor ((y : ℝ) ^ ((1 : ℝ) / 8))]
  have ht_q_ge : ((max w0 X₀ + 10 : ℕ) : ℝ) ≤ (t : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos ht_pos]
    have h1 : Real.log ((max w0 X₀ + 10 : ℕ) : ℝ) ≤ Real.log (t : ℝ) * (1 / 4) := by linarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by positivity)] at h2
  have hz_gt_w0 : w0 < z := by
    have : (w0 : ℝ) + 1 ≤ (z : ℝ) := by
      have h1 : (w0 : ℝ) + 10 ≤ ((max w0 X₀ + 10 : ℕ) : ℝ) := by
        push_cast; linarith [le_max_left (w0 : ℝ) (X₀ : ℝ)]
      linarith
    have : w0 + 1 ≤ z := by exact_mod_cast this
    omega
  have hz_ge_X0 : X₀ ≤ z := by
    have : (X₀ : ℝ) ≤ (z : ℝ) := by
      have h1 : (X₀ : ℝ) + 10 ≤ ((max w0 X₀ + 10 : ℕ) : ℝ) := by
        push_cast; linarith [le_max_right (w0 : ℝ) (X₀ : ℝ)]
      linarith
    exact_mod_cast this
  have hlogz_ub : Real.log (z : ℝ) ≤ (251 / 1000 : ℝ) * Real.log (t : ℝ) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by have := w0_ge_100; omega : 0 < z)
    have hz_le : (z : ℝ) ≤ (2 * (t : ℝ) ^ 2) ^ ((1 : ℝ) / 8) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow hy_pos.le hy_le (by norm_num))
    have h1 := Real.log_le_log hz_pos hz_le
    rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) (pow_ne_zero 2 ht_pos.ne'), Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlogz_pos : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := w0_ge_100; omega : 1 < z))
  -- Step 2: Bounds on D and log D
  have hP0_pos : (0 : ℝ) < (P0 w0 : ℝ) := by exact_mod_cast P0_pos w0
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hloglogt : Real.log (Real.log (t : ℝ)) ≤ (1 / 1000 : ℝ) * Real.log (t : ℝ) := by
    have hsq : Real.log (Real.log (t : ℝ)) ≤ 2 * Real.sqrt (Real.log (t : ℝ)) := by
      have h1 : Real.log (Real.log (t : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (t : ℝ))) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith)]
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < Real.log (t : ℝ)))
      linarith
    have hsq2 : 2 * Real.sqrt (Real.log (t : ℝ)) ≤ (1 / 1000 : ℝ) * Real.log (t : ℝ) := by
      have h1 : (2000 : ℝ) ≤ Real.sqrt (Real.log (t : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (t : ℝ)))
      rw [Real.mul_self_sqrt (by linarith)] at h2
      linarith
    linarith
  have hlogD_lb : (995 / 1000 : ℝ) * Real.log (t : ℝ) ≤ Real.log D := by
    dsimp only [D]
    rw [Real.log_div ht_pos.ne' (by positivity), Real.log_mul hP0_pos.ne' (by positivity), Real.log_pow]
    linarith
  have hD_gt1 : 1 < D := by
    have : 0 < Real.log D := by linarith
    by_contra hle; push Not at hle
    have := Real.log_nonpos hD_pos.le hle; linarith
  have hz_le_D : (z : ℝ) ≤ D := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by have := w0_ge_100; omega : 0 < z)
    have h1 := Real.exp_le_exp.mpr (show Real.log (z : ℝ) ≤ Real.log D by linarith)
    rwa [Real.exp_log hz_pos, Real.exp_log hD_pos] at h1
  -- Step 3: Apply sieve_main_induction at (z, D)!
  have hs_ge : (395 / 100 : ℝ) ≤ Real.log D / Real.log (z : ℝ) := by
    rw [le_div_iff₀ hlogz_pos]
    nlinarith
  have hsieve := (sieve_main_induction z D hz_gt_w0 hD_gt1).2 (by linarith)
  have hQ_ub := Q_tilde_at_395 hs_ge
  have hSMinus_lb : (96398 / 100000 : ℝ) * sieveV z ≤ SMinus w0 D z := by
    have h1 : sieveV z * Q_tilde (Real.log D / Real.log (z : ℝ)) ≤ sieveV z * (3602 / 100000) :=
      mul_le_mul_of_nonneg_left hQ_ub (sieveV_pos z).le
    linarith
  have hV_lb : (558 / 1000 : ℝ) / ((251 / 1000 : ℝ) * Real.log (t : ℝ)) ≤ sieveV z :=
    (div_le_div_of_nonneg_left (by norm_num) hlogz_pos hlogz_ub).trans (hM3 z hz_ge_X0)
  have hlogx_eq : Real.log (x : ℝ) = 2 * Real.log (t : ℝ) := by
    dsimp only [x]; rw [Nat.cast_pow, Real.log_pow]; ring
  have hL_pos : 0 < L := by
    dsimp only [L, h]; rw [hlogx_eq]; positivity
  have hmain_term : (428 / 100 : ℝ) * L ≤ (h : ℝ) * SMinus w0 D z := by
    have h1 : (96398 / 100000 : ℝ) * ((558 / 1000 : ℝ) / ((251 / 1000 : ℝ) * Real.log (t : ℝ))) ≤ SMinus w0 D z :=
      (mul_le_mul_of_nonneg_left hV_lb (by norm_num)).trans hSMinus_lb
    have h2 : (428 / 100 : ℝ) / Real.log (x : ℝ) ≤ SMinus w0 D z := by
      rw [hlogx_eq]
      have hnum : (428 / 100 : ℝ) / 2 ≤ (96398 / 100000 : ℝ) * (558 / 251 : ℝ) := by norm_num
      have hrew : (96398 / 100000 : ℝ) * ((558 / 1000 : ℝ) / ((251 / 1000 : ℝ) * Real.log (t : ℝ))) =
          ((96398 / 100000 : ℝ) * (558 / 251 : ℝ)) / Real.log (t : ℝ) := by ring
      rw [hrew] at h1
      calc (428 / 100 : ℝ) / (2 * Real.log (t : ℝ))
          = ((428 / 100 : ℝ) / 2) / Real.log (t : ℝ) := by ring
        _ ≤ ((96398 / 100000 : ℝ) * (558 / 251 : ℝ)) / Real.log (t : ℝ) :=
            div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ SMinus w0 D z := h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by dsimp [h]; positivity : (0 : ℝ) ≤ (h : ℝ))
    dsimp only [L]
    linarith [show (h : ℝ) * ((428 / 100 : ℝ) / Real.log (x : ℝ)) = (428 / 100 : ℝ) * ((h : ℝ) / Real.log (x : ℝ)) by ring]
  -- Step 4: Bound the rounding error |U| + |V| = (DMinus w0 D z).card ≤ (P0 w0) * D ≤ 0.001 * L
  have hcard_eq : ((U.card : ℝ) + (V.card : ℝ)) = ((DMinus w0 D z).card : ℝ) := by
    have hpart : DMinus w0 D z = U ∪ V := by
      ext d; simp only [U, V, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd; rcases Nat.even_or_odd d.primeFactors.card with he | ho
        · exact Or.inl ⟨hd, he⟩
        · exact Or.inr ⟨hd, ho⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint U V := by
      rw [Finset.disjoint_left]; intro d hU hV
      exact (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hU).2) (Finset.mem_filter.mp hV).2
    have hcardN : (DMinus w0 D z).card = U.card + V.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hcardN.symm
  have herr_le : (U.card : ℝ) + (V.card : ℝ) ≤ (1 / 1000 : ℝ) * L := by
    rw [hcard_eq]
    have h1 := DMinus_card_le w0 hz_le_D hD_gt1.le
    have h2 : (P0 w0 : ℝ) * D = (t : ℝ) / (Real.log (t : ℝ)) ^ 2 := by
      dsimp only [D]; field_simp [hP0_pos.ne']
    rw [h2] at h1
    refine h1.trans ?_
    dsimp only [L, h]; rw [hlogx_eq]; push_cast
    rw [show (1 / 1000 : ℝ) * (64 * (t : ℝ) / (2 * Real.log (t : ℝ))) =
      ((32 / 1000 : ℝ) * Real.log (t : ℝ)) * ((t : ℝ) / (Real.log (t : ℝ)) ^ 2) by
        field_simp [(by linarith : Real.log (t : ℝ) ≠ 0)]; ring]
    have hge1 : (1 : ℝ) ≤ (32 / 1000 : ℝ) * Real.log (t : ℝ) := by linarith
    calc (t : ℝ) / (Real.log (t : ℝ)) ^ 2
        = 1 * ((t : ℝ) / (Real.log (t : ℝ)) ^ 2) := (one_mul _).symm
      _ ≤ ((32 / 1000 : ℝ) * Real.log (t : ℝ)) * ((t : ℝ) / (Real.log (t : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hge1 (by positivity)
  -- Step 5: Rewrite target sum and conclude!
  have hsum_rew : (∑ d ∈ U, ((h : ℝ) / (d : ℝ) - 1)) - (∑ d ∈ V, ((h : ℝ) / (d : ℝ) + 1)) =
      (h : ℝ) * SMinus w0 D z - ((U.card : ℝ) + (V.card : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    have hUV := SMinus_eq_UV_diff w0 D z (h : ℝ)
    linarith
  rw [hsum_rew]
  linarith

end Part23

theorem solution_H1 :
    OMA.R_prime_gaps_are_o_sqrt_p_n_under_the_riemann_hypothesis_p_0115_R1.H1 :=
  H1_proof

end OMA.P_prime_gaps_R1_H1

theorem OMA.solution :
    OMA.R_prime_gaps_are_o_sqrt_p_n_under_the_riemann_hypothesis_p_0115_R1.H1 :=
  OMA.P_prime_gaps_R1_H1.solution_H1
