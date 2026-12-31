import OMAReductions.R_Green43_green_43_variants_general_exponent_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Int.CardIntervalMod

/-!
# Green's Problem 43: the classical exponent range

An elementary dyadic prime count and a second-moment estimate give the uniform bound.
-/

-- Credit: @bigdegenenergy

section

open Filter Real Finset

private def dyadic (n : ℕ) : Finset ℕ := {p ∈ Ioc n (2 * n) | p.Prime}

private def residue (N : ℕ) (m b : ℤ) : Finset ℤ := {x ∈ Ioc (0 : ℤ) N | x ≡ b [ZMOD m]}

private theorem eventually_log_le {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, log x ≤ c * x ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound hc, eventually_ge_atTop 0] with x hx hx0
  rw [norm_of_nonneg (rpow_nonneg hx0 _)] at hx
  exact (le_norm_self _).trans hx

-- The central binomial coefficient gives a quantitative version of Bertrand's argument.
private theorem eventually_dyadic :
    ∀ᶠ n : ℕ in atTop, log 4 / 6 * n ≤ #(dyadic n) * log (2 * n) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos (α := ℝ))).eventually
    (eventually_log_le one_half_pos (show 0 < log 4 / 24 by positivity)), eventually_ge_atTop 4]
    with n hlog hn
  have h : 4 ^ n < n * (4 ^ (2 * n / 3) * (2 * n) ^ (Nat.sqrt (2 * n) + #(dyadic n))) := by
    refine (Nat.four_pow_lt_mul_centralBinom n hn).trans_le (Nat.mul_le_mul_left n ?_)
    rw [← Nat.prod_pow_factorization_centralBinom, ← prod_filter_of_ne (p := Nat.Prime)]
    swap
    · intro p _ h
      contrapose! h
      rw [Nat.factorization_eq_zero_of_not_prime _ h, pow_zero]
    calc _ ≤ ∏ p ∈ Nat.primesLE (2 * n), ((if p ≤ 2 * n / 3 then p else 1) *
          (if p ≤ Nat.sqrt (2 * n) ∨ n < p then 2 * n else 1)) := prod_le_prod' fun p hp => by
          have hp' := (Nat.mem_primesLE.mp hp).2
          have h : p ^ n.centralBinom.factorization p ≤ 2 * n :=
            Nat.pow_factorization_choose_le (by omega)
          split_ifs with hb hc hc
          · exact h.trans (Nat.le_mul_of_pos_left _ hp'.pos)
          · rw [mul_one]
            exact (pow_le_pow_right₀ hp'.one_lt.le (Nat.factorization_choose_le_one
              (Nat.sqrt_lt'.mp (by omega)))).trans (pow_one p).le
          · rwa [one_mul]
          · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega)
              (by omega : p ≤ n) (by omega), pow_zero, one_mul]
      _ ≤ _ := by
        rw [prod_mul_distrib, ← prod_filter, ← prod_filter, prod_const, filter_or]
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega)
          ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)))
        · refine (prod_le_prod_of_subset_of_one_le' (fun p hp => ?_) fun p hp _ =>
            (Nat.prime_of_mem_primesLE hp).one_lt.le).trans (primorial_le_four_pow (2 * n / 3))
          simp_all [Nat.mem_primesLE]
        · exact (card_le_card (t := Icc 1 (Nat.sqrt (2 * n))) fun p hp => by
            simp_all [Nat.mem_primesLE, Nat.Prime.one_le]).trans (by simp)
        · exact card_le_card fun p hp => by simp_all [dyadic, Nat.mem_primesLE]
  have h' := log_lt_log (by positivity) ((Nat.cast_lt (α := ℝ)).mpr h)
  push_cast at h'
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) < n := by linarith
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, Nat.cast_add] at h'
  rw [← sqrt_eq_rpow] at hlog
  have h1 : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * n / 3 := by
    simpa using Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3)
  have h2 : (Nat.sqrt (2 * n) : ℝ) ≤ √(2 * n) := by
    simpa using nat_sqrt_le_real_sqrt (a := 2 * n)
  have h3 : 0 ≤ log (2 * n) := log_nonneg (by linarith)
  have h4 : log n ≤ √(2 * n) * log (2 * n) := (log_le_log this (by linarith)).trans
    (le_mul_of_one_le_left h3 (one_le_sqrt.mpr (by linarith)))
  have h5 : √(2 * n) * log (2 * n) ≤ log 4 / 24 * (2 * n) := by
    refine (mul_le_mul_of_nonneg_left hlog (sqrt_nonneg _)).trans_eq ?_
    rw [mul_left_comm, mul_self_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h1 (log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)),
    mul_le_mul_of_nonneg_right h2 h3]

private theorem residue_bounds (N : ℕ) {m : ℤ} (hm : 0 < m) (b : ℤ) :
    |(#(residue N m b) : ℝ) - N / m| ≤ 1 := by
  suffices h : |(#(residue N m b) : ℚ) - N / m| ≤ 1 by exact_mod_cast h
  have h := Int.Ioc_filter_modEq_card 0 N hm b
  have e : (((N : ℤ) : ℚ) - b) / m = N / m + (((0 : ℤ) : ℚ) - b) / m := by push_cast; ring
  rw [e, max_eq_left (sub_nonneg.mpr (Int.floor_mono (le_add_of_nonneg_left (by positivity))))] at h
  generalize (((0 : ℤ) : ℚ) - b) / m = y at h
  have h' : (#(residue N m b) : ℚ) = ⌊N / m + y⌋ - ⌊y⌋ := by exact_mod_cast h
  rw [h', abs_le]
  constructor <;> linarith [Int.floor_le (N / (m : ℚ) + y), Int.lt_floor_add_one (N / (m : ℚ) + y),
    Int.floor_le y, Int.lt_floor_add_one y]

private theorem residue_inter_le (N : ℕ) (a : ℕ → ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : (#(residue N p (a p) ∩ residue N q (a q)) : ℝ) ≤ N / (p * q) + 1 := by
  obtain h | ⟨b, hb⟩ := (residue N p (a p) ∩ residue N q (a q)).eq_empty_or_nonempty
  · rw [h, card_empty, Nat.cast_zero]; positivity
  have h := abs_le.mp (residue_bounds N (m := p * q) (by exact_mod_cast Nat.mul_pos hp.pos hq.pos) b)
  have hsub : residue N p (a p) ∩ residue N q (a q) ⊆ residue N (p * q) b := fun x hx => by
    simp only [residue, mem_inter, mem_filter] at hx hb ⊢
    exact ⟨hx.1.1, (Int.modEq_and_modEq_iff_modEq_mul
      (by simpa using (Nat.coprime_primes hp hq).mpr hne)).mp
      ⟨hx.1.2.trans hb.1.2.symm, hx.2.2.trans hb.2.2.symm⟩⟩
  have := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  push_cast at h
  linarith

-- Double-count incidences and ordered pairs of incidences, then use Cauchy–Schwarz.
private theorem moment_bound (P : Finset ℕ) (D : Finset ℤ) (A : ℕ → Finset ℤ)
    (h : ∀ p ∈ P, A p ⊆ D) :
    (∑ p ∈ P, (#(A p) : ℝ)) ^ 2 ≤ #D * ∑ p ∈ P, ∑ q ∈ P, (#(A p ∩ A q) : ℝ) := by
  have e : ∀ s ⊆ D, ∑ x ∈ D, (if x ∈ s then 1 else 0 : ℝ) = #s := fun s hs => by
    simp [inter_eq_right.mpr hs]
  calc _ = (∑ x ∈ D, ∑ p ∈ P, (if x ∈ A p then 1 else 0 : ℝ)) ^ 2 := by
        rw [sum_comm]
        exact congrArg (· ^ 2) (sum_congr rfl fun p hp => (e _ (h p hp)).symm)
    _ ≤ #D * ∑ x ∈ D, (∑ p ∈ P, (if x ∈ A p then 1 else 0 : ℝ)) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by
      simp_rw [sq, sum_mul_sum, ite_zero_mul_ite_zero, ← mem_inter, mul_one]
      rw [sum_comm]
      refine congrArg _ (sum_congr rfl fun p hp => ?_)
      rw [sum_comm]
      exact sum_congr rfl fun q _ => e _ (inter_subset_left.trans (h p hp))

private theorem sieve_bound (N : ℕ) (a : ℕ → ℤ) {X : ℝ} (hX : 0 < X) (hn : 2 ≤ ⌊X⌋₊)
    (hN : 4 * X ≤ N) (hN' : X ^ 2 ≤ N) (hk : 0 < #(dyadic ⌊X⌋₊)) :
    N * #(dyadic ⌊X⌋₊) ≤ 64 * X * #(Green43.sievedSet N a X (2 * X)) := by
  have key : ∀ p ∈ dyadic ⌊X⌋₊, p.Prime ∧ X ≤ p ∧ (p : ℝ) < 2 * X := fun p hp => by
    simp [dyadic] at hp
    obtain ⟨⟨hlo, hhi⟩, hp⟩ := hp
    have := hp.eq_two_or_odd
    refine ⟨hp, (Nat.lt_of_floor_lt hlo).le, ?_⟩
    exact (show (p : ℝ) < 2 * ⌊X⌋₊ by exact_mod_cast (show p < 2 * ⌊X⌋₊ by omega)).trans_le
      (by gcongr; exact Nat.floor_le hX.le)
  have hsub : ∀ p ∈ dyadic ⌊X⌋₊, residue N p (a p) ⊆ Green43.sievedSet N a X (2 * X) :=
    fun p hp x hx => by
    obtain ⟨h, hx⟩ := mem_filter.mp hx
    obtain ⟨hp, h1, h2⟩ := key p hp
    rw [mem_Ioc] at h
    classical
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h.2⟩, p, hp, h1, h2, hx.symm.dvd⟩
  have hu : (N : ℝ) / X * X = N := div_mul_cancel₀ _ hX.ne'
  have hu4 : 4 ≤ (N : ℝ) / X := (le_div_iff₀ hX).mpr hN
  have hw : 1 ≤ (N : ℝ) / X ^ 2 := (one_le_div (by positivity)).mpr hN'
  have hkX : (#(dyadic ⌊X⌋₊) : ℝ) ≤ X := (Nat.cast_le.mpr ((card_filter_le _ _).trans
    (by rw [Nat.card_Ioc]; omega : #(Ioc ⌊X⌋₊ (2 * ⌊X⌋₊)) ≤ ⌊X⌋₊))).trans (Nat.floor_le hX.le)
  have hkw : (#(dyadic ⌊X⌋₊) : ℝ) * (N / X ^ 2) ≤ N / X :=
    (mul_le_mul_of_nonneg_right hkX (by positivity)).trans_eq (by field_simp)
  have hA : ∀ p ∈ dyadic ⌊X⌋₊, N / X / 4 ≤ (#(residue N p (a p)) : ℝ) ∧
      (#(residue N p (a p)) : ℝ) ≤ 2 * (N / X) := fun p hp => by
    obtain ⟨hp, h1, h2⟩ := key p hp
    have h := abs_le.mp (residue_bounds N (Int.natCast_pos.mpr hp.pos) (a p))
    push_cast at h
    have : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hlo : (N : ℝ) / (2 * X) ≤ N / p := by gcongr
    have hhi : (N : ℝ) / p ≤ N / X := by gcongr
    rw [mul_comm, ← div_div] at hlo
    constructor <;> linarith [h.1, h.2]
  have h1 : #(dyadic ⌊X⌋₊) * (N / X / 4) ≤ ∑ p ∈ dyadic ⌊X⌋₊, (#(residue N p (a p)) : ℝ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun p hp => (hA p hp).1
  have h2 : ∑ p ∈ dyadic ⌊X⌋₊, ∑ q ∈ dyadic ⌊X⌋₊, (#(residue N p (a p) ∩ residue N q (a q)) : ℝ)
      ≤ #(dyadic ⌊X⌋₊) * (4 * (N / X)) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    have h : ∑ q ∈ (dyadic ⌊X⌋₊).erase p, (#(residue N p (a p) ∩ residue N q (a q)) : ℝ)
        ≤ #(dyadic ⌊X⌋₊) * (2 * (N / X ^ 2)) := by
      refine (sum_le_card_nsmul _ _ (2 * ((N : ℝ) / X ^ 2)) fun q hq => ?_).trans ?_
      · obtain ⟨hp', h1, -⟩ := key p hp
        obtain ⟨hq', h2, -⟩ := key q (mem_of_mem_erase hq)
        have : (N : ℝ) / (p * q) ≤ N / X ^ 2 := by rw [sq]; gcongr
        linarith [residue_inter_le N a hp' hq' (ne_of_mem_erase hq).symm]
      · rw [nsmul_eq_mul]; gcongr; exact erase_subset _ _
    rw [← add_sum_erase _ _ hp, inter_self]
    linarith [(hA p hp).2]
  have hm := moment_bound _ _ (fun p => residue N p (a p)) hsub
  have hk' : (0 : ℝ) < #(dyadic ⌊X⌋₊) := Nat.cast_pos.mpr hk
  have h3 := (pow_le_pow_left₀ (by positivity) h1 2).trans
    (hm.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
  have h4 : #(dyadic ⌊X⌋₊) * ((N : ℝ) / X) ≤ 64 * #(Green43.sievedSet N a X (2 * X)) :=
    le_of_mul_le_mul_right (by nlinarith only [h3])
      (show 0 < #(dyadic ⌊X⌋₊) * ((N : ℝ) / X) from mul_pos hk' (by linarith))
  rw [← hu]
  linarith [mul_le_mul_of_nonneg_left h4 hX.le]

theorem OMA.solution : OMA.R_Green43_green_43_variants_general_exponent_R2.H1 := by
  intro α hα hαh ε hε
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [((tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hα)).comp hcast).eventually
      (eventually_dyadic.and (eventually_ge_atTop 2)),
    ((tendsto_rpow_atTop (sub_pos.mpr (show α < 1 by linarith))).comp hcast).eventually_ge_atTop 4,
    (hcast.const_mul_atTop two_pos).eventually
      (eventually_log_le hε (show 0 < log 4 / 768 / 2 ^ ε by positivity)),
    eventually_gt_atTop 0] with N ⟨hp, hn⟩ hw hl hN a
  simp only [Function.comp_apply] at hp hn hw
  set X := (N : ℝ) ^ α with hXdef
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hX : 0 < X := rpow_pos_of_pos hN0 _
  have hbig : 4 * X ≤ N := by
    refine (mul_le_mul_of_nonneg_right hw hX.le).trans_eq ?_
    rw [hXdef, ← rpow_add hN0, sub_add_cancel, rpow_one]
  have hbig' : X ^ 2 ≤ N := by
    rw [sq, hXdef, ← rpow_add hN0]
    exact (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) (by linarith)).trans_eq (rpow_one _)
  have hn' : (2 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hn
  have hk : 64 * X ≤ #(dyadic ⌊X⌋₊) * (N : ℝ) ^ ε := by
    have h1 : log (2 * ⌊X⌋₊) ≤ log 4 / 768 * (N : ℝ) ^ ε := by
      refine (log_le_log (by linarith) (show (2 : ℝ) * ⌊X⌋₊ ≤ 2 * N by
        linarith [Nat.floor_le hX.le])).trans (hl.trans_eq ?_)
      rw [mul_rpow (by norm_num) hN0.le]; field_simp
    have h2 := hp.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    have hXn : X ≤ 2 * ⌊X⌋₊ := by linarith [Nat.lt_floor_add_one X]
    refine le_of_mul_le_mul_left ?_ (show 0 < log 4 / 768 by positivity)
    linarith [mul_le_mul_of_nonneg_left hXn (log_nonneg (show (1 : ℝ) ≤ 4 by norm_num))]
  have hk0 : 0 < #(dyadic ⌊X⌋₊) := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hk; linarith
  refine le_of_mul_le_mul_left ?_ (show 0 < 64 * X by positivity)
  calc 64 * X * (N : ℝ) ^ (1 - ε) ≤ #(dyadic ⌊X⌋₊) * (N : ℝ) ^ ε * (N : ℝ) ^ (1 - ε) :=
        mul_le_mul_of_nonneg_right hk (rpow_nonneg hN0.le _)
    _ = N * #(dyadic ⌊X⌋₊) := by rw [mul_assoc, ← rpow_add hN0, add_sub_cancel, rpow_one, mul_comm]
    _ ≤ _ := sieve_bound N a hX hn hbig hbig' hk0

end
