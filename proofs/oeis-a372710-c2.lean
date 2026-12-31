import OMAStatements.S_oeis_a372710_c2
import Mathlib

/-!
# OEIS A372710: the constants in the asymptotics of the sums of sigma(j k)

Proof. Every divisor of `j k` is `g h` in exactly one way with `g ∣ j`, `h ∣ k` and `h` coprime to
`j / g` (`split_sum`). Writing the coprimality as a sum of `mu(d)` gives
`A372675(n) = ∑ d, mu(d) d T(n/d)^2` with `T(m) = sigma(1) + ... + sigma(m)` (`S_formula`), the summed
form of the identity in Alienchisel's comment on upstream issue 115988. Dominated convergence, used
twice, gives `T(m)/m^2 → pi^2/12` (`T_lim`) and
`A372675(n)/n^4 → (pi^2/12)^2 ∑ mu(d)/d^3 = pi^4/(144 zeta(3))` (`S_lim`). Twice the partial sum of
`a` is `A372675(n)` plus the sum of `sigma(k^2)` over `k ≤ n` (`triangle`), and that sum as well as
`a(n)` is at most `n^3 (1 + 2 log n)` (`small`).

See the statement file for earlier work by Alienchisel, NOELOO6, jswiergo and tox5tox5.
-/

namespace OMA.P_oeis_a372710_c2

open OMA.S_oeis_a372710_c2

open Finset ArithmeticFunction

/-! ### Divisors of a product -/

private lemma split_sum (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    sigma 1 (j * k) = ∑ g ∈ j.divisors, ∑ h ∈ k.divisors,
      if Nat.Coprime h (j / g) then g * h else 0 := by
  rw [sigma_one_apply, ← Finset.sum_product', ← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun p _ => p.1 * p.2) (fun e _ => (Nat.gcd e j, e / Nat.gcd e j))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1.1 hp.1.2.1, by positivity⟩
  · intro e he
    simp only [mem_filter, mem_product, Nat.mem_divisors] at he ⊢
    have hg : 0 < Nat.gcd e j := Nat.gcd_pos_of_pos_right _ hj
    have hc : Nat.Coprime (e / Nat.gcd e j) (j / Nat.gcd e j) := Nat.coprime_div_gcd_div_gcd hg
    refine ⟨⟨⟨Nat.gcd_dvd_right _ _, hj.ne'⟩, ?_, hk.ne'⟩, hc⟩
    refine hc.dvd_of_dvd_mul_left ?_
    refine Nat.dvd_of_mul_dvd_mul_left hg ?_
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact he.1
  · rintro ⟨g, h⟩ hp
    simp only [mem_filter, mem_product, Nat.mem_divisors] at hp
    obtain ⟨⟨⟨⟨c, rfl⟩, h0⟩, -⟩, hc⟩ := hp
    have hg : 0 < g := Nat.pos_of_ne_zero fun h => by simp [h] at h0
    rw [Nat.mul_div_cancel_left _ hg] at hc
    have e : Nat.gcd (g * h) (g * c) = g := by rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
    simp only [e, Nat.mul_div_cancel_left _ hg]
  · intro e he
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  · intro p hp; rfl

private lemma sum_divisors_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ j ∈ Icc 1 n, ∑ g ∈ j.divisors, f g (j / g) =
      ∑ g ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / g), f g c := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 / p.2⟩) (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, g⟩ hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
    have hg := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
    exact ⟨⟨hg, (Nat.le_of_dvd (by omega) hp.2.1).trans hp.1.2⟩,
      Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.1) hg, Nat.div_le_div_right hp.1.2⟩
  · rintro ⟨g, c⟩ hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
    have hle := (Nat.le_div_iff_mul_le (by omega)).mp hp.2.2
    have hpos : 0 < g * c := Nat.mul_pos (by omega) (by omega)
    exact ⟨⟨hpos, by rw [mul_comm]; exact hle⟩, Dvd.intro _ rfl, hpos.ne'⟩
  · rintro ⟨j, g⟩ hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp
    simp only [Nat.mul_div_cancel' hp.2.1]
  · rintro ⟨g, c⟩ hp
    simp only [mem_sigma, mem_Icc] at hp
    simp only [Nat.mul_div_cancel_left c (show 0 < g by omega)]
  · rintro ⟨j, g⟩ hp; rfl

private lemma sum_mult {M : Type*} [AddCommMonoid M] (n d : ℕ) (hd : 0 < d) (F : ℕ → M) :
    ∑ x ∈ Icc 1 n, (if d ∣ x then F x else 0) = ∑ y ∈ Icc 1 (n / d), F (d * y) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun y _ => d * y) (fun x _ => x / d) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_Icc] at hy ⊢
    exact ⟨⟨Nat.mul_pos hd (by omega), by
      have := (Nat.le_div_iff_mul_le hd).mp hy.2; rwa [mul_comm]⟩, Dvd.intro _ rfl⟩
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hx.2) hd, Nat.div_le_div_right hx.1.2⟩
  · intro y _; exact Nat.mul_div_cancel_left _ hd
  · intro x hx; exact Nat.mul_div_cancel' (mem_filter.mp hx).2
  · intro y _; rfl

/-- `sigma(1) + ... + sigma(m)`, as a sum over pairs. -/
private def T (m : ℕ) : ℝ := ∑ g ∈ Icc 1 m, ∑ _c ∈ Icc 1 (m / g), (g : ℝ)

private lemma T_swap (m : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ g ∈ Icc 1 m, ∑ c ∈ Icc 1 (m / g), f g c = ∑ c ∈ Icc 1 m, ∑ g ∈ Icc 1 (m / c), f g c := by
  refine Finset.sum_comm' ?_
  intro g c
  simp only [mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have := (Nat.le_div_iff_mul_le (by omega)).mp h4
    refine ⟨⟨h1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])⟩, h3, ?_⟩
    exact h4.trans (Nat.div_le_self _ _)
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have := (Nat.le_div_iff_mul_le (by omega)).mp h2
    refine ⟨⟨h1, h2.trans (Nat.div_le_self _ _)⟩, h3, ?_⟩
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])

private lemma cop_moebius (h c : ℕ) (hc : 0 < c) (n : ℕ) (hn : c ≤ n) :
    (if Nat.Coprime h c then (1 : ℝ) else 0) =
      ∑ d ∈ Icc 1 n, (moebius d : ℝ) * ((if d ∣ h then 1 else 0) * (if d ∣ c then 1 else 0)) := by
  have h1 : ∑ d ∈ (Nat.gcd h c).divisors, (moebius d : ℤ) = if Nat.gcd h c = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  have h2 : (Nat.gcd h c).divisors = (Icc 1 n).filter (fun d => d ∣ h ∧ d ∣ c) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.2 hc, (Nat.le_of_dvd hc h.2).trans hn⟩, h⟩
    · rintro ⟨_, h⟩
      exact ⟨h, (Nat.gcd_pos_of_pos_right _ hc).ne'⟩
  have h3 := congrArg (fun z : ℤ => (z : ℝ)) h1
  simp only [Int.cast_sum, h2, sum_filter] at h3
  simp only [Nat.Coprime]
  rw [show (if Nat.gcd h c = 1 then (1 : ℝ) else 0) = (((if Nat.gcd h c = 1 then 1 else 0 : ℤ)) : ℝ)
    by split_ifs <;> simp, ← h3]
  refine sum_congr rfl fun d _ => ?_
  by_cases a : d ∣ h <;> by_cases b : d ∣ c <;> simp [a, b]

private lemma S_formula (n : ℕ) :
    (a372675 n : ℝ) = ∑ d ∈ Icc 1 n, (moebius d : ℝ) * ((d : ℝ) * T (n / d) ^ 2) := by
  have s1 : (a372675 n : ℝ) = ∑ g ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / g), ∑ h ∈ Icc 1 n,
      ∑ _b ∈ Icc 1 (n / h), (if Nat.Coprime h c then (1 : ℝ) else 0) * (g * h) := by
    rw [← sum_divisors_Icc n (fun g c => ∑ h ∈ Icc 1 n,
      ∑ _b ∈ Icc 1 (n / h), (if Nat.Coprime h c then (1 : ℝ) else 0) * (g * h))]
    unfold a372675
    push_cast
    refine sum_congr rfl fun j hj => ?_
    have hj' := (mem_Icc.mp hj).1
    have : ∀ k ∈ Icc 1 n, ((sigma 1 (j * k) : ℕ) : ℝ) = ∑ g ∈ j.divisors, ∑ h ∈ k.divisors,
        (if Nat.Coprime h (j / g) then (1 : ℝ) else 0) * (g * h) := by
      intro k hk
      rw [split_sum j k hj' (mem_Icc.mp hk).1]
      push_cast
      refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
      split_ifs <;> simp
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun g _ => ?_
    exact sum_divisors_Icc n (fun h _ => (if Nat.Coprime h (j / g) then (1 : ℝ) else 0) * (g * h))
  have s2 : (a372675 n : ℝ) = ∑ g ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / g), ∑ h ∈ Icc 1 n,
      ∑ _b ∈ Icc 1 (n / h), ∑ d ∈ Icc 1 n, (moebius d : ℝ) *
        (((if d ∣ c then 1 else 0) * g) * ((if d ∣ h then 1 else 0) * h)) := by
    rw [s1]
    refine sum_congr rfl fun g _ => sum_congr rfl fun c hc => sum_congr rfl fun h _ =>
      sum_congr rfl fun b _ => ?_
    have hc' := mem_Icc.mp hc
    rw [cop_moebius h c hc'.1 n (hc'.2.trans (Nat.div_le_self _ _)), sum_mul]
    refine sum_congr rfl fun d _ => ?_
    ring
  have s3 : (a372675 n : ℝ) = ∑ d ∈ Icc 1 n, (moebius d : ℝ) *
      ((∑ g ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / g), (if d ∣ c then (1 : ℝ) else 0) * g) *
        (∑ h ∈ Icc 1 n, ∑ _b ∈ Icc 1 (n / h), (if d ∣ h then (1 : ℝ) else 0) * h)) := by
    rw [s2]
    have x1 : ∀ d : ℕ, (moebius d : ℝ) *
        ((∑ g ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / g), (if d ∣ c then (1 : ℝ) else 0) * g) *
          (∑ h ∈ Icc 1 n, ∑ _b ∈ Icc 1 (n / h), (if d ∣ h then (1 : ℝ) else 0) * h)) =
        ∑ g ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / g), ∑ h ∈ Icc 1 n, ∑ _b ∈ Icc 1 (n / h),
          (moebius d : ℝ) *
            (((if d ∣ c then 1 else 0) * g) * ((if d ∣ h then 1 else 0) * h)) := by
      intro d
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [mul_sum, mul_sum]
    simp only [x1]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
  rw [s3]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_Icc.mp hd).1
  have t1 : ∑ g ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / g), (if d ∣ c then (1 : ℝ) else 0) * g = T (n / d) := by
    rw [T_swap n (fun g c => (if d ∣ c then (1 : ℝ) else 0) * g)]
    have : ∀ c ∈ Icc 1 n, ∑ g ∈ Icc 1 (n / c), (if d ∣ c then (1 : ℝ) else 0) * g =
        if d ∣ c then ∑ g ∈ Icc 1 (n / c), (g : ℝ) else 0 := by
      intro c _; split_ifs <;> simp
    rw [sum_congr rfl this, sum_mult n d hd', T, T_swap (n / d) (fun g _ => (g : ℝ))]
    refine sum_congr rfl fun y _ => ?_
    rw [Nat.div_div_eq_div_mul]
  have t2 : ∑ h ∈ Icc 1 n, ∑ _b ∈ Icc 1 (n / h), (if d ∣ h then (1 : ℝ) else 0) * h =
      d * T (n / d) := by
    have : ∀ h ∈ Icc 1 n, ∑ _b ∈ Icc 1 (n / h), (if d ∣ h then (1 : ℝ) else 0) * h =
        if d ∣ h then ∑ _b ∈ Icc 1 (n / h), (h : ℝ) else 0 := by
      intro c _; split_ifs <;> simp
    rw [sum_congr rfl this, sum_mult n d hd', T, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Nat.div_div_eq_div_mul, mul_sum]
    push_cast; rfl
  rw [t1, t2]; ring

/-! ### The two limits -/

open Filter Topology

private noncomputable def tri (q : ℕ) : ℝ := (q : ℝ) * (q + 1) / 2

private lemma sum_Icc_tri (q : ℕ) : ∑ g ∈ Icc 1 q, (g : ℝ) = tri q := by
  induction q with
  | zero => simp [tri]
  | succ q ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; unfold tri; push_cast; ring

private lemma tri_zero : tri 0 = 0 := by simp [tri]

private lemma tri_nonneg (q : ℕ) : 0 ≤ tri q := by unfold tri; positivity

private lemma tri_le (q : ℕ) : tri q ≤ (q : ℝ) ^ 2 := by
  unfold tri
  rcases Nat.eq_zero_or_pos q with rfl | h
  · simp
  · have : (1 : ℝ) ≤ q := by exact_mod_cast h
    nlinarith

private lemma T_tsum (m : ℕ) : T m = ∑' c : ℕ, tri (m / c) := by
  rw [T, T_swap m (fun g _ => (g : ℝ)), tsum_eq_sum (s := Icc 1 m)]
  · exact sum_congr rfl fun c _ => sum_Icc_tri _
  · intro c hc
    have : m / c = 0 := by
      rw [mem_Icc] at hc
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp
      · exact Nat.div_eq_of_lt (by omega)
    rw [this, tri_zero]

private lemma div_ratio (c : ℕ) :
    Tendsto (fun m : ℕ => ((m / c : ℕ) : ℝ) / m) atTop (𝓝 (1 / c)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / (c : ℝ)) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr fun m => ?_
  simp only [Function.comp]
  rw [one_div_mul_eq_div, Nat.floor_div_eq_div]

private lemma div_le_ratio (m c : ℕ) : ((m / c : ℕ) : ℝ) / m ≤ 1 / c := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_iff₀ hm', one_div_mul_eq_div]
    exact Nat.cast_div_le

private lemma tri_bound (m c : ℕ) : tri (m / c) / (m : ℝ) ^ 2 ≤ 1 / (c : ℝ) ^ 2 := by
  calc tri (m / c) / (m : ℝ) ^ 2 ≤ ((m / c : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
        gcongr; exact tri_le _
    _ = (((m / c : ℕ) : ℝ) / m) ^ 2 := by rw [div_pow]
    _ ≤ (1 / (c : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (div_le_ratio m c) 2
    _ = 1 / (c : ℝ) ^ 2 := by rw [div_pow, one_pow]

private lemma T_lim : Tendsto (fun m : ℕ => T m / (m : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2 / 12)) := by
  have e : ∀ m : ℕ, T m / (m : ℝ) ^ 2 = ∑' c : ℕ, tri (m / c) / (m : ℝ) ^ 2 := fun m => by
    rw [T_tsum, tsum_div_const]
  simp only [e]
  have hs : ∑' c : ℕ, (1 / (c : ℝ)) ^ 2 / 2 = Real.pi ^ 2 / 12 := by
    have := (hasSum_zeta_two.div_const 2).tsum_eq
    simp only [one_div, inv_pow] at this ⊢
    rw [this]; ring
  rw [← hs]
  refine tendsto_tsum_of_dominated_convergence (bound := fun c : ℕ => 1 / (c : ℝ) ^ 2)
    hasSum_zeta_two.summable ?_ ?_
  · intro c
    have h1 := div_ratio c
    have h2 : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h3 := ((h1.pow 2).add (h1.mul h2)).div_const 2
    rw [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m : ℝ) ≠ 0 := by positivity
    unfold tri; field_simp
  · refine Eventually.of_forall fun m c => ?_
    rw [Real.norm_of_nonneg (div_nonneg (tri_nonneg _) (by positivity))]
    exact tri_bound m c

private lemma T_le (m : ℕ) : T m ≤ (Real.pi ^ 2 / 6) * (m : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [T]
  · have hm' : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    rw [← div_le_iff₀ hm', T_tsum, ← tsum_div_const, ← hasSum_zeta_two.tsum_eq]
    exact Summable.tsum_le_tsum (tri_bound m)
      (Summable.of_nonneg_of_le (fun c => div_nonneg (tri_nonneg _) hm'.le) (tri_bound m)
        hasSum_zeta_two.summable) hasSum_zeta_two.summable

private lemma T_nonneg (m : ℕ) : 0 ≤ T m := by unfold T; positivity

private lemma moebius_abs (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
  have := abs_moebius_le_one (n := d)
  exact_mod_cast this

private lemma moebius_sum : ∑' d : ℕ, (moebius d : ℝ) / (d : ℝ) ^ 3 = 1 / zeta3 := by
  set M := ∑' d : ℕ, (moebius d : ℝ) / (d : ℝ) ^ 3 with hM
  have h3 : (1 : ℝ) < (3 : ℂ).re := by norm_num
  have h := LSeries_zeta_mul_Lseries_moebius h3
  rw [LSeries_zeta_eq_riemannZeta h3] at h
  have hL : LSeries (fun n => ((moebius n : ℤ) : ℂ)) 3 = (M : ℂ) := by
    rw [hM, Complex.ofReal_tsum]
    unfold LSeries
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [LSeries.term_of_ne_zero hd.ne']
      push_cast
      congr 1
      exact_mod_cast Complex.cpow_natCast (d : ℂ) 3
  rw [hL] at h
  have hM0 : (M : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one h
  have hz : riemannZeta 3 = ((1 / M : ℝ) : ℂ) := by
    rw [eq_div_of_mul_eq hM0 h]; push_cast; rfl
  unfold zeta3
  rw [hz, Complex.ofReal_re, one_div_one_div]

private lemma zeta3_pos : 0 < zeta3 := by
  have h3 : (1 : ℝ) < (3 : ℂ).re := by norm_num
  have h : riemannZeta 3 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    have := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
    push_cast at this ⊢
    exact this
  unfold zeta3
  rw [h, Complex.ofReal_re]
  have hs : Summable fun n : ℕ => 1 / (n : ℝ) ^ 3 := Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact hs.tsum_pos (fun n => by positivity) 1 (by norm_num)

private lemma S_lim : Tendsto (fun n : ℕ => (a372675 n : ℝ) / (n : ℝ) ^ 4) atTop
    (𝓝 (Real.pi ^ 4 / (144 * zeta3))) := by
  have e : ∀ n : ℕ, (a372675 n : ℝ) / (n : ℝ) ^ 4 =
      ∑' d : ℕ, (moebius d : ℝ) * (d * T (n / d) ^ 2) / (n : ℝ) ^ 4 := fun n => by
    rw [S_formula, tsum_div_const, tsum_eq_sum (s := Icc 1 n)]
    intro d hd
    have : n / d = 0 := by
      rw [mem_Icc] at hd
      rcases Nat.eq_zero_or_pos d with rfl | h
      · simp
      · exact Nat.div_eq_of_lt (by omega)
    rw [this]; simp [T]
  simp only [e]
  have hs : ∑' d : ℕ, (Real.pi ^ 2 / 12) ^ 2 * ((moebius d : ℝ) / (d : ℝ) ^ 3) =
      Real.pi ^ 4 / (144 * zeta3) := by
    rw [tsum_mul_left, moebius_sum]
    have := zeta3_pos.ne'
    field_simp; ring
  rw [← hs]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun d : ℕ => (Real.pi ^ 2 / 6) ^ 2 * (1 / (d : ℝ) ^ 3))
    ((Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _) ?_ ?_
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have h1 := T_lim.comp (Nat.tendsto_div_const_atTop hd.ne')
    have h2 := ((h1.pow 2).mul ((div_ratio d).pow 4)).const_mul ((moebius d : ℝ) * d)
    refine (h2.congr' ?_).trans_eq ?_
    · filter_upwards [eventually_ge_atTop d] with n hn
      have hn' : (n : ℝ) ≠ 0 := by
        have : 0 < n := by omega
        positivity
      have hq : ((n / d : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n / d := Nat.div_pos hn hd
        positivity
      simp only [Function.comp]
      field_simp
    · congr 1; field_simp
  · refine Eventually.of_forall fun n d => ?_
    have hT := T_le (n / d)
    have hT0 := T_nonneg (n / d)
    have hr := div_le_ratio n d
    have hr0 : (0 : ℝ) ≤ ((n / d : ℕ) : ℝ) / n := by positivity
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [T]; positivity
    have hn' : (0 : ℝ) < n := by positivity
    calc ‖(moebius d : ℝ) * (d * T (n / d) ^ 2) / (n : ℝ) ^ 4‖
        = |(moebius d : ℝ)| * (d * T (n / d) ^ 2 / (n : ℝ) ^ 4) := by
          rw [mul_div_assoc, Real.norm_eq_abs, abs_mul]
          congr 1
          exact abs_of_nonneg (by positivity)
      _ ≤ 1 * (d * ((Real.pi ^ 2 / 6) * ((n / d : ℕ) : ℝ) ^ 2) ^ 2 / (n : ℝ) ^ 4) := by
          gcongr; exact moebius_abs d
      _ = (Real.pi ^ 2 / 6) ^ 2 * (d * (((n / d : ℕ) : ℝ) / n) ^ 4) := by
          field_simp
      _ ≤ (Real.pi ^ 2 / 6) ^ 2 * (d * (1 / (d : ℝ)) ^ 4) := by gcongr
      _ = (Real.pi ^ 2 / 6) ^ 2 * (1 / (d : ℝ) ^ 3) := by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp
          · have : (d : ℝ) ≠ 0 := by positivity
            field_simp

/-! ### The diagonal and a single row are small -/

private lemma sigma_le (m n : ℕ) (hm : 0 < m) (h : m ≤ n ^ 2) :
    ((sigma 1 m : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (1 + 2 * Real.log n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h; omega
  have e : ((sigma 1 m : ℕ) : ℝ) = ∑ d ∈ m.divisors, (m : ℝ) * (d : ℝ)⁻¹ := by
    rw [sigma_one_apply, ← Nat.sum_div_divisors m (fun d => d)]
    push_cast
    refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.dvd_of_mem_divisors hd
    have : (d : ℝ) ≠ 0 := by
      have := Nat.pos_of_mem_divisors hd; positivity
    rw [Nat.cast_div hd' this]; rfl
  have hh : ∑ d ∈ m.divisors, (d : ℝ)⁻¹ ≤ 1 + Real.log m := by
    refine le_trans ?_ (harmonic_le_one_add_log m)
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  have hl : Real.log m ≤ 2 * Real.log n := by
    rw [← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast h
  have hl0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hm2 : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h
  rw [e, ← mul_sum]
  calc (m : ℝ) * ∑ d ∈ m.divisors, (d : ℝ)⁻¹ ≤ (n : ℝ) ^ 2 * (1 + Real.log m) := by gcongr
    _ ≤ _ := by gcongr

private lemma small_lim :
    Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) ^ 2 * (1 + 2 * Real.log n)) / (n : ℝ) ^ 4) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h3 := h1.add (h2.const_mul 2)
  rw [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

private lemma small {f : ℕ → ℕ → ℕ} (hf : ∀ n, ∀ k ∈ Icc 1 n, 0 < f n k ∧ f n k ≤ n ^ 2) :
    Tendsto (fun n : ℕ => ((∑ k ∈ Icc 1 n, sigma 1 (f n k) : ℕ) : ℝ) / (n : ℝ) ^ 4) atTop
      (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) small_lim
  gcongr
  push_cast
  refine (sum_le_sum fun k hk => sigma_le _ n (hf n k hk).1 (hf n k hk).2).trans ?_
  simp

private lemma triangle (n : ℕ) :
    2 * ∑ m ∈ Icc 1 n, a m = a372675 n + ∑ k ∈ Icc 1 n, sigma 1 (k * k) := by
  induction n with
  | zero => simp [a372675]
  | succ n ih =>
    have e : a372675 (n + 1) + sigma 1 ((n + 1) * (n + 1)) = a372675 n + 2 * a (n + 1) := by
      unfold a372675 a
      rw [sum_Icc_succ_top (by omega)]
      have : ∀ j ∈ Icc 1 n, ∑ k ∈ Icc 1 (n + 1), sigma 1 (j * k) =
          ∑ k ∈ Icc 1 n, sigma 1 (j * k) + sigma 1 ((n + 1) * j) := by
        intro j _
        rw [sum_Icc_succ_top (by omega), mul_comm j (n + 1)]
      rw [sum_congr rfl this, sum_add_distrib, sum_Icc_succ_top (by omega : 1 ≤ n + 1)
        (fun k => sigma 1 ((n + 1) * k))]
      ring
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega : 1 ≤ n + 1)
      (fun k => sigma 1 (k * k)), mul_add, ih]
    omega

end OMA.P_oeis_a372710_c2

open OMA.S_oeis_a372710_c2 OMA.P_oeis_a372710_c2 Finset ArithmeticFunction Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a372710_c2.main := by
  have hz := zeta3_pos
  have hc : Real.pi ^ 4 / (288 * zeta3) ≠ 0 := by positivity
  have hS2 : Tendsto (fun n : ℕ => (a372675 n : ℝ) / 2 / (n : ℝ) ^ 4) atTop
      (𝓝 (Real.pi ^ 4 / (288 * zeta3))) := by
    have := S_lim.div_const 2
    rw [show Real.pi ^ 4 / (144 * zeta3) / 2 = Real.pi ^ 4 / (288 * zeta3) by
      field_simp; norm_num] at this
    exact this.congr fun n => by ring
  have hP : Tendsto (fun n : ℕ => ((∑ m ∈ Icc 1 n, a m : ℕ) : ℝ) / (n : ℝ) ^ 4) atTop
      (𝓝 (Real.pi ^ 4 / (288 * zeta3))) := by
    have hD := (small (f := fun _ k => k * k) (fun n k hk => by
      have := mem_Icc.mp hk
      exact ⟨Nat.mul_pos this.1 this.1, by rw [pow_two]; exact Nat.mul_le_mul this.2 this.2⟩)).div_const 2
    have := hS2.add hD
    rw [zero_div, add_zero] at this
    refine this.congr fun n => ?_
    have t := congrArg (fun x : ℕ => (x : ℝ)) (triangle n)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at t
    rw [show ((∑ m ∈ Icc 1 n, a m : ℕ) : ℝ) = ((a372675 n : ℝ) +
      ((∑ k ∈ Icc 1 n, sigma 1 (k * k) : ℕ) : ℝ)) / 2 by linarith]
    ring
  have hP0 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 4 ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have key : ∀ f : ℕ → ℝ, Tendsto (fun n : ℕ => f n / (n : ℝ) ^ 4) atTop
      (𝓝 (Real.pi ^ 4 / (288 * zeta3))) →
      Asymptotics.IsEquivalent atTop f fun n : ℕ => Real.pi ^ 4 * (n : ℝ) ^ 4 / (288 * zeta3) := by
    intro f hf
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have := hf.div_const (Real.pi ^ 4 / (288 * zeta3))
    rw [div_self hc] at this
    refine this.congr fun n => ?_
    simp only [Pi.div_apply]
    rw [div_div]
    congr 1; ring
  refine ⟨(key _ hP).trans (key _ hS2).symm, key _ hS2, ?_⟩
  exact small (f := fun n k => n * k) (fun n k hk => by
    have := mem_Icc.mp hk
    exact ⟨Nat.mul_pos (by omega) this.1, by rw [pow_two]; exact Nat.mul_le_mul le_rfl this.2⟩)
