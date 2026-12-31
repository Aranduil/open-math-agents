import OMAStatements.S_mo_453695_c2
import Mathlib

namespace MDA

open Finset OMA.S_mo_453695_c2

/-! ### algebra in a ring with a nilpotent element -/

section Alg
variable {T : Type*} [CommRing T]

theorem negbin_step (s : T) (d N : ℕ) :
    (1 - s) * ∑ c ∈ range N, ((c + d + 1).choose (d + 1) : T) * s ^ c =
      ∑ c ∈ range N, ((c + d).choose d : T) * s ^ c - ((N + d).choose (d + 1) : T) * s ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    have h : ((N + 1 + d).choose (d + 1) : T) = (N + d).choose d + (N + d).choose (d + 1) := by
      rw [show N + 1 + d = (N + d) + 1 by ring, Nat.choose_succ_succ]; push_cast; ring
    rw [show N + d + 1 = N + 1 + d by ring, h]
    ring

theorem negbin {s w : T} {N : ℕ} (hs : s ^ N = 0) (hw : w * (1 - s) = 1) (d : ℕ) :
    ∑ c ∈ range N, ((c + d).choose d : T) * s ^ c = w ^ (d + 1) := by
  induction d with
  | zero =>
    have h := geom_sum_mul_neg s N
    rw [hs, sub_zero] at h
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    calc ∑ c ∈ range N, s ^ c = (∑ c ∈ range N, s ^ c) * (1 - s) * w := by
          rw [mul_assoc, mul_comm (1 - s), hw, mul_one]
      _ = w := by rw [h, one_mul]
  | succ d ih =>
    have h := negbin_step s d N
    rw [hs, mul_zero, sub_zero, ih] at h
    calc ∑ c ∈ range N, ((c + (d + 1)).choose (d + 1) : T) * s ^ c
        = w * ((1 - s) * ∑ c ∈ range N, ((c + d + 1).choose (d + 1) : T) * s ^ c) := by
          rw [← mul_assoc, hw, one_mul]; rfl
      _ = w ^ (d + 1 + 1) := by rw [h]; ring

theorem func_eq {t : T} {N : ℕ} (hN : 1 ≤ N) (m : ℕ → T) (hm : ∀ c, 1 ≤ c → c < N →
      m c = t ^ c * (1 + ∑ d ∈ Ico 1 N, ((c + d).choose d : T) * m d))
    {z w : T} (hs : (t * z) ^ N = 0) (hw : w * (1 - t * z) = 1) :
    ∑ c ∈ Ico 1 N, m c * z ^ c =
      (w - 1) + w * ∑ c ∈ Ico 1 N, m c * w ^ c - ∑ c ∈ Ico 1 N, m c := by
  have h0 : ∀ d, ∑ c ∈ Ico 1 N, ((c + d).choose d : T) * (t * z) ^ c = w ^ (d + 1) - 1 := by
    intro d
    have h := negbin hs hw d
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h
    rw [← h]; simp
  calc ∑ c ∈ Ico 1 N, m c * z ^ c = ∑ c ∈ Ico 1 N, ((t * z) ^ c + ∑ d ∈ Ico 1 N,
          m d * (((c + d).choose d : T) * (t * z) ^ c)) := by
        refine sum_congr rfl fun c hc => ?_
        rw [mem_Ico] at hc
        rw [hm c hc.1 hc.2, mul_pow, mul_add, add_mul, mul_one, mul_sum, sum_mul]
        congr 1
        exact sum_congr rfl fun d _ => by ring
    _ = (w - 1) + ∑ d ∈ Ico 1 N, m d * (w ^ (d + 1) - 1) := by
        rw [sum_add_distrib, sum_comm]
        congr 1
        · have := h0 0
          simpa using this
        · exact sum_congr rfl fun d _ => by rw [← mul_sum, h0]
    _ = _ := by
        simp only [mul_sub, sum_sub_distrib, mul_one, mul_sum]
        rw [← add_sub_assoc]
        congr 2
        exact sum_congr rfl fun d _ => by ring

open Polynomial

/-- The functional equation argument. -/
theorem gf_alg {t q : T} {N : ℕ} (hN : 1 ≤ N) (ht : t ^ N = 0) (hq : q = t * (1 + q) ^ 2)
    (m : ℕ → T) (hm : ∀ c, 1 ≤ c → c < N →
      m c = t ^ c * (1 + ∑ d ∈ Ico 1 N, ((c + d).choose d : T) * m d))
    (u : ℕ → T) (hu : ∀ k, 1 ≤ k → k < N → u k * (1 - q ^ k * (1 + q)) = 1) :
    (∑ d ∈ Ico 1 N, m d) * (1 - ∑ k ∈ Ico 1 N, q ^ (k + 1) * u k) * (1 - q) = q := by
  have hqN : q ^ N = 0 := by rw [hq, mul_pow, ht, zero_mul]
  set a := ∑ d ∈ Ico 1 N, m d with ha
  -- the inverse of `1 - q Y`
  obtain ⟨v, vdef⟩ : ∃ v : T[X], v = ∑ i ∈ range N, (C q * Polynomial.X) ^ i := ⟨_, rfl⟩
  obtain ⟨v₂, v₂def⟩ : ∃ v : T[X], v = ∑ i ∈ range N, (C (q ^ 2) * Polynomial.X) ^ i := ⟨_, rfl⟩
  have hv : v * (1 - C q * Polynomial.X) = 1 := by
    have h := geom_sum_mul_neg (C q * (Polynomial.X : T[X])) N
    rw [mul_pow, ← C_pow, hqN, C_0, zero_mul, sub_zero, ← vdef] at h
    exact h
  have hv₂ : v₂ * (1 - C (q ^ 2) * Polynomial.X) = 1 := by
    have h := geom_sum_mul_neg (C (q ^ 2) * (Polynomial.X : T[X])) N
    rw [mul_pow, ← C_pow, ← pow_mul, mul_comm 2, pow_mul, hqN, zero_pow two_ne_zero, C_0, zero_mul,
      sub_zero, ← v₂def] at h
    exact h
  obtain ⟨z, zdef⟩ : ∃ z : T[X], z = C (1 + q) * (1 - Polynomial.X) * v := ⟨_, rfl⟩
  obtain ⟨w, wdef⟩ : ∃ w : T[X], w = C (1 + q) * (1 - C q * Polynomial.X) * v₂ := ⟨_, rfl⟩
  obtain ⟨E, Edef⟩ : ∃ E : T[X] → T[X], E = fun x => ∑ c ∈ Ico 1 N, C (m c) * x ^ c := ⟨_, rfl⟩
  have hs : (C t * z) ^ N = 0 := by rw [mul_pow, ← C_pow, ht, C_0, zero_mul]
  have hq' : (C q : T[X]) = C t * C (1 + q) ^ 2 := by
    rw [← C_pow, ← C_mul, ← hq]
  have hw : w * (1 - C t * z) = 1 := by
    have e : w * (1 - C t * z) = v₂ * (C (1 + q) * (1 - C q * Polynomial.X)
        - (C t * C (1 + q) ^ 2) * (1 - Polynomial.X) * (v * (1 - C q * Polynomial.X))) := by
      rw [wdef, zdef]; ring
    rw [e, ← hq', hv]
    refine Eq.trans ?_ hv₂
    simp only [C_add, C_1, C_pow]; ring
  -- functional equation for `E`
  have hE : E z = (w - 1) + w * E w - C a := by
    have h := func_eq hN (t := C t) (fun c => C (m c)) (fun c h1 h2 => by
      rw [hm c h1 h2, C_mul, C_add, map_sum, C_pow, C_1]
      simp only [C_mul, map_natCast]) hs hw
    rw [Edef, ha, map_sum]
    exact h
  -- the substitution `Y ↦ q Y`
  obtain ⟨σ, σdef⟩ : ∃ σ : T[X] →+* T[X], σ = Polynomial.compRingHom (C q * Polynomial.X) := ⟨_, rfl⟩
  have σC : ∀ x, σ (C x) = C x := fun x => by simp [σdef]
  have σX : σ Polynomial.X = C q * Polynomial.X := by simp [σdef]
  have σv : σ v = v₂ := by
    simp only [vdef, v₂def, map_sum, map_pow, map_mul, σC, σX, C_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← pow_two]
  have σz : σ z = w := by
    simp only [zdef, wdef, map_mul, map_sub, map_one, σC, σX, σv]
  have σE : σ (E z) = E w := by
    simp only [Edef, map_sum, map_mul, map_pow, σC, σz]
  obtain ⟨H, Hdef⟩ : ∃ H : T[X], H = v * E z + v := ⟨_, rfl⟩
  have hH : H = C (1 + q) * σ H - C a * v := by
    have e1 : v * w = C (1 + q) * v₂ := by
      have : v * w = C (1 + q) * v₂ * (v * (1 - C q * Polynomial.X)) := by rw [wdef]; ring
      rw [this, hv, mul_one]
    have e2 : σ H = v₂ * E w + v₂ := by simp only [Hdef, map_add, map_mul, σv, σE]
    rw [e2]
    calc H = v * w + (v * w) * E w - C a * v := by rw [Hdef, hE]; ring
      _ = _ := by rw [e1]; ring
  -- coefficients
  have cσ : ∀ (p : T[X]) k, (σ p).coeff k = q ^ k * p.coeff k := by
    intro p k
    have : σ p = p.comp (C q * Polynomial.X) := by rw [σdef]; rfl
    rw [this, comp_C_mul_X_coeff, mul_comm]
  have cv : ∀ k, k < N → v.coeff k = q ^ k := by
    intro k hk
    simp only [vdef, mul_pow, ← C_pow, finsetSum_coeff, coeff_C_mul_X_pow]
    simp [hk]
  have ch : ∀ k, k < N → H.coeff k * (1 - q ^ k * (1 + q)) = - (a * q ^ k) := by
    intro k hk
    have h := congrArg (fun p => coeff p k) hH
    simp only [coeff_sub, coeff_C_mul, cσ, cv k hk] at h
    linear_combination h
  have dv : v.natDegree < N := by
    rw [vdef]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := N - 1) _ _ fun i hi => ?_) (by omega)
    rw [mem_range] at hi
    rw [mul_pow, ← C_pow]
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  -- coefficients of high degree
  have ch' : ∀ k, N ≤ k → H.coeff k = 0 := by
    intro k hk
    have h := congrArg (fun p => coeff p k) hH
    have hqk : q ^ k = 0 := by rw [← Nat.sub_add_cancel hk, pow_add, hqN, mul_zero]
    simp only [coeff_sub, coeff_C_mul, cσ, hqk, coeff_eq_zero_of_natDegree_lt (dv.trans_le hk)] at h
    simpa using h
  have ev : H.eval 1 = ∑ k ∈ range N, H.coeff k := by
    rw [eval_eq_sum_range' (n := max N (H.natDegree + 1)) (by omega)]
    symm
    simp only [one_pow, mul_one]
    apply sum_subset (range_subset_range.2 (le_max_left _ _))
    intro k _ hk
    exact ch' k (by simpa using hk)
  have ev1 : H.eval 1 * (1 - q) = 1 := by
    have z1 : z.eval 1 = 0 := by simp [zdef]
    have E1 : (E z).eval 1 = 0 := by
      simp only [Edef, eval_finsetSum, eval_mul, eval_pow, z1]
      refine sum_eq_zero fun c hc => ?_
      rw [mem_Ico] at hc
      rw [zero_pow (by omega), mul_zero]
    have hv1 := congrArg (Polynomial.eval 1) hv
    simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_one] at hv1
    simp only [Hdef, eval_add, eval_mul, E1, mul_zero, zero_add]
    exact hv1
  have key : q * H.eval 1 = a * (1 - ∑ k ∈ Ico 1 N, q ^ (k + 1) * u k) := by
    rw [ev, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), mul_add, mul_sum, mul_sub, mul_sum,
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · have := ch 0 (by omega)
      linear_combination -this
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      have h1 := ch k hk.2
      have h2 := hu k hk.1 hk.2
      linear_combination q * u k * h1 - q * H.coeff k * h2
  calc a * (1 - ∑ k ∈ Ico 1 N, q ^ (k + 1) * u k) * (1 - q) = q * (H.eval 1 * (1 - q)) := by
        rw [← key]; ring
    _ = q := by rw [ev1, mul_one]

end Alg

end MDA

namespace MDA

section Series

open PowerSeries OMA.S_mo_453695_c2
open Finset (range Icc Ico sum_congr mem_Ico mem_range mem_Icc)

theorem L_self (s n : ℕ) : L s n n = 1 := by rw [L]; simp

theorem L_lt (s : ℕ) {n j : ℕ} (h : j < n) :
    L s n j = ∑ p ∈ range (n - j), (j + p + s).choose (p + 1) * L s (n - j - 1) p := by
  rw [L, if_neg h.ne', if_pos h]
  exact Fin.sum_univ_eq_sum_range (fun p => (j + p + s).choose (p + 1) * L s (n - j - 1) p) (n - j)

theorem one_add_Q : 1 + Q = PowerSeries.map (Nat.castRingHom ℚ) catalanSeries := by
  ext n
  rcases n with _ | n
  · simp [Q, catalanSeries]
  · simp [Q, catalanSeries, coeff_one]

theorem Q_eq : Q = X * (1 + Q) ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, ← one_add_Q] at h
  linear_combination -h

theorem coeff_one_add_Q (n : ℕ) : coeff n (1 + Q) = (catalan n : ℚ) := by
  rw [one_add_Q]; simp [catalanSeries]

/-- congruence modulo `X ^ N` -/
noncomputable abbrev Tr (N : ℕ) := ℚ⟦X⟧ ⧸ Ideal.span {(X : ℚ⟦X⟧) ^ N}

noncomputable abbrev pr (N : ℕ) : ℚ⟦X⟧ →+* Tr N := Ideal.Quotient.mk _

theorem pr_eq {N : ℕ} {f g : ℚ⟦X⟧} : pr N f = pr N g ↔ ∀ n < N, coeff n f = coeff n g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

theorem pr_X (N : ℕ) : pr N X ^ N = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem L1_coeff (n : ℕ) : ∀ j, (L 1 (n + j) j : ℚ) = coeff n ((1 + Q) ^ (j + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j
    have hw : (1 + Q) * (1 - X * (1 + Q)) = 1 := by linear_combination Q_eq
    have h := negbin (T := Tr (n + 1)) (s := pr (n + 1) (X * (1 + Q))) (w := pr (n + 1) (1 + Q))
      (N := n + 1) (by rw [map_mul, mul_pow, pr_X, zero_mul])
      (by rw [← map_one (pr (n + 1)), ← map_sub, ← map_mul, hw]) j
    have h2 : pr (n + 1) (∑ c ∈ range (n + 1), PowerSeries.C ((c + j).choose j : ℚ) *
        (X * (1 + Q)) ^ c) = pr (n + 1) ((1 + Q) ^ (j + 1)) := by
      rw [map_pow, ← h, map_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [map_mul, map_pow, map_natCast, map_natCast]
    rw [← pr_eq.1 h2 n (by omega), map_sum, Finset.sum_range_succ']
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [L_self]
    · rw [L_lt 1 (by omega : j < n + j), show n + j - j = n by omega]
      simp only [pow_zero, mul_one, coeff_C, hn.ne', if_false, add_zero]
      push_cast
      refine sum_congr rfl fun p hp => ?_
      rw [mem_range] at hp
      rw [coeff_C_mul, mul_pow, coeff_X_pow_mul', if_pos (by omega), ← ih (n - (p + 1)) (by omega) p,
        show n - (p + 1) + p = n - 1 by omega, show p + 1 + j = j + p + 1 by ring,
        Nat.choose_symm_of_eq_add (by omega : j + p + 1 = j + (p + 1))]

theorem L1_sum {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n).choose n : ℚ) / (n + 1) = ∑ j ∈ range n, (L 1 (n - 1) j : ℚ) := by
  have h := L1_coeff n 0
  rw [add_zero, zero_add, pow_one, coeff_one_add_Q, L_lt 1 (by omega : 0 < n)] at h
  have h2 : ((n + 1 : ℕ) : ℚ) * catalan n = (2 * n).choose n := by
    rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom]; push_cast; ring
  rw [← h2, ← h]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]
  symm
  refine sum_congr (by simp) fun p _ => ?_
  simp

/-- the generating function of the column `c` of the second triangle -/
noncomputable def M (c : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if 1 ≤ c ∧ c ≤ n then (L 2 (n - 1) (c - 1) : ℚ) else 0

theorem M_rec {N c : ℕ} (hc : 1 ≤ c) : pr N (M c) =
    pr N (X ^ c * (1 + ∑ d ∈ Ico 1 N, PowerSeries.C ((c + d).choose d : ℚ) * M d)) := by
  rw [pr_eq]
  intro n hn
  rw [coeff_X_pow_mul']
  by_cases hcn : c ≤ n
  · rw [if_pos hcn, map_add, map_sum]
    simp only [coeff_C_mul, M, coeff_mk, hc, hcn, true_and, if_true]
    rcases hcn.eq_or_lt with rfl | h
    · rw [L_self, Finset.sum_eq_zero]
      · simp
      · intro d hd
        rw [mem_Ico] at hd
        rw [if_neg (by omega), mul_zero]
    · rw [L_lt 2 (by omega : c - 1 < n - 1), coeff_one, if_neg (by omega), zero_add,
        show n - 1 - (c - 1) = n - c by omega]
      have hsub : Ico 1 (n - c + 1) ⊆ Ico 1 N := Finset.Ico_subset_Ico_right (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_Ico_eq_sum_range]
        push_cast
        refine sum_congr rfl fun p hp => ?_
        rw [mem_range] at hp
        rw [if_pos (by omega), show c - 1 + p + 2 = c + (1 + p) by omega,
          show 1 + p - 1 = p by omega, add_comm p 1]
      · intro d hd hd'
        rw [mem_Ico] at hd hd'
        rw [if_neg (by omega), mul_zero]
  · rw [if_neg hcn]
    simp [M, hcn]

theorem X_dvd_Q : (X : ℚ⟦X⟧) ∣ Q := ⟨(1 + Q) ^ 2, Q_eq⟩

theorem const_Q : constantCoeff Q = 0 := by simp [Q]

theorem const_den {k : ℕ} (hk : 1 ≤ k) : constantCoeff (1 - Q ^ k * (1 + Q)) ≠ 0 := by
  have : (0 : ℚ) ^ k = 0 := zero_pow (by omega)
  simp [const_Q, this]

theorem S_pr (N : ℕ) : pr N S = pr N (∑ k ∈ Ico 1 N, Q ^ (k + 1) * (1 - Q ^ k * (1 + Q))⁻¹) := by
  rw [pr_eq]
  intro n hn
  rw [S, coeff_mk, map_sum]
  apply Finset.sum_subset
  · intro k hk; rw [mem_Icc] at hk; rw [mem_Ico]; omega
  · intro k hk hk'
    rw [mem_Ico] at hk; rw [mem_Icc] at hk'
    have : (X : ℚ⟦X⟧) ^ (k + 1) ∣ Q ^ (k + 1) * (1 - Q ^ k * (1 + Q))⁻¹ :=
      (pow_dvd_pow_of_dvd X_dvd_Q _).mul_right _
    exact X_pow_dvd_iff.1 this n (by omega)

theorem const_S : constantCoeff S = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, S, coeff_mk]; simp

/-- the closed form, for the row sums of the second triangle -/
theorem closed_form (a : ℕ → ℕ) (ha0 : a 0 = 0)
    (ha : ∀ n, 1 ≤ n → a n = ∑ j ∈ range n, L 2 (n - 1) j) :
    (PowerSeries.mk fun n => (a n : ℚ)) = Q * ((1 - Q) * (1 - S))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [const_Q, const_S])]
  have main : ∀ N, 1 ≤ N → pr N ((PowerSeries.mk fun n => (a n : ℚ)) * ((1 - Q) * (1 - S))) =
      pr N Q := by
    intro N hN
    have hA : pr N (PowerSeries.mk fun n => (a n : ℚ)) = pr N (∑ d ∈ Ico 1 N, M d) := by
      rw [pr_eq]
      intro n hn
      rw [coeff_mk, map_sum]
      simp only [M, coeff_mk]
      rcases Nat.eq_zero_or_pos n with rfl | h
      · rw [ha0, Finset.sum_eq_zero]
        · simp
        · intro d hd
          rw [mem_Ico] at hd
          rw [if_neg (by omega)]
      · rw [ha n h]
        have hsub : Ico 1 (n + 1) ⊆ Ico 1 N := Finset.Ico_subset_Ico_right (by omega)
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_Ico_eq_sum_range]
          push_cast
          refine sum_congr rfl fun p hp => ?_
          rw [mem_range] at hp
          rw [if_pos (by omega), show 1 + p - 1 = p by omega]
        · intro d hd hd'
          rw [mem_Ico] at hd hd'
          rw [if_neg (by omega)]
    have h := gf_alg (T := Tr N) (t := pr N X) (q := pr N Q) hN (pr_X N)
      (by conv_lhs => rw [Q_eq]
          simp only [map_mul, map_pow, map_add, map_one])
      (fun d => pr N (M d))
      (fun c h1 _ => by
        rw [M_rec h1]
        simp only [map_mul, map_pow, map_add, map_one, map_sum, map_natCast])
      (fun k => pr N ((1 - Q ^ k * (1 + Q))⁻¹))
      (fun k h1 _ => by
        have := PowerSeries.inv_mul_cancel _ (const_den h1)
        have h := congrArg (pr N) this
        simpa only [map_mul, map_pow, map_add, map_one, map_sub] using h)
    rw [map_mul, hA, map_mul, map_sub _ 1 S, S_pr]
    simp only [map_mul, map_pow, map_add, map_one, map_sum, map_sub] at h ⊢
    linear_combination h
  ext n
  exact pr_eq.1 (main (n + 1) (by omega)) n (by omega)

theorem sqrt_form : (1 - 2 * X - 2 * X * Q) ^ 2 = 1 - 4 * X := by
  linear_combination (-4 * X : ℚ⟦X⟧) * Q_eq

end Series

end MDA

namespace MDA

section Words

open Finset OMA.S_mo_453695_c2

/-! ### the order of the dimers in two adjacent columns -/

def g (i j : ℕ) : Option Bool := if j = i then some false else if j = i + 1 then some true else none

/-- the interleaving of the columns `i` (`false`) and `i + 1` (`true`) -/
def proj (w : List ℕ) (i : ℕ) : List Bool := w.filterMap (g i)

theorem prefix_nil {b : Bool} {u xs ys : List Bool} (h : b :: u = xs ++ ys)
    (hb : ∀ c ∈ xs, c ≠ b) : xs = [] := by
  rcases xs with _ | ⟨c, xs⟩
  · rfl
  · rw [List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (hb c List.mem_cons_self)

/-- the first letter of a word can be moved to the front of any equivalent word -/
theorem split_word {j : ℕ} {u w' : List ℕ} (h : proj (j :: u) = proj w') :
    ∃ x y, w' = x ++ j :: y ∧ (∀ a ∈ x, ¬ (a ≤ j + 1 ∧ j ≤ a + 1)) ∧ proj u = proj (x ++ y) := by
  have hj : j ∈ w' := by
    by_contra hj
    have h1 := congrFun h j
    have : false ∈ proj w' j := by rw [← h1]; simp [proj, g]
    rw [proj, List.mem_filterMap] at this
    obtain ⟨a, ha, h2⟩ := this
    rw [g] at h2
    split_ifs at h2 with h3 h4
    · exact hj (h3 ▸ ha)
    · simp at h2
  obtain ⟨x, y, rfl, hx⟩ := List.eq_append_cons_of_mem hj
  have hfar : ∀ a ∈ x, ¬ (a ≤ j + 1 ∧ j ≤ a + 1) := by
    intro a ha hn
    have haj : a ≠ j := fun e => hx (e ▸ ha)
    rcases (by omega : a = j + 1 ∨ a + 1 = j) with e | e
    · have h1 := congrFun h j
      have h2 : false :: u.filterMap (g j) = x.filterMap (g j) ++ (j :: y).filterMap (g j) := by
        rw [← List.filterMap_append]; simpa [proj, g] using h1
      have h3 := prefix_nil h2 (by
        intro c hc
        rw [List.mem_filterMap] at hc
        obtain ⟨d, hd, hc⟩ := hc
        have hdj : d ≠ j := fun e => hx (e ▸ hd)
        rintro rfl
        simp [g, hdj] at hc)
      rw [List.filterMap_eq_nil_iff] at h3
      have := h3 a ha
      simp [g, e] at this
    · subst e
      have h1 := congrFun h a
      have h2 : true :: u.filterMap (g a) =
          x.filterMap (g a) ++ ((a + 1) :: y).filterMap (g a) := by
        rw [← List.filterMap_append]; simpa [proj, g] using h1
      have h3 := prefix_nil h2 (by
        intro c hc
        rw [List.mem_filterMap] at hc
        obtain ⟨d, hd, hc⟩ := hc
        have hdj : d ≠ a + 1 := fun e => hx (e ▸ hd)
        rintro rfl
        simp only [g, hdj, if_false] at hc
        split_ifs at hc <;> simp at hc)
      rw [List.filterMap_eq_nil_iff] at h3
      have := h3 a ha
      simp [g] at this
  have hp' : ∀ i, proj (x ++ j :: y) i = proj (j :: (x ++ y)) i := by
    intro i
    simp only [proj, List.filterMap_append, List.filterMap_cons]
    cases h2 : g i j with
    | none => rfl
    | some b =>
      have : x.filterMap (g i) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro a ha
        have := hfar a ha
        simp only [g] at h2 ⊢
        split_ifs at h2 ⊢ <;> first | rfl | (exfalso; omega)
      simp [this]
  refine ⟨x, y, rfl, hfar, ?_⟩
  funext i
  have h1 := (congrFun h i).trans (hp' i)
  simp only [proj, List.filterMap_cons] at h1
  cases h2 : g i j <;> simpa [h2, proj] using h1

/-! ### removing the first column -/

def tail (w : List ℕ) : List ℕ := w.filterMap (fun j => if j = 0 then none else some (j - 1))

theorem proj_tail (w : List ℕ) (i : ℕ) : proj (tail w) i = proj w (i + 1) := by
  rw [proj, tail, List.filterMap_filterMap, proj]
  congr 1
  funext j
  rcases j with _ | j
  · simp [g]
  · simp [g]

theorem mem_tail {w : List ℕ} {i : ℕ} : i ∈ tail w ↔ i + 1 ∈ w := by
  rw [tail, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with h0
    rw [Option.some.injEq] at h
    rwa [show i + 1 = a by omega]
  · intro h
    exact ⟨i + 1, h, by simp⟩

theorem length_tail (w : List ℕ) : (tail w).length + w.count 0 = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [tail] at ih
    rw [tail, List.filterMap_cons, List.count_cons]
    rcases j with _ | j
    · simp; omega
    · simp; omega

theorem count_proj_false (w : List ℕ) : (proj w 0).count false = w.count 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [proj] at ih
    rw [proj, List.filterMap_cons, List.count_cons]
    rcases j with _ | _ | j <;> simp [g, ih]

theorem count_proj_true (w : List ℕ) : (proj w 0).count true = (tail w).count 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [proj, tail] at ih
    rw [proj, tail, List.filterMap_cons, List.filterMap_cons]
    rcases j with _ | _ | j <;> simp [g, ih]

theorem tail_map (w : List ℕ) : tail (w.map (· + 1)) = w := by
  rw [tail, List.filterMap_map]
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.filterMap_cons]; simp [ih]

theorem proj_map (w : List ℕ) (h : 0 ∉ w) : proj (w.map (· + 1)) 0 = [] := by
  rw [proj, List.filterMap_eq_nil_iff]
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have : b ≠ 0 := fun e => h (e ▸ hb)
  simp [g, this]

/-- any word in two letters extends a word on the columns `≥ 1` -/
theorem merge : ∀ (p : List Bool) (w' : List ℕ), p.count true = w'.count 0 →
    ∃ w, proj w 0 = p ∧ tail w = w' := by
  intro p
  induction p with
  | nil =>
    intro w' h
    exact ⟨w'.map (· + 1), proj_map _ (List.count_eq_zero.1 h.symm), tail_map _⟩
  | cons b p ih =>
    intro w' h
    cases b with
    | false =>
      obtain ⟨w, h1, h2⟩ := ih w' (by simpa using h)
      refine ⟨0 :: w, ?_, ?_⟩
      · rw [proj, List.filterMap_cons]; simpa [g, proj] using h1
      · rw [tail, List.filterMap_cons]; simpa [tail] using h2
    | true =>
      have h0 : 0 ∈ w' := by
        rw [← List.count_pos_iff, ← h]; simp
      obtain ⟨x, y, rfl, hx⟩ := List.eq_append_cons_of_mem h0
      obtain ⟨w, h1, h2⟩ := ih y (by
        simp [List.count_append, List.count_eq_zero.2 hx] at h; exact h)
      refine ⟨x.map (· + 1) ++ 1 :: w, ?_, ?_⟩
      · have := proj_map x hx
        rw [proj] at this h1
        rw [proj, List.filterMap_append, this, List.filterMap_cons]; simpa [g] using h1
      · have := tail_map x
        rw [tail] at this h2
        rw [tail, List.filterMap_append, this, List.filterMap_cons]; simpa using h2

/-- the two-letter words with given numbers of letters -/
theorem exists_words (n : ℕ) : ∀ c d, c + d = n → ∃ F : Finset (List Bool),
    (∀ p, p ∈ F ↔ p.count false = c ∧ p.count true = d) ∧ F.card = (c + d).choose d := by
  have len : ∀ p : List Bool, p.count false + p.count true = p.length := by
    intro p
    induction p with
    | nil => rfl
    | cons b p ih => cases b <;> simp <;> omega
  induction n with
  | zero =>
    intro c d h
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ d = 0 := by omega
    refine ⟨{[]}, fun p => ?_, by simp⟩
    rw [mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩
      have := len p
      exact List.length_eq_zero_iff.1 (by omega)
  | succ n ih =>
    intro c d h
    have hF : ∃ F : Finset (List Bool), (∀ p, p ∈ F ↔ p.count false + 1 = c ∧ p.count true = d) ∧
        F.card = if c = 0 then 0 else (c - 1 + d).choose d := by
      rcases c with _ | c
      · exact ⟨∅, fun p => by simp, by simp⟩
      · obtain ⟨F, h1, h2⟩ := ih c d (by omega)
        exact ⟨F, fun p => by rw [h1]; simp, by simpa using h2⟩
    have hG : ∃ F : Finset (List Bool), (∀ p, p ∈ F ↔ p.count false = c ∧ p.count true + 1 = d) ∧
        F.card = if d = 0 then 0 else (c + (d - 1)).choose (d - 1) := by
      rcases d with _ | d
      · exact ⟨∅, fun p => by simp, by simp⟩
      · obtain ⟨F, h1, h2⟩ := ih c d (by omega)
        exact ⟨F, fun p => by rw [h1]; simp, by simpa using h2⟩
    obtain ⟨F, hF1, hF2⟩ := hF
    obtain ⟨G, hG1, hG2⟩ := hG
    refine ⟨F.image (List.cons false) ∪ G.image (List.cons true), fun p => ?_, ?_⟩
    · rw [mem_union, mem_image, mem_image]
      rcases p with _ | ⟨b, p⟩
      · simp; omega
      · cases b <;> simp [hF1, hG1]
    · rw [card_union_of_disjoint, card_image_of_injective _ (List.cons_injective),
        card_image_of_injective _ (List.cons_injective), hF2, hG2]
      · rcases c with _ | c
        · rcases d with _ | d
          · omega
          · simp
        · rcases d with _ | d
          · simp
          · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
            rw [show c + 1 + (d + 1) = (c + (d + 1)) + 1 by ring, Nat.choose_succ_succ,
              show c + 1 + d = c + (d + 1) by ring]
            simp only [Nat.succ_eq_add_one]
            ring
      · rw [disjoint_left]
        intro p h1 h2
        rw [mem_image] at h1 h2
        obtain ⟨a, _, rfl⟩ := h1
        obtain ⟨b, _, h2⟩ := h2
        simp at h2

/-- the words of connected heaps with `n` dimers, `c` of them in the column `0` -/
def Wd (n c : ℕ) : Set (List ℕ) :=
  {w | w.length = n ∧ w.count 0 = c ∧ ∀ i, i + 1 ∈ w → i ∈ w}

theorem Wd_zero {n : ℕ} {w : List ℕ} : w ∈ Wd n 0 ↔ n = 0 ∧ w = [] := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h0 : 0 ∉ w := List.count_eq_zero.1 h2
    have : ∀ i, i ∉ w := fun i => by
      induction i with
      | zero => exact h0
      | succ i ih => exact fun h => ih (h3 i h)
    have hw := List.eq_nil_iff_forall_not_mem.2 this
    subst hw
    exact ⟨h1.symm, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, by simp⟩

/-- put a list in front of a sequence of lists -/
def pcons (x : List Bool × (ℕ → List Bool)) : ℕ → List Bool
  | 0 => x.1
  | i + 1 => x.2 i

theorem pcons_inj : Function.Injective pcons := by
  rintro ⟨p, P⟩ ⟨q, R⟩ h
  exact Prod.ext (congrFun h 0) (funext fun i => congrFun h (i + 1))

theorem Wd_rec {n c : ℕ} (hc : 1 ≤ c) (P : ℕ → List Bool) :
    P ∈ proj '' Wd n c ↔ c ≤ n ∧ ∃ d ∈ range (n - c + 1), ∃ p P', p.count false = c ∧
      p.count true = d ∧ P' ∈ proj '' Wd (n - c) d ∧ pcons (p, P') = P := by
  constructor
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    have hl := length_tail w
    refine ⟨by omega, (tail w).count 0, ?_, proj w 0, proj (tail w), ?_, ?_,
      ⟨tail w, ⟨by omega, rfl, ?_⟩, rfl⟩, ?_⟩
    · have : (tail w).count 0 ≤ (tail w).length := List.count_le_length
      rw [mem_range]; omega
    · rw [count_proj_false, h2]
    · exact count_proj_true w
    · intro i hi
      rw [mem_tail] at hi ⊢
      exact h3 _ hi
    · funext i
      rcases i with _ | i
      · rfl
      · exact proj_tail w i
  · rintro ⟨hn, d, _, p, P', h1, h2, ⟨w', ⟨h3, h4, h5⟩, rfl⟩, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := merge p w' (by rw [h2, h4])
    have hl := length_tail w
    have hc0 : w.count 0 = c := by rw [← count_proj_false, hw1, h1]
    refine ⟨w, ⟨by rw [← hl, hw2, h3, hc0]; omega, hc0, ?_⟩, ?_⟩
    · intro i hi
      rcases i with _ | i
      · exact List.count_pos_iff.1 (by omega)
      · rw [← mem_tail, hw2] at hi ⊢
        exact h5 i hi
    · funext i
      rcases i with _ | i
      · exact hw1
      · rw [← proj_tail, hw2]; rfl

/-- the number of connected heaps with `n` dimers, `c` of them in the column `0` -/
def cnt (n c : ℕ) : ℕ :=
  if c = 0 then (if n = 0 then 1 else 0) else if c ≤ n then L 2 (n - 1) (c - 1) else 0

theorem cnt_rec {n c : ℕ} (hc : 1 ≤ c) (hn : c ≤ n) :
    cnt n c = ∑ d ∈ range (n - c + 1), (c + d).choose d * cnt (n - c) d := by
  rw [cnt, if_neg (by omega), if_pos hn, sum_range_succ']
  rcases hn.eq_or_lt with rfl | h
  · simp [L_self, cnt]
  · rw [L_lt 2 (by omega : c - 1 < n - 1), show n - 1 - (c - 1) = n - c by omega]
    have : cnt (n - c) 0 = 0 := by rw [cnt, if_pos rfl, if_neg (by omega)]
    rw [this, mul_zero, add_zero]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    rw [cnt, if_neg (by omega), if_pos (by omega), show c - 1 + p + 2 = c + (p + 1) by omega]
    rfl

theorem exists_cnt (n : ℕ) : ∀ c, ∃ F : Finset (ℕ → List Bool),
    (F : Set (ℕ → List Bool)) = proj '' Wd n c ∧ F.card = cnt n c := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · by_cases hn : n = 0
      · refine ⟨{proj []}, ?_, by simp [cnt, hn]⟩
        ext P
        rw [coe_singleton, Set.mem_singleton_iff, Set.mem_image]
        constructor
        · rintro rfl; exact ⟨[], Wd_zero.2 ⟨hn, rfl⟩, rfl⟩
        · rintro ⟨w, hw, rfl⟩; rw [(Wd_zero.1 hw).2]
      · refine ⟨∅, ?_, by simp [cnt, hn]⟩
        ext P
        rw [coe_empty, Set.mem_image]
        constructor
        · intro h; exact h.elim
        · rintro ⟨w, hw, rfl⟩; exact hn (Wd_zero.1 hw).1
    · by_cases hn : c ≤ n
      · choose F hF1 hF2 using ih (n - c) (by omega)
        choose B hB1 hB2 using fun d => exists_words (c + d) c d rfl
        refine ⟨(range (n - c + 1)).biUnion fun d => (B d ×ˢ F d).image pcons, ?_, ?_⟩
        · ext P
          rw [Wd_rec hc]
          simp only [coe_biUnion, coe_image, Set.mem_iUnion, Set.mem_image, mem_coe, mem_product,
            hB1, ← hF1, Prod.exists, hn, true_and]
          constructor
          · rintro ⟨d, hd, p, P', ⟨⟨h1, h2⟩, h3⟩, h4⟩
            exact ⟨d, hd, p, P', h1, h2, h3, h4⟩
          · rintro ⟨d, hd, p, P', h1, h2, h3, h4⟩
            exact ⟨d, hd, p, P', ⟨⟨h1, h2⟩, h3⟩, h4⟩
        · rw [card_biUnion, cnt_rec hc hn]
          · refine sum_congr rfl fun d _ => ?_
            rw [card_image_of_injective _ pcons_inj, card_product, hB2, hF2]
          · intro d _ d' _ hne
            rw [Function.onFun, disjoint_left]
            intro P h1 h2
            rw [mem_image] at h1 h2
            obtain ⟨⟨p, P'⟩, h1, rfl⟩ := h1
            obtain ⟨x, h2, h3⟩ := h2
            have := pcons_inj h3
            subst this
            rw [mem_product, hB1] at h1 h2
            exact hne (h1.1.2.symm.trans h2.1.2)
      · refine ⟨∅, ?_, by rw [cnt, if_neg (by omega), if_neg hn]; rfl⟩
        ext P
        rw [Wd_rec hc]
        simp [hn]

end Words

end MDA

namespace MDA

section Animals

open Finset OMA.S_mo_453695_c2

theorem _root_.OMA.S_mo_453695_c2.Up.le {c d : ℤ × ℤ} (h : Up c d) : c.2 < d.2 ∧ |d.1 - c.1| ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> simp

theorem _root_.OMA.S_mo_453695_c2.IsDirected.low {s : ℤ × ℤ} {D : Finset (ℤ × ℤ)} (h : IsDirected s D) {c : ℤ × ℤ}
    (hc : c ∈ D) : s.2 ≤ c.2 := by
  have := h.2.2 c hc
  clear hc
  induction this with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1.le.1.le

theorem _root_.OMA.S_mo_453695_c2.IsDirected.pred {s : ℤ × ℤ} {D : Finset (ℤ × ℤ)} (h : IsDirected s D) {c : ℤ × ℤ}
    (hc : c ∈ D) (hs : c ≠ s) : ∃ d ∈ D, Up d c := by
  rcases Relation.ReflTransGen.cases_tail (h.2.2 c hc) with e | ⟨d, h1, h2⟩
  · exact absurd e hs
  · refine ⟨d, ?_, h2.1⟩
    rcases Relation.ReflTransGen.cases_tail h1 with e | ⟨e, _, h3⟩
    · rw [e]; exact h.1
    · exact h3.2

theorem _root_.OMA.S_mo_453695_c2.MultiDirected.even {A : Finset (ℤ × ℤ)} (h : MultiDirected A) :
    ∀ c ∈ A, Even (c.1 + c.2) := by
  induction h with
  | directed hD => exact hD.2.1
  | push _ hD _ _ _ ih =>
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · exact ih c hc
    · exact hD.2.1 c hc

variable {ι : Type*} (x : ι → ℤ)

/-- the cell of the piece `i` for the height function `y` -/
def cell (y : ι → ℤ) (i : ι) : ℤ × ℤ := (x i, y i)

theorem gap {a b : ℤ × ℤ} (ha : Even (a.1 + a.2)) (hb : Even (b.1 + b.2)) (_hn : |a.1 - b.1| ≤ 1)
    (h : b.2 < a.2) {c : ℤ × ℤ} (hc : c.1 = a.1) (hu : Up b c) : c.2 ≤ a.2 := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  rcases hu with rfl | rfl | rfl <;> simp only at hc ⊢ <;> omega

/-- the height function of a pyramid is determined by the order of overlapping pieces -/
theorem rigid {y y' : ι → ℤ} {J : Finset ι} {s : ι}
    (hc : ∀ i ∈ J, ∀ j ∈ J, |x i - x j| ≤ 1 → (y i < y j ↔ y' i < y' j))
    (he : ∀ j ∈ J, Even (x j + y j)) (he' : ∀ j ∈ J, Even (x j + y' j))
    (hl : ∀ j ∈ J, y s ≤ y j)
    (hp : ∀ j ∈ J, j ≠ s → ∃ d ∈ J, Up (cell x y d) (cell x y j))
    (hp' : ∀ j ∈ J, j ≠ s → ∃ d ∈ J, Up (cell x y' d) (cell x y' j)) :
    ∀ n : ℕ, ∀ j ∈ J, y j - y s = n → y' j = y j + (y' s - y s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hn
    by_cases hjs : j = s
    · subst hjs; ring
    obtain ⟨d, hd, h1⟩ := hp j hj hjs
    obtain ⟨e, he1, h2⟩ := hp' j hj hjs
    have l1 := h1.le
    have l2 := h2.le
    simp only [cell] at l1 l2
    have hdj : |x d - x j| ≤ 1 := by rw [abs_sub_comm]; exact l1.2
    have hej : |x e - x j| ≤ 1 := by rw [abs_sub_comm]; exact l2.2
    have l1' := (hc d hd j hj hdj).1 l1.1
    have l2' := (hc e he1 j hj hej).2 l2.1
    have i1 := ih (y d - y s).toNat (by have := hl d hd; omega) d hd (by have := hl d hd; omega)
    have i2 := ih (y e - y s).toNat (by have := hl e he1; omega) e he1
      (by have := hl e he1; omega)
    have g1 : y j + (y' s - y s) ≤ y' j := by
      have := gap (a := cell x y' j) (b := cell x y' d) (c := (x j, y j + (y' s - y s)))
        (he' j hj) (he' d hd) l1.2 l1' rfl (by
          rcases h1 with h | h | h <;> simp only [cell, Prod.mk.injEq] at h <;>
            simp only [Up, cell, Prod.mk.injEq] <;> omega)
      exact this
    have g2 : y' j - (y' s - y s) ≤ y j := by
      have := gap (a := cell x y j) (b := cell x y e) (c := (x j, y' j - (y' s - y s)))
        (he j hj) (he e he1) l2.2 l2' rfl (by
          rcases h2 with h | h | h <;> simp only [cell, Prod.mk.injEq] at h <;>
            simp only [Up, cell, Prod.mk.injEq] <;> omega)
      exact this
    omega

variable [DecidableEq ι]

/-- a directed animal, in terms of the pieces -/
theorem dir_index {y : ι → ℤ} {J : Finset ι} {s : ℤ × ℤ} (h : IsDirected s (J.image (cell x y))) :
    ∃ i ∈ J, cell x y i = s ∧ (∀ j ∈ J, y i ≤ y j) ∧
      ∀ j ∈ J, j ≠ i → cell x y j ≠ s → ∃ d ∈ J, Up (cell x y d) (cell x y j) := by
  obtain ⟨i, hi, e⟩ := mem_image.1 h.1
  refine ⟨i, hi, e, fun j hj => ?_, fun j hj _ hne => ?_⟩
  · have := h.low (mem_image_of_mem (cell x y) hj)
    rw [← e] at this
    exact this
  · obtain ⟨d, hd, h1⟩ := h.pred (mem_image_of_mem (cell x y) hj) hne
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hd
    exact ⟨k, hk, h1⟩

theorem image_filter_mem {f : ι → ℤ × ℤ} {J : Finset ι} {A : Finset (ℤ × ℤ)}
    (h : A ⊆ J.image f) : (J.filter (fun j => f j ∈ A)).image f = A := by
  ext c
  rw [mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact (mem_filter.1 hj).2
  · intro hc
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (h hc)
    exact ⟨j, mem_filter.2 ⟨hj, hc⟩, rfl⟩

/-- the pieces under which nothing lies -/
def MinP (y : ι → ℤ) (J : Finset ι) (i : ι) : Prop :=
  i ∈ J ∧ ∀ j ∈ J, |x i - x j| ≤ 1 → y i ≤ y j

/-- A decomposition `J = JU ∪ JD` as in the recursive definition. -/
structure Dec (y : ι → ℤ) (J JU JD : Finset ι) (s : ι) : Prop where
  un : ∀ j, j ∈ J ↔ j ∈ JU ∨ j ∈ JD
  hs : s ∈ JD
  ne : JU.Nonempty
  low : ∀ j ∈ JD, y s ≤ y j
  pred : ∀ j ∈ JD, j ≠ s → ∃ d ∈ JD, |x j - x d| ≤ 1 ∧ y d < y j
  above : ∀ u ∈ JU, ∀ d ∈ JD, |x u - x d| ≤ 1 → y d < y u
  mins : ∀ u, MinP x y JU u → x u < x s ∧ ∀ d ∈ JD, ¬ |x u - x d| ≤ 1

theorem Dec.min_s {y : ι → ℤ} {J JU JD : Finset ι} {s : ι} (h : Dec x y J JU JD s) :
    MinP x y J s := by
  refine ⟨(h.un s).2 (Or.inr h.hs), fun j hj hn => ?_⟩
  rcases (h.un j).1 hj with hj | hj
  · exact (h.above j hj s h.hs (by rw [abs_sub_comm]; exact hn)).le
  · exact h.low j hj

theorem Dec.min_cases {y : ι → ℤ} {J JU JD : Finset ι} {s c : ι} (h : Dec x y J JU JD s)
    (hc : MinP x y J c) : c = s ∨ MinP x y JU c := by
  rcases (h.un c).1 hc.1 with h1 | h1
  · exact Or.inr ⟨h1, fun j hj => hc.2 j ((h.un j).2 (Or.inl hj))⟩
  · by_contra hne
    push Not at hne
    obtain ⟨d, hd, h2, h3⟩ := h.pred c h1 hne.1
    have := hc.2 d ((h.un d).2 (Or.inr hd)) h2
    omega

theorem Dec.sub {y y' : ι → ℤ} {J JU JD JU' JD' : Finset ι} {s s' : ι}
    (hc : ∀ i ∈ J, ∀ j ∈ J, |x i - x j| ≤ 1 → (y i < y j ↔ y' i < y' j))
    (h : Dec x y J JU JD s) (h' : Dec x y' J JU' JD' s') : ∀ j ∈ JD, j ∉ JU' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j₀, hj₀, hj₀'⟩ := hcon
  obtain ⟨c, hcm, hmin⟩ := (JD ∩ JU').exists_min_image y ⟨j₀, mem_inter.2 ⟨hj₀, hj₀'⟩⟩
  obtain ⟨hcD, hcU⟩ := mem_inter.1 hcm
  have hcJ : c ∈ J := (h.un c).2 (Or.inr hcD)
  have m1 : MinP x y' JU' c := by
    refine ⟨hcU, fun e he hn => ?_⟩
    by_contra hlt
    push Not at hlt
    have heJ : e ∈ J := (h'.un e).2 (Or.inl he)
    have hn' : |x e - x c| ≤ 1 := by rw [abs_sub_comm]; exact hn
    have hlt' := (hc e heJ c hcJ hn').2 hlt
    rcases (h.un e).1 heJ with h1 | h1
    · have := h.above e h1 c hcD hn'
      omega
    · have := hmin e (mem_inter.2 ⟨h1, he⟩)
      omega
  obtain ⟨hx, hfar⟩ := h'.mins c m1
  have m2 : MinP x y J c := by
    refine ⟨hcJ, fun e he hn => ?_⟩
    rcases (h'.un e).1 he with h1 | h1
    · by_contra hlt
      push Not at hlt
      have := (hc e he c hcJ (by rw [abs_sub_comm]; exact hn)).1 hlt
      have := m1.2 e h1 hn
      omega
    · exact absurd hn (hfar e h1)
  have ecs : c = s := by
    rcases h.min_cases x m2 with e | e
    · exact e
    · exact absurd (h.mins c e).2 (by push Not; exact ⟨c, hcD, by simp⟩)
  subst ecs
  -- the other source
  have m3 : MinP x y J s' := by
    refine ⟨h'.min_s.1, fun e he hn => ?_⟩
    by_contra hlt
    push Not at hlt
    have := (hc e he s' h'.min_s.1 (by rw [abs_sub_comm]; exact hn)).1 hlt
    have := h'.min_s.2 e he hn
    omega
  rcases h.min_cases x m3 with e | e
  · subst e; omega
  · have := (h.mins s' e).1; omega

theorem Dec.eq {y y' : ι → ℤ} {J JU JD JU' JD' : Finset ι} {s s' : ι}
    (hc : ∀ i ∈ J, ∀ j ∈ J, |x i - x j| ≤ 1 → (y i < y j ↔ y' i < y' j))
    (h : Dec x y J JU JD s) (h' : Dec x y' J JU' JD' s') : JU = JU' ∧ JD = JD' := by
  have a1 := h.sub x hc h'
  have a2 := h'.sub x (fun i hi j hj hn => (hc i hi j hj hn).symm) h
  have dis : ∀ j ∈ JU, j ∉ JD := fun j h1 h2 => by
    have := h.above j h1 j h2 (by simp); omega
  have dis' : ∀ j ∈ JU', j ∉ JD' := fun j h1 h2 => by
    have := h'.above j h1 j h2 (by simp); omega
  constructor <;> ext j <;>
    have h1 := h.un j <;> have h2 := h'.un j <;> have h3 := a1 j <;> have h4 := a2 j <;>
    have h5 := dis j <;> have h6 := dis' j <;> tauto

theorem _root_.OMA.S_mo_453695_c2.MultiDirected.nonempty {A : Finset (ℤ × ℤ)} (h : MultiDirected A) : A.Nonempty := by
  induction h with
  | directed hD => exact ⟨_, hD.1⟩
  | push _ _ _ _ _ ih => exact ih.mono subset_union_left

/-- the decomposition that comes from the recursive definition -/
theorem dec_of_push {y : ι → ℤ} {J : Finset ι} {s : ℤ × ℤ} {U D : Finset (ℤ × ℤ)}
    (hinj : ∀ i ∈ J, ∀ j ∈ J, x i = x j → y i = y j → i = j)
    (hU : MultiDirected U) (hD : IsDirected s D)
    (above : ∀ u ∈ U, ∀ d ∈ D, Overlap u d → d.2 < u.2)
    (minimal : ∀ u, IsMinimalPiece U u → u.1 < s.1 ∧ ∀ d ∈ D, ¬ Overlap u d)
    (hJ : J.image (cell x y) = U ∪ D) :
    ∃ i, Dec x y J (J.filter (fun j => cell x y j ∈ U)) (J.filter (fun j => cell x y j ∈ D)) i := by
  have iU := image_filter_mem (f := cell x y) (J := J) (A := U) (by rw [hJ]; exact subset_union_left)
  have iD := image_filter_mem (f := cell x y) (J := J) (A := D) (by rw [hJ]; exact subset_union_right)
  obtain ⟨i, hi, e, h1, h2⟩ := dir_index x (iD.symm ▸ hD : IsDirected s _)
  refine ⟨i, ⟨fun j => ?_, hi, ?_, h1, fun j hj hne => ?_, fun u hu d hd hn => ?_, fun u hu => ?_⟩⟩
  · constructor
    · intro hj
      have : cell x y j ∈ U ∪ D := by rw [← hJ]; exact mem_image_of_mem _ hj
      rcases mem_union.1 this with h | h
      · exact Or.inl (mem_filter.2 ⟨hj, h⟩)
      · exact Or.inr (mem_filter.2 ⟨hj, h⟩)
    · rintro (h | h) <;> exact (mem_filter.1 h).1
  · obtain ⟨c, hc⟩ := hU.nonempty
    rw [← iU] at hc
    obtain ⟨j, hj, _⟩ := mem_image.1 hc
    exact ⟨j, hj⟩
  · obtain ⟨d, hd, hu⟩ := h2 j hj hne (by
      rw [← e]; intro h
      simp only [cell, Prod.mk.injEq] at h
      exact hne (hinj j (mem_filter.1 hj).1 i (mem_filter.1 hi).1 h.1 h.2))
    exact ⟨d, hd, hu.le.2, hu.le.1⟩
  · exact above _ (mem_filter.1 hu).2 _ (mem_filter.1 hd).2 hn
  · have := minimal (cell x y u) ⟨(mem_filter.1 hu.1).2, fun d hd hn => by
      rw [← iU] at hd
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hd
      exact hu.2 k hk hn⟩
    refine ⟨by rw [← e] at this; exact this.1, fun d hd => this.2 _ (mem_filter.1 hd).2⟩

theorem touch_le {y y' : ι → ℤ} {JU JD : Finset ι} {b₁ b₂ : ℤ}
    (e1 : ∀ j ∈ JU, y' j = y j + b₁) (e2 : ∀ j ∈ JD, y' j = y j + b₂)
    (ev : ∀ j ∈ JU, Even (x j + y' j)) (ev2 : ∀ j ∈ JD, Even (x j + y' j))
    (ab : ∀ u ∈ JU, ∀ d ∈ JD, |x u - x d| ≤ 1 → y' d < y' u)
    (t : ∃ u ∈ JU, ∃ d ∈ JD, Up (cell x y d) (cell x y u)) : b₂ ≤ b₁ := by
  obtain ⟨u, hu, d, hd, h⟩ := t
  have hn := h.le.2
  have := gap (a := cell x y' u) (b := cell x y' d) (c := (x u, y u + b₂)) (ev u hu) (ev2 d hd) hn
    (ab u hu d hd hn) rfl (by
      have := e2 d hd
      rcases h with h | h | h <;> simp only [cell, Prod.mk.injEq] at h <;>
        simp only [Up, cell, Prod.mk.injEq] <;> omega)
  have h3 := e1 u hu
  simp only [cell] at this
  omega

/-- A multi-directed animal is determined, up to a vertical translation, by the order of its
overlapping pieces. -/
theorem uniq {y y' : ι → ℤ} {A : Finset (ℤ × ℤ)} (hA : MultiDirected A) :
    ∀ J : Finset ι, J.image (cell x y) = A →
    (∀ i ∈ J, ∀ j ∈ J, x i = x j → y i = y j → i = j) →
    (∀ i ∈ J, ∀ j ∈ J, x i = x j → y' i = y' j → i = j) →
    (∀ i ∈ J, ∀ j ∈ J, |x i - x j| ≤ 1 → (y i < y j ↔ y' i < y' j)) →
    ∀ B, MultiDirected B → J.image (cell x y') = B → ∃ b, ∀ j ∈ J, y' j = y j + b := by
  -- a pyramid and a push do not have the same order
  have no : ∀ (y y' : ι → ℤ) (J JU JD : Finset ι) (s i : ι),
      (∀ i ∈ J, ∀ j ∈ J, |x i - x j| ≤ 1 → (y i < y j ↔ y' i < y' j)) →
      (∀ j ∈ J, j ≠ i → ∃ d ∈ J, |x j - x d| ≤ 1 ∧ y d < y j) →
      Dec x y' J JU JD s → False := by
    intro y y' J JU JD s i hc hp h
    have key : ∀ c, MinP x y' J c → c = i := by
      intro c hm
      by_contra hne
      obtain ⟨d, hd, h1, h2⟩ := hp c hm.1 hne
      have := (hc d hd c hm.1 (by rw [abs_sub_comm]; exact h1)).1 h2
      have := hm.2 d hd h1
      omega
    obtain ⟨c, hcU, hmin⟩ := JU.exists_min_image y' h.ne
    have m1 : MinP x y' JU c := ⟨hcU, fun e he _ => hmin e he⟩
    have m2 : MinP x y' J c := by
      refine ⟨(h.un c).2 (Or.inl hcU), fun e he hn => ?_⟩
      rcases (h.un e).1 he with h1 | h1
      · exact hmin e h1
      · exact absurd hn ((h.mins c m1).2 e h1)
    have e1 := key c m2
    have e2 := key s (h.min_s x)
    have := (h.mins c m1).1
    rw [e1, e2] at this
    exact lt_irrefl _ this
  -- pieces of a directed animal
  have dirp : ∀ (y : ι → ℤ) (J : Finset ι) (s : ℤ × ℤ),
      (∀ i ∈ J, ∀ j ∈ J, x i = x j → y i = y j → i = j) → IsDirected s (J.image (cell x y)) →
      ∃ i ∈ J, (∀ j ∈ J, y i ≤ y j) ∧ ∀ j ∈ J, j ≠ i → ∃ d ∈ J, Up (cell x y d) (cell x y j) := by
    intro y J s hi h
    obtain ⟨i, h1, e, h2, h3⟩ := dir_index x h
    refine ⟨i, h1, h2, fun j hj hne => h3 j hj hne ?_⟩
    rw [← e]; intro h
    simp only [cell, Prod.mk.injEq] at h
    exact hne (hi j hj i h1 h.1 h.2)
  -- two directed animals
  have dd : ∀ (J : Finset ι) (s s' : ℤ × ℤ),
      (∀ i ∈ J, ∀ j ∈ J, x i = x j → y i = y j → i = j) →
      (∀ i ∈ J, ∀ j ∈ J, x i = x j → y' i = y' j → i = j) →
      (∀ i ∈ J, ∀ j ∈ J, |x i - x j| ≤ 1 → (y i < y j ↔ y' i < y' j)) →
      IsDirected s (J.image (cell x y)) → IsDirected s' (J.image (cell x y')) →
      ∃ b, ∀ j ∈ J, y' j = y j + b := by
    intro J s s' hi hi' hc h h'
    obtain ⟨i, h1, h2, h3⟩ := dirp y J s hi h
    obtain ⟨i', h1', h2', h3'⟩ := dirp y' J s' hi' h'
    have e : i' = i := by
      by_contra hne
      obtain ⟨d, hd, hu⟩ := h3 i' h1' hne
      have := (hc d hd i' h1' (by rw [abs_sub_comm]; exact hu.le.2)).1 hu.le.1
      have := h2' d hd
      omega
    subst e
    refine ⟨y' i' - y i', fun j hj => ?_⟩
    exact rigid x hc (fun j hj => h.2.1 _ (mem_image_of_mem (cell x y) hj))
      (fun j hj => h'.2.1 _ (mem_image_of_mem (cell x y') hj)) h2 h3 h3' (y j - y i').toNat j hj
      (by have := h2 j hj; omega)
  induction hA with
  | @directed s D hD =>
    intro J hJ hi hi' hc B hB hJ'
    subst hJ
    cases hB with
    | @directed s' _ hD' => exact dd J s s' hi hi' hc hD (hJ' ▸ hD')
    | @push s' U' D' hU' hD' above' touch' minimal' =>
      exfalso
      obtain ⟨k, hk⟩ := dec_of_push x hi' hU' hD' above' minimal' hJ'
      obtain ⟨i, h1, h2, h3⟩ := dirp y J s hi hD
      exact no y y' J _ _ k i hc (fun j hj hne => by
        obtain ⟨d, hd, hu⟩ := h3 j hj hne
        exact ⟨d, hd, hu.le.2, hu.le.1⟩) hk
  | @push s U D hU hD above touch minimal ih =>
    intro J hJ hi hi' hc B hB hJ'
    obtain ⟨k, hk⟩ := dec_of_push x hi hU hD above minimal hJ
    have evB := hB.even
    cases hB with
    | @directed s' _ hD' =>
      exfalso
      obtain ⟨i, h1, h2, h3⟩ := dirp y' J s' hi' (hJ' ▸ hD')
      exact no y' y J _ _ k i (fun i hi j hj hn => (hc i hi j hj hn).symm) (fun j hj hne => by
        obtain ⟨d, hd, hu⟩ := h3 j hj hne
        exact ⟨d, hd, hu.le.2, hu.le.1⟩) hk
    | @push s' U' D' hU' hD' above' touch' minimal' =>
      obtain ⟨k', hk'⟩ := dec_of_push x hi' hU' hD' above' minimal' hJ'
      obtain ⟨eU, eD⟩ := hk.eq x hc hk'
      have iU := image_filter_mem (f := cell x y) (J := J) (A := U)
        (by rw [hJ]; exact subset_union_left)
      have iD := image_filter_mem (f := cell x y) (J := J) (A := D)
        (by rw [hJ]; exact subset_union_right)
      have iU' := image_filter_mem (f := cell x y') (J := J) (A := U')
        (by rw [hJ']; exact subset_union_left)
      have iD' := image_filter_mem (f := cell x y') (J := J) (A := D')
        (by rw [hJ']; exact subset_union_right)
      rw [← eU] at iU'
      rw [← eD] at iD'
      have evA : ∀ c ∈ U ∪ D, Even (c.1 + c.2) := (MultiDirected.push hU hD above touch minimal).even
      have ev : ∀ j ∈ J, Even (x j + y j) := fun j hj =>
        evA (cell x y j) (hJ ▸ mem_image_of_mem _ hj)
      have ev' : ∀ j ∈ J, Even (x j + y' j) := fun j hj =>
        evB (cell x y' j) (hJ' ▸ mem_image_of_mem _ hj)
      generalize J.filter (fun j => cell x y j ∈ U) = JU at *
      generalize J.filter (fun j => cell x y j ∈ D) = JD at *
      rw [← eU, ← eD] at hk'
      have sU : ∀ j ∈ JU, j ∈ J := fun j hj => (hk.un j).2 (Or.inl hj)
      have sD : ∀ j ∈ JD, j ∈ J := fun j hj => (hk.un j).2 (Or.inr hj)
      obtain ⟨b₁, h1⟩ := ih JU iU (fun i hi1 j hj => hi i (sU i hi1) j (sU j hj))
        (fun i hi1 j hj => hi' i (sU i hi1) j (sU j hj))
        (fun i hi1 j hj => hc i (sU i hi1) j (sU j hj)) U' hU' iU'
      obtain ⟨b₂, h2⟩ := dd JD s s' (fun i hi1 j hj => hi i (sD i hi1) j (sD j hj))
        (fun i hi1 j hj => hi' i (sD i hi1) j (sD j hj))
        (fun i hi1 j hj => hc i (sD i hi1) j (sD j hj)) (iD.symm ▸ hD) (iD'.symm ▸ hD')
      have t1 : b₂ ≤ b₁ := touch_le x h1 h2 (fun j hj => ev' j (sU j hj))
        (fun j hj => ev' j (sD j hj)) hk'.above (by
          obtain ⟨u, hu, d, hd, h⟩ := touch
          rw [← iU] at hu; rw [← iD] at hd
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hd
          exact ⟨i, hi, j, hj, h⟩)
      have t2 : -b₂ ≤ -b₁ := touch_le x (y := y') (y' := y) (JU := JU) (JD := JD)
        (fun j hj => by have := h1 j hj; omega) (fun j hj => by have := h2 j hj; omega)
        (fun j hj => ev j (sU j hj)) (fun j hj => ev j (sD j hj)) hk.above (by
          obtain ⟨u, hu, d, hd, h⟩ := touch'
          rw [← iU'] at hu; rw [← iD'] at hd
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hd
          exact ⟨i, hi, j, hj, h⟩)
      have : b₁ = b₂ := by omega
      subst this
      refine ⟨b₁, fun j hj => ?_⟩
      rcases (hk.un j).1 hj with h | h
      · exact h1 j h
      · exact h2 j h

end Animals

end MDA

namespace MDA

section Existence

open Finset OMA.S_mo_453695_c2

theorem up_shift {c d : ℤ × ℤ} (h : Up c d) (t : ℤ × ℤ) : Up (c + t) (d + t) := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl (Prod.ext (by simp) (by simp only [Prod.snd_add]; ring))
  · exact Or.inr (Or.inl (Prod.ext (by simp only [Prod.fst_add]; ring)
      (by simp only [Prod.snd_add]; ring)))
  · exact Or.inr (Or.inr (Prod.ext (by simp only [Prod.fst_add]; ring)
      (by simp only [Prod.snd_add]; ring)))

theorem _root_.OMA.S_mo_453695_c2.IsDirected.shift {s : ℤ × ℤ} {D : Finset (ℤ × ℤ)}
    (h : IsDirected s D) {t : ℤ × ℤ} (ht : Even (t.1 + t.2)) :
    IsDirected (s + t) (D.image (· + t)) := by
  refine ⟨mem_image_of_mem _ h.1, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    have := (h.2.1 d hd).add ht
    rw [Prod.fst_add, Prod.snd_add, add_add_add_comm]
    exact this
  · obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    exact Relation.ReflTransGen.lift (· + t)
      (fun a b hab => ⟨up_shift hab.1 t, mem_image_of_mem _ hab.2⟩) _ _ (h.2.2 d hd)

theorem _root_.OMA.S_mo_453695_c2.MultiDirected.shift {A : Finset (ℤ × ℤ)}
    (h : MultiDirected A) {t : ℤ × ℤ} (ht : Even (t.1 + t.2)) :
    MultiDirected (A.image (· + t)) := by
  have ov : ∀ a b : ℤ × ℤ, Overlap (a + t) (b + t) ↔ Overlap a b := fun a b => by
    simp [Overlap]
  induction h with
  | directed hD => exact .directed (hD.shift ht)
  | @push s U D hU hD above touch minimal ih =>
    rw [image_union]
    refine .push ih (hD.shift ht) ?_ ?_ ?_
    · intro u hu d hd h
      obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
      obtain ⟨d', hd', rfl⟩ := mem_image.1 hd
      have := above u' hu' d' hd' ((ov u' d').1 h)
      simpa using this
    · obtain ⟨u, hu, d, hd, h⟩ := touch
      exact ⟨_, mem_image_of_mem _ hu, _, mem_image_of_mem _ hd, up_shift h t⟩
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hu.1
      have := minimal v ⟨hv, fun d hd h => by
        have := hu.2 _ (mem_image_of_mem _ hd) ((ov v d).2 h)
        simpa using this⟩
      refine ⟨by simpa using this.1, fun d hd h => ?_⟩
      obtain ⟨d', hd', rfl⟩ := mem_image.1 hd
      exact this.2 d' hd' ((ov v d').1 h)

variable (x : ℕ → ℤ)

/-- the vertical distance at contact -/
def dl (i j : ℕ) : ℤ := if x i = x j then 2 else 1

theorem dl_pos (i j : ℕ) : 0 < dl x i j := by unfold dl; split_ifs <;> norm_num

theorem dl_up {i j : ℕ} {y : ℕ → ℤ} (hn : |x i - x j| ≤ 1) (h : y i = y j + dl x i j) :
    Up (cell x y j) (cell x y i) := by
  rw [abs_le] at hn
  unfold dl at h
  simp only [Up, cell, Prod.mk.injEq]
  split_ifs at h with h1 <;> omega

theorem dl_even {i j : ℕ} (hn : |x i - x j| ≤ 1) : Even (x i + x j + dl x i j) := by
  rw [abs_le] at hn
  unfold dl
  split_ifs with h1
  · rw [h1]; exact ⟨x j + 1, by ring⟩
  · rcases (by omega : x i = x j + 1 ∨ x i = x j - 1) with h | h
    · exact ⟨x j + 1, by rw [h]; ring⟩
    · exact ⟨x j, by rw [h]; ring⟩

theorem dirEx (N : ℕ) : ∀ (D : Finset ℕ) (s : ℕ), D.card = N → s ∈ D →
    (∀ j ∈ D, j ≠ s → ∃ k ∈ D, |x j - x k| ≤ 1 ∧ j < k) →
    ∃ y : ℕ → ℤ, IsDirected (cell x y s) (D.image (cell x y)) ∧
      ∀ i ∈ D, ∀ j ∈ D, |x i - x j| ≤ 1 → i < j → y j < y i := by
  induction N with
  | zero => intro D s h hs; exact absurd (card_eq_zero.1 h ▸ hs) (notMem_empty _)
  | succ N ih =>
    intro D s hD hs hp
    have hle : ∀ j ∈ D, j ≤ s := by
      have hne : D.Nonempty := ⟨s, hs⟩
      have : D.max' hne = s := by
        by_contra h
        obtain ⟨k, hk, _, h2⟩ := hp _ (D.max'_mem hne) h
        exact absurd (D.le_max' k hk) (by omega)
      exact fun j hj => this ▸ D.le_max' j hj
    have hne : D.Nonempty := ⟨s, hs⟩
    obtain ⟨a, ha, hmin⟩ : ∃ a ∈ D, ∀ j ∈ D, a ≤ j := ⟨D.min' hne, D.min'_mem hne, D.min'_le⟩
    by_cases has : a = s
    · have hDs : D = {s} := by
        ext j
        rw [mem_singleton]
        exact ⟨fun hj => le_antisymm (hle j hj) (has ▸ hmin j hj), fun h => h ▸ hs⟩
      subst hDs
      refine ⟨x, ⟨by simp, fun c hc => ?_, fun c hc => ?_⟩, fun i hi j hj _ hij => ?_⟩
      · rw [image_singleton, mem_singleton] at hc
        rw [hc]; exact ⟨x s, rfl⟩
      · rw [image_singleton, mem_singleton] at hc
        rw [hc]
      · rw [mem_singleton] at hi hj; omega
    · obtain ⟨y, hy1, hy2⟩ := ih (D.erase a) s (by rw [card_erase_of_mem ha, hD]; rfl)
        (mem_erase.2 ⟨fun h => has h.symm, hs⟩) (fun j hj hjs => by
          obtain ⟨k, hk, h1, h2⟩ := hp j (mem_of_mem_erase hj) hjs
          exact ⟨k, mem_erase.2 ⟨by have := hmin j (mem_of_mem_erase hj); omega, hk⟩, h1, h2⟩)
      obtain ⟨k₀, hk₀, h1, h2⟩ := hp a ha has
      obtain ⟨k, hk, hmax⟩ := ((D.erase a).filter (fun k => |x a - x k| ≤ 1)).exists_max_image
        (fun k => y k + dl x a k) ⟨k₀, mem_filter.2 ⟨mem_erase.2 ⟨by omega, hk₀⟩, h1⟩⟩
      rw [mem_filter] at hk
      let y' : ℕ → ℤ := Function.update y a (y k + dl x a k)
      have ya : y' a = y k + dl x a k := by simp [y']
      have yo : ∀ j, j ≠ a → y' j = y j := fun j hj => by simp [y', hj]
      have co : ∀ j, j ≠ a → cell x y' j = cell x y j := fun j hj => by simp [cell, yo j hj]
      have hka : k ≠ a := (mem_erase.1 hk.1).1
      have im : D.image (cell x y') = insert (cell x y' a) ((D.erase a).image (cell x y)) := by
        rw [← insert_erase ha, image_insert, erase_insert (notMem_erase a D)]
        congr 1
        exact image_congr fun j hj => co j (mem_erase.1 hj).1
      have hup : Up (cell x y k) (cell x y' a) := by
        rw [← co k hka]
        exact dl_up x hk.2 (by rw [ya, yo k hka])
      have ev : Even (x a + y' a) := by
        have e1 := hy1.2.1 _ (mem_image_of_mem (cell x y) hk.1)
        have e2 := dl_even x hk.2
        simp only [cell] at e1
        rw [ya]
        obtain ⟨p, hp⟩ := e1
        obtain ⟨q, hq⟩ := e2
        exact ⟨p + q - x k, by linarith⟩
      refine ⟨y', ⟨?_, ?_, ?_⟩, ?_⟩
      · exact mem_image_of_mem _ hs
      · intro c hc
        rw [im, mem_insert] at hc
        rcases hc with rfl | hc
        · exact ev
        · exact hy1.2.1 c hc
      · have old : ∀ c ∈ (D.erase a).image (cell x y), Relation.ReflTransGen
            (fun a b => Up a b ∧ b ∈ D.image (cell x y')) (cell x y' s) c := by
          intro c hc
          rw [co s (fun h => has h.symm)]
          refine Relation.ReflTransGen.mono (fun p q h => ⟨h.1, ?_⟩) _ _ (hy1.2.2 c hc)
          rw [im]; exact mem_insert_of_mem h.2
        intro c hc
        rw [im, mem_insert] at hc
        rcases hc with rfl | hc
        · exact (old _ (mem_image_of_mem _ hk.1)).tail ⟨hup, mem_image_of_mem _ ha⟩
        · exact old c hc
      · intro i hi j hj hn hij
        have hja : j ≠ a := by have := hmin i hi; omega
        rw [yo j hja]
        by_cases hia : i = a
        · subst hia
          have := hmax j (mem_filter.2 ⟨mem_erase.2 ⟨hja, hj⟩, hn⟩)
          have := dl_pos x i j
          rw [ya]; omega
        · rw [yo i hia]
          exact hy2 i (mem_erase.2 ⟨hia, hi⟩) j (mem_erase.2 ⟨hja, hj⟩) hn hij

/-- one step down in `J` -/
def Dn (J : Finset ℕ) (a b : ℕ) : Prop := a ∈ J ∧ b ∈ J ∧ |x a - x b| ≤ 1 ∧ a < b

theorem ivt {J : Finset ℕ} {a b : ℕ} (h : Relation.ReflTransGen (Dn x J) a b) :
    ∀ c, (x a ≤ c ∧ c ≤ x b) ∨ (x b ≤ c ∧ c ≤ x a) →
      ∃ e, Relation.ReflTransGen (Dn x J) a e ∧ Relation.ReflTransGen (Dn x J) e b ∧ x e = c := by
  induction h with
  | refl => intro c hc; exact ⟨a, .refl, .refl, by omega⟩
  | @tail b d h1 h2 ih =>
    intro c hc
    by_cases hd : x d = c
    · exact ⟨d, h1.tail h2, .refl, hd⟩
    · have := abs_le.1 (h2.2.2).1
      obtain ⟨e, e1, e2, e3⟩ := ih c (by omega)
      exact ⟨e, e1, e2.tail h2, e3⟩

/-- a minimal piece, in terms of the order of the word -/
def Mn (J : Finset ℕ) (i : ℕ) : Prop := i ∈ J ∧ ∀ j ∈ J, |x i - x j| ≤ 1 → j ≤ i

theorem exists_mn (J : Finset ℕ) (N : ℕ) : ∀ j ∈ J, (J.filter (j < ·)).card = N →
    ∃ m, Mn x J m ∧ Relation.ReflTransGen (Dn x J) j m := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro j hj hN
    by_cases hm : Mn x J j
    · exact ⟨j, hm, .refl⟩
    · have : ∃ k ∈ J, |x j - x k| ≤ 1 ∧ j < k := by
        by_contra h
        push Not at h
        exact hm ⟨hj, fun k hk hn => h k hk hn⟩
      obtain ⟨k, hk, h1, h2⟩ := this
      obtain ⟨m, hm, h3⟩ := ih (J.filter (k < ·)).card (by
        rw [← hN]
        apply card_lt_card
        refine ⟨fun a ha => ?_, fun h => ?_⟩
        · rw [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
        · have := h (mem_filter.2 ⟨hk, h2⟩)
          rw [mem_filter] at this; omega) k hk rfl
      exact ⟨m, hm, .head ⟨hj, hk, h1, h2⟩ h3⟩

theorem exist (N : ℕ) : ∀ J : Finset ℕ, J.card = N → J.Nonempty →
    (∀ i ∈ J, ∀ j ∈ J, ∀ c, x i ≤ c → c ≤ x j → ∃ k ∈ J, x k = c) →
    ∃ y : ℕ → ℤ, MultiDirected (J.image (cell x y)) ∧
      ∀ i ∈ J, ∀ j ∈ J, |x i - x j| ≤ 1 → i < j → y j < y i := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro J hN hne hconn
    -- the rightmost minimal piece
    obtain ⟨s, hs, hsmax⟩ : ∃ s, Mn x J s ∧ ∀ m, Mn x J m → x m ≤ x s := by
      obtain ⟨j, hj⟩ := hne
      obtain ⟨m, hm, _⟩ := exists_mn x J _ j hj rfl
      obtain ⟨s, hs, h⟩ := (J.filter (Mn x J)).exists_max_image x ⟨m, mem_filter.2 ⟨hm.1, hm⟩⟩
      exact ⟨s, (mem_filter.1 hs).2, fun m hm => h m (mem_filter.2 ⟨hm.1, hm⟩)⟩
    let U := J.filter (fun j => ∃ m, Mn x J m ∧ m ≠ s ∧ Relation.ReflTransGen (Dn x J) j m)
    let D := J \ U
    have memU : ∀ j, j ∈ U ↔ j ∈ J ∧ ∃ m, Mn x J m ∧ m ≠ s ∧
        Relation.ReflTransGen (Dn x J) j m := fun j => mem_filter
    have memD : ∀ j, j ∈ D ↔ j ∈ J ∧ j ∉ U := fun j => mem_sdiff
    have upU : ∀ a b, Relation.ReflTransGen (Dn x J) a b → a ∈ J → b ∈ U → a ∈ U := by
      intro a b h ha hb
      obtain ⟨_, m, h1, h2, h3⟩ := (memU b).1 hb
      exact (memU a).2 ⟨ha, m, h1, h2, h.trans h3⟩
    have f3 : ∀ u ∈ U, ∀ d ∈ D, |x u - x d| ≤ 1 → u < d := by
      intro u hu d hd hn
      by_contra hlt
      have hd' := (memD d).1 hd
      have hu' := (memU u).1 hu
      rcases (by omega : u = d ∨ d < u) with e | e
      · exact hd'.2 (e ▸ hu)
      · exact hd'.2 (upU d u (.single ⟨hd'.1, hu'.1, by rw [abs_sub_comm]; exact hn, e⟩) hd'.1 hu)
    have mU : ∀ m, Mn x J m → m ≠ s → m ∈ U := fun m hm h => (memU m).2 ⟨hm.1, m, hm, h, .refl⟩
    have f5 : ∀ m, Mn x J m → m ≠ s → x m < x s ∧ ∀ d ∈ D, ¬ |x m - x d| ≤ 1 := by
      intro m hm h
      constructor
      · rcases (hsmax m hm).eq_or_lt with e | e
        · exfalso; apply h
          have h1 := hm.2 s hs.1 (by rw [e]; simp)
          have h2 := hs.2 m hm.1 (by rw [e]; simp)
          omega
        · exact e
      · intro d hd hn
        have h1 := f3 m (mU m hm h) d hd hn
        have h2 := hm.2 d ((memD d).1 hd).1 hn
        omega
    have sD : s ∈ D := by
      refine (memD s).2 ⟨hs.1, fun h => ?_⟩
      obtain ⟨_, m, h1, h2, h3⟩ := (memU s).1 h
      rcases Relation.ReflTransGen.cases_head h3 with e | ⟨b, h4, _⟩
      · exact h2 e.symm
      · have := hs.2 b h4.2.1 (h4.2.2).1
        have := (h4.2.2).2
        omega
    have downD : ∀ j ∈ D, j ≠ s → ∃ k ∈ D, |x j - x k| ≤ 1 ∧ j < k := by
      intro j hj hjs
      have hj' := (memD j).1 hj
      have : ¬ Mn x J j := fun h => hj'.2 (mU j h hjs)
      have : ∃ k ∈ J, |x j - x k| ≤ 1 ∧ j < k := by
        by_contra h
        push Not at h
        exact this ⟨hj'.1, fun k hk hn => h k hk hn⟩
      obtain ⟨k, hk, h1, h2⟩ := this
      exact ⟨k, (memD k).2 ⟨hk, fun h => hj'.2
        (upU j k (.single ⟨hj'.1, hk, h1, h2⟩) hj'.1 h)⟩, h1, h2⟩
    obtain ⟨y₂, hy2, hy2'⟩ := dirEx x _ D s rfl sD downD
    have JUD : J = U ∪ D := by
      ext j
      rw [mem_union, memD, memU]; tauto
    rcases U.eq_empty_or_nonempty with hU | hU
    · have hJD : J = D := by rw [JUD, hU, empty_union]
      refine ⟨y₂, ?_, ?_⟩
      · rw [hJD]; exact .directed hy2
      · rw [hJD]; exact hy2'
    · -- the columns of `U` form an interval
      have reach : ∀ j ∈ U, ∃ m, Mn x J m ∧ m ≠ s ∧ Relation.ReflTransGen (Dn x J) j m :=
        fun j hj => ((memU j).1 hj).2
      have inJ : ∀ a b, Relation.ReflTransGen (Dn x J) a b → a ∈ J → b ∈ J := by
        intro a b h ha
        rcases Relation.ReflTransGen.cases_tail h with e | ⟨c, _, h2⟩
        · rw [e]; exact ha
        · exact h2.2.1
      have connU : ∀ i ∈ U, ∀ j ∈ U, ∀ c, x i ≤ c → c ≤ x j → ∃ k ∈ U, x k = c := by
        intro i hi j hj c h1 h2
        by_contra hcon
        push Not at hcon
        have hiJ := ((memU i).1 hi).1
        have hjJ := ((memU j).1 hj).1
        obtain ⟨k, hk, hkc⟩ := hconn i hiJ j hjJ c h1 h2
        have hkD : k ∈ D := (memD k).2 ⟨hk, fun h => hcon k h hkc⟩
        obtain ⟨m, hm, hms, hjm⟩ := reach j hj
        have hxm : c < x m := by
          by_contra h
          push Not at h
          obtain ⟨e, e1, e2, e3⟩ := ivt x hjm c (Or.inr ⟨h, h2⟩)
          exact hcon e ((memU e).2 ⟨inJ _ _ e1 hjJ, m, hm, hms, e2⟩) e3
        obtain ⟨m', hm', hkm'⟩ := exists_mn x J _ k hk rfl
        have : m' = s := by
          by_contra h
          exact ((memD k).1 hkD).2 ((memU k).2 ⟨hk, m', hm', h, hkm'⟩)
        subst this
        have hms' := f5 m hm hms
        obtain ⟨e, e1, e2, e3⟩ := ivt x hkm' (x m) (Or.inl ⟨by omega, hms'.1.le⟩)
        have heJ := inJ _ _ e1 hk
        have heD : e ∈ D := (memD e).2 ⟨heJ, fun h => ((memD k).1 hkD).2 (upU k e e1 hk h)⟩
        exact hms'.2 e heD (by rw [e3]; simp)
      obtain ⟨y₁, hy1, hy1'⟩ := ih U.card (by
        rw [← hN]
        apply card_lt_card
        refine ⟨filter_subset _ _, fun h => ?_⟩
        exact ((memD s).1 sD).2 (h hs.1)) U rfl hU connU
      -- an overlapping pair
      have pair : ∃ u ∈ U, ∃ d ∈ D, |x u - x d| ≤ 1 := by
        obtain ⟨j, hj⟩ := hU
        obtain ⟨m, hm, hms, _⟩ := reach j hj
        obtain ⟨u, hu, hmax⟩ := (U.filter (fun u => x u ≤ x s)).exists_max_image x
          ⟨m, mem_filter.2 ⟨mU m hm hms, (f5 m hm hms).1.le⟩⟩
        rw [mem_filter] at hu
        rcases hu.2.eq_or_lt with e | e
        · exact ⟨u, hu.1, s, sD, by rw [e]; simp⟩
        · obtain ⟨k, hk, hkc⟩ := hconn u ((memU u).1 hu.1).1 s hs.1 (x u + 1) (by omega) (by omega)
          refine ⟨u, hu.1, k, (memD k).2 ⟨hk, fun h => ?_⟩, by rw [hkc]; simp⟩
          have := hmax k (mem_filter.2 ⟨h, by omega⟩)
          omega
      obtain ⟨u₀, hu₀, d₀, hd₀, hn₀⟩ := pair
      obtain ⟨⟨u₁, d₁⟩, hud, hmax⟩ := ((U ×ˢ D).filter (fun p => |x p.1 - x p.2| ≤ 1)).exists_max_image
        (fun p => y₂ p.2 + dl x p.1 p.2 - y₁ p.1) ⟨(u₀, d₀), mem_filter.2 ⟨mem_product.2 ⟨hu₀, hd₀⟩, hn₀⟩⟩
      rw [mem_filter, mem_product] at hud
      obtain ⟨⟨hu₁, hd₁⟩, hn₁⟩ := hud
      simp only at hu₁ hd₁ hn₁ hmax
      obtain ⟨b, hb⟩ : ∃ b, b = y₂ d₁ + dl x u₁ d₁ - y₁ u₁ := ⟨_, rfl⟩
      have hbmax : ∀ u ∈ U, ∀ d ∈ D, |x u - x d| ≤ 1 → y₂ d + dl x u d ≤ y₁ u + b := by
        intro u hu d hd hn
        have := hmax (u, d) (mem_filter.2 ⟨mem_product.2 ⟨hu, hd⟩, hn⟩)
        simp only at this
        omega
      let y : ℕ → ℤ := fun j => if j ∈ U then y₁ j + b else y₂ j
      have yU : ∀ j ∈ U, y j = y₁ j + b := fun j hj => by simp [y, hj]
      have yD : ∀ j ∈ D, y j = y₂ j := fun j hj => by simp [y, ((memD j).1 hj).2]
      have evb : Even b := by
        have e1 := hy1.even _ (mem_image_of_mem (cell x y₁) hu₁)
        have e2 := hy2.2.1 _ (mem_image_of_mem (cell x y₂) hd₁)
        have e3 := dl_even x hn₁
        simp only [cell] at e1 e2
        obtain ⟨p, hp⟩ := e1
        obtain ⟨q, hq⟩ := e2
        obtain ⟨r, hr⟩ := e3
        exact ⟨q + r - p - x d₁, by linarith⟩
      have imU : U.image (cell x y) = (U.image (cell x y₁)).image (· + ((0, b) : ℤ × ℤ)) := by
        rw [image_image]
        exact image_congr fun j hj => by simp [cell, yU j hj]
      have imD : D.image (cell x y) = D.image (cell x y₂) :=
        image_congr fun j hj => by simp [cell, yD j hj]
      have order : ∀ i ∈ J, ∀ j ∈ J, |x i - x j| ≤ 1 → i < j → y j < y i := by
        intro i hi j hj hn hij
        rw [JUD, mem_union] at hi hj
        rcases hi with hi | hi <;> rcases hj with hj | hj
        · rw [yU i hi, yU j hj]
          have := hy1' i hi j hj hn hij
          omega
        · rw [yU i hi, yD j hj]
          have := hbmax i hi j hj hn
          have := dl_pos x i j
          omega
        · have := f3 j hj i hi (by rw [abs_sub_comm]; exact hn)
          omega
        · rw [yD i hi, yD j hj]
          exact hy2' i hi j hj hn hij
      refine ⟨y, ?_, order⟩
      rw [JUD, image_union]
      refine .push (s := cell x y₂ s) ?_ (imD ▸ hy2) ?_ ?_ ?_
      · rw [imU]
        exact hy1.shift (by simpa using evb)
      · intro u hu d hd hn
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hd
        have := hbmax i hi j hj hn
        have := dl_pos x i j
        simp only [cell]
        rw [yU i hi, yD j hj]
        omega
      · refine ⟨_, mem_image_of_mem _ hu₁, _, mem_image_of_mem _ hd₁, ?_⟩
        apply dl_up x hn₁
        rw [yU _ hu₁, yD _ hd₁]
        omega
      · intro u hu
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hu.1
        have hmin : ∀ j ∈ U, |x i - x j| ≤ 1 → j ≤ i := by
          intro j hj hn
          by_contra hlt
          have h1 := order i ((memU i).1 hi).1 j ((memU j).1 hj).1 hn (by omega)
          have h2 := hu.2 _ (mem_image_of_mem (cell x y) hj) hn
          simp only [cell] at h2
          omega
        obtain ⟨hiJ, m, hm, hms, him⟩ := (memU i).1 hi
        have : i = m := by
          rcases Relation.ReflTransGen.cases_head him with e | ⟨b, h4, h5⟩
          · exact e
          · exfalso
            have := hmin b ((memU b).2 ⟨h4.2.1, m, hm, hms, h5⟩) (h4.2.2).1
            have := (h4.2.2).2
            omega
        subst this
        have := f5 i hm hms
        refine ⟨this.1, fun d hd hn => ?_⟩
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hd
        exact this.2 j hj hn

end Existence

end MDA

namespace MDA

section Counting

open Finset OMA.S_mo_453695_c2

/-- the cells of a list, the first one is dropped last -/
def Good (l : List (ℕ × ℤ)) : Prop :=
  l.Pairwise (fun a b => a.1 ≤ b.1 + 1 → b.1 ≤ a.1 + 1 → b.2 < a.2)

def emb (c : ℕ × ℤ) : ℤ × ℤ := ((c.1 : ℤ), c.2)

theorem emb_inj : Function.Injective emb := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [emb, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- the set of cells of a list -/
def cells (l : List (ℕ × ℤ)) : Finset (ℤ × ℤ) := (l.map emb).toFinset

theorem mem_cells {l : List (ℕ × ℤ)} {c : ℕ × ℤ} : emb c ∈ cells l ↔ c ∈ l := by
  rw [cells, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨d, hd, h⟩ => emb_inj h ▸ hd, fun h => ⟨c, h, rfl⟩⟩

theorem proj_eq_list (l : List (ℕ × ℤ)) (i : ℕ) : proj (l.map Prod.fst) i =
    (l.filter (fun q => decide (q.1 = i ∨ q.1 = i + 1))).map (fun q => decide (q.1 = i + 1)) := by
  induction l with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨j, z⟩ := c
    rw [proj] at ih
    rw [proj, List.map_cons, List.filterMap_cons, List.filter_cons]
    by_cases h1 : j = i
    · subst h1; simp [g, ih]
    · by_cases h2 : j = i + 1
      · subst h2; simp [g, ih]
      · simp [g, ih, h1, h2]

/-- the cells determine the interleavings -/
theorem proj_of_cells {l l' : List (ℕ × ℤ)} (h : Good l) (h' : Good l') (e : cells l = cells l') :
    proj (l.map Prod.fst) = proj (l'.map Prod.fst) := by
  funext i
  rw [proj_eq_list, proj_eq_list]
  congr 1
  have : Std.Antisymm (fun a b : ℕ × ℤ => b.2 < a.2) := ⟨fun a b h h' => absurd (h.trans h') (lt_irrefl _)⟩
  have : Std.Irrefl (fun a b : ℕ × ℤ => b.2 < a.2) := ⟨fun a => lt_irrefl _⟩
  have pw : ∀ l : List (ℕ × ℤ), Good l →
      (l.filter (fun q => decide (q.1 = i ∨ q.1 = i + 1))).Pairwise (fun a b => b.2 < a.2) := by
    intro l h
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ h)
    intro a b ha hb hab
    have h1 := of_decide_eq_true (List.mem_filter.1 ha).2
    have h2 := of_decide_eq_true (List.mem_filter.1 hb).2
    exact hab (by omega) (by omega)
  refine List.Pairwise.eq_of_mem_iff (pw l h) (pw l' h') fun q => ?_
  rw [List.mem_filter, List.mem_filter, ← mem_cells, ← mem_cells, e]

/-- a listing can be reordered to any word with the same interleavings -/
theorem reorder : ∀ (w : List ℕ) (l : List (ℕ × ℤ)), Good l → proj w = proj (l.map Prod.fst) →
    ∃ l', Good l' ∧ l'.map Prod.fst = w ∧ cells l' = cells l := by
  intro w
  induction w with
  | nil =>
    intro l _ h
    rcases l with _ | ⟨⟨j, z⟩, l⟩
    · exact ⟨[], List.Pairwise.nil, rfl, rfl⟩
    · have := congrFun h j
      simp [proj, g] at this
  | cons j u ih =>
    intro l hl h
    obtain ⟨a, b, hab, hfar, hp⟩ := split_word h
    obtain ⟨X, Y', rfl, hX, hY'⟩ := List.map_eq_append_iff.1 hab
    obtain ⟨⟨j', z⟩, Y, rfl, hj', hY⟩ := List.map_eq_cons_iff.1 hY'
    simp only at hj'
    subst hj'
    have hl' := List.pairwise_append.1 hl
    have hl2 := List.pairwise_cons.1 hl'.2.1
    have hXY : Good (X ++ Y) := List.pairwise_append.2
      ⟨hl'.1, hl2.2, fun p hp q hq => hl'.2.2 p hp q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨l', h1, h2, h3⟩ := ih (X ++ Y) hXY (by rw [hp, List.map_append, hX, hY])
    refine ⟨(j', z) :: l', List.pairwise_cons.2 ⟨fun q hq => ?_, h1⟩, by rw [List.map_cons, h2], ?_⟩
    · rw [← mem_cells, h3, mem_cells, List.mem_append] at hq
      rcases hq with hq | hq
      · intro h4 h5
        exact absurd ⟨h5, h4⟩ (hfar q.1 (hX ▸ List.mem_map_of_mem hq))
      · exact hl2.1 q hq
    · have : ∀ c l, cells (c :: l) = insert (emb c) (cells l) := fun c l => by simp [cells]
      have ap : ∀ l m, cells (l ++ m) = cells l ∪ cells m := fun l m => by simp [cells]
      rw [this, h3, ap, ap, this, union_insert]

/-- the functions attached to a listing -/
def fx (w : List ℕ) (i : ℕ) : ℤ := (w.getD i 0 : ℕ)
def fy (l : List (ℕ × ℤ)) (i : ℕ) : ℤ := (l.getD i (0, 0)).2

theorem fx_lt {w : List ℕ} {i : ℕ} (h : i < w.length) : fx w i = (w[i] : ℕ) := by
  simp [fx, h]

theorem fy_lt {l : List (ℕ × ℤ)} {i : ℕ} (h : i < l.length) : fy l i = l[i].2 := by
  simp [fy, h]

theorem image_list {l : List (ℕ × ℤ)} :
    (range l.length).image (cell (fx (l.map Prod.fst)) (fy l)) = cells l := by
  ext c
  rw [mem_image, cells, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    refine ⟨l[i], List.getElem_mem hi, ?_⟩
    rw [cell, fx_lt (by simpa using hi), fy_lt hi]; simp [emb]
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    refine ⟨i, mem_range.2 hi, ?_⟩
    rw [cell, fx_lt (by simpa using hi), fy_lt hi]; simp [emb]

theorem good_order {l : List (ℕ × ℤ)} (h : Good l) : ∀ i ∈ range l.length, ∀ j ∈ range l.length,
    |fx (l.map Prod.fst) i - fx (l.map Prod.fst) j| ≤ 1 → i < j → fy l j < fy l i := by
  intro i hi j hj hn hij
  rw [mem_range] at hi hj
  rw [fx_lt (by simpa using hi), fx_lt (by simpa using hj), abs_le] at hn
  rw [fy_lt hi, fy_lt hj]
  simp only [List.getElem_map] at hn
  exact List.pairwise_iff_getElem.1 h i j hi hj hij (by omega) (by omega)

theorem good_inj {l : List (ℕ × ℤ)} (h : Good l) : ∀ i ∈ range l.length, ∀ j ∈ range l.length,
    fx (l.map Prod.fst) i = fx (l.map Prod.fst) j → fy l i = fy l j → i = j := by
  intro i hi j hj h1 h2
  by_contra hne
  rcases (by omega : i < j ∨ j < i) with e | e
  · have := good_order h i hi j hj (by rw [h1]; simp) e; omega
  · have := good_order h j hj i hi (by rw [h1]; simp) e; omega

theorem good_card {l : List (ℕ × ℤ)} (h : Good l) : (cells l).card = l.length := by
  rw [← image_list, card_image_of_injOn, card_range]
  intro i hi j hj e
  simp only [cell, Prod.mk.injEq] at e
  exact good_inj h i hi j hj e.1 e.2

/-- Two multi-directed animals with the same interleavings are translates of each other. -/
theorem translate_of_proj {l l' : List (ℕ × ℤ)} (h : Good l) (h' : Good l')
    (hA : MultiDirected (cells l)) (hB : MultiDirected (cells l'))
    (e : proj (l.map Prod.fst) = proj (l'.map Prod.fst)) :
    ∃ t : ℤ × ℤ, Even (t.1 + t.2) ∧ cells l' = (cells l).image (· + t) := by
  obtain ⟨m, hm, hmw, hmc⟩ := reorder _ l' h' e
  have hlen : m.length = l.length := by
    have := congrArg List.length hmw
    simpa using this
  have i1 := image_list (l := l)
  have i2 := image_list (l := m)
  have o1 := good_order h
  have o2 := good_order hm
  have n1 := good_inj h
  have n2 := good_inj hm
  rw [hmw, hlen] at i2 o2 n2
  rw [hmc] at i2
  obtain ⟨b, hb⟩ := uniq (fx (l.map Prod.fst)) (y := fy l) (y' := fy m) hA (range l.length) i1 n1 n2
    (fun i hi j hj hn => by
      rcases lt_trichotomy i j with hij | hij | hij
      · have := o1 i hi j hj hn hij
        have := o2 i hi j hj hn hij
        constructor <;> intro <;> omega
      · subst hij; simp
      · have := o1 j hj i hi (by rw [abs_sub_comm]; exact hn) hij
        have := o2 j hj i hi (by rw [abs_sub_comm]; exact hn) hij
        constructor <;> intro <;> omega) _ hB i2
  have im : cells l' = (cells l).image (· + ((0, b) : ℤ × ℤ)) := by
    rw [← i2, ← i1, image_image]
    exact image_congr fun j hj => by simp [cell, hb j hj]
  refine ⟨(0, b), ?_, im⟩
  obtain ⟨c, hc⟩ := hA.nonempty
  have e1 := hA.even c hc
  have e2 := hB.even (c + (0, b)) (im ▸ mem_image_of_mem _ hc)
  obtain ⟨p, hp⟩ := e1
  obtain ⟨q, hq⟩ := e2
  simp only [Prod.fst_add, Prod.snd_add] at hq
  exact ⟨q - p, by simp only; omega⟩

/-- every connected word comes from a multi-directed animal -/
theorem exists_animal {w : List ℕ} (h0 : 0 ∈ w) (hw : ∀ i, i + 1 ∈ w → i ∈ w) :
    ∃ l, Good l ∧ l.map Prod.fst = w ∧ MultiDirected (cells l) := by
  have down : ∀ i, i ∈ w → ∀ j ≤ i, j ∈ w := by
    intro i
    induction i with
    | zero => intro h j hj; rwa [Nat.le_zero.1 hj]
    | succ i ih =>
      intro h j hj
      rcases hj.eq_or_lt with rfl | hj
      · exact h
      · exact ih (hw i h) j (by omega)
  obtain ⟨y, hy, hy'⟩ := exist (fx w) _ (range w.length) rfl
    ⟨0, mem_range.2 (List.length_pos_of_mem h0)⟩ (by
      intro i hi j hj c h1 h2
      rw [mem_range] at hi hj
      rw [fx_lt hi] at h1
      rw [fx_lt hj] at h2
      have : c.toNat ∈ w := down _ (List.getElem_mem hj) _ (by omega)
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem this
      exact ⟨k, mem_range.2 hk, by rw [fx_lt hk, e]; omega⟩)
  let l := (List.range w.length).map (fun i => (w.getD i 0, y i))
  have hl : l.map Prod.fst = w := by
    apply List.ext_getElem
    · simp [l]
    · intro i h1 h2
      simp [l, h2]
  have hlen : l.length = w.length := by simp [l]
  have hgood : Good l := by
    rw [Good, List.pairwise_iff_getElem]
    intro i j hi hj hij h1 h2
    simp only [l, List.getElem_map, List.getElem_range] at h1 h2 ⊢
    rw [hlen] at hi hj
    refine hy' i (mem_range.2 hi) j (mem_range.2 hj) ?_ hij
    unfold fx
    rw [abs_le]
    constructor <;> omega
  refine ⟨l, hgood, hl, ?_⟩
  rw [← image_list, hl, hlen]
  have : (range w.length).image (cell (fx w) (fy l)) = (range w.length).image (cell (fx w) y) := by
    refine image_congr fun i hi => ?_
    have hi' : i < l.length := by rw [hlen]; exact mem_range.1 hi
    simp only [cell]
    rw [fy_lt hi']; simp [l]
  rw [this]; exact hy

/-- every finite set of cells in nonnegative columns has a listing -/
theorem exists_listing (N : ℕ) : ∀ A : Finset (ℤ × ℤ), A.card = N →
    (∀ c ∈ A, Even (c.1 + c.2)) → (∀ c ∈ A, 0 ≤ c.1) → ∃ l, Good l ∧ cells l = A := by
  induction N with
  | zero => intro A hA _ _; exact ⟨[], List.Pairwise.nil, by rw [card_eq_zero.1 hA]; rfl⟩
  | succ N ih =>
    intro A hA he hpos
    obtain ⟨q, hq, hmax⟩ := A.exists_max_image (fun q => q.2) (card_pos.1 (by omega))
    obtain ⟨l, h1, h2⟩ := ih (A.erase q) (by rw [card_erase_of_mem hq, hA]; rfl)
      (fun c hc => he c (mem_of_mem_erase hc)) (fun c hc => hpos c (mem_of_mem_erase hc))
    have hqe : emb (q.1.toNat, q.2) = q := by
      have := hpos q hq
      exact Prod.ext (by simp [emb, this]) rfl
    refine ⟨(q.1.toNat, q.2) :: l, List.pairwise_cons.2 ⟨fun r hr h3 h4 => ?_, h1⟩, ?_⟩
    · rw [← mem_cells, h2, mem_erase] at hr
      have l1 := hmax _ hr.2
      obtain ⟨a, ha⟩ := he _ hr.2
      obtain ⟨b, hb⟩ := he q hq
      have := hpos q hq
      by_contra hlt
      simp only [emb] at l1 ha hr hlt h3 h4
      apply hr.1
      have e2 : r.2 = q.2 := by omega
      exact Prod.ext (by simp only; omega) e2
    · have : cells ((q.1.toNat, q.2) :: l) = insert (emb (q.1.toNat, q.2)) (cells l) := by
        simp [cells]
      rw [this, hqe, h2, insert_erase hq]

/-- the columns of a multi-directed animal form an interval -/
theorem _root_.OMA.S_mo_453695_c2.MultiDirected.conn {A : Finset (ℤ × ℤ)} (h : MultiDirected A) :
    ∀ a ∈ A, ∀ b ∈ A, ∀ c, a.1 ≤ c → c ≤ b.1 → ∃ e ∈ A, e.1 = c := by
  have dir : ∀ (s : ℤ × ℤ) (D : Finset (ℤ × ℤ)), IsDirected s D → ∀ a ∈ D, ∀ c,
      (s.1 ≤ c ∧ c ≤ a.1) ∨ (a.1 ≤ c ∧ c ≤ s.1) → ∃ e ∈ D, e.1 = c := by
    intro s D hD a ha
    have := hD.2.2 a ha
    clear ha
    induction this with
    | refl => intro c hc; exact ⟨s, hD.1, by omega⟩
    | @tail b d _ h2 ih =>
      intro c hc
      by_cases hd : d.1 = c
      · exact ⟨d, h2.2, hd⟩
      · have := abs_le.1 h2.1.le.2
        exact ih c (by omega)
  induction h with
  | @directed s D hD =>
    intro a ha b hb c h1 h2
    rcases le_total s.1 c with h | h
    · exact dir s D hD b hb c (Or.inl ⟨h, h2⟩)
    · exact dir s D hD a ha c (Or.inr ⟨h1, h⟩)
  | @push s U D hU hD _ touch _ ih =>
    have dc : ∀ a ∈ D, ∀ b ∈ D, ∀ c, a.1 ≤ c → c ≤ b.1 → ∃ e ∈ D, e.1 = c := by
      intro a ha b hb c h1 h2
      rcases le_total s.1 c with h | h
      · exact dir s D hD b hb c (Or.inl ⟨h, h2⟩)
      · exact dir s D hD a ha c (Or.inr ⟨h1, h⟩)
    obtain ⟨u, hu, d, hd, h⟩ := touch
    have hn := abs_le.1 h.le.2
    have iU : ∀ c, (∃ e ∈ U, e.1 = c) → ∃ e ∈ U ∪ D, e.1 = c := fun c ⟨e, he, h⟩ =>
      ⟨e, mem_union_left _ he, h⟩
    have iD : ∀ c, (∃ e ∈ D, e.1 = c) → ∃ e ∈ U ∪ D, e.1 = c := fun c ⟨e, he, h⟩ =>
      ⟨e, mem_union_right _ he, h⟩
    intro a ha b hb c h1 h2
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact iU c (ih a ha b hb c h1 h2)
    · by_cases hc : c ≤ u.1
      · exact iU c (ih a ha u hu c h1 hc)
      · exact iD c (dc d hd b hb c (by omega) h2)
    · by_cases hc : c ≤ d.1
      · exact iD c (dc a ha d hd c h1 hc)
      · exact iU c (ih u hu b hb c (by omega) h2)
    · exact iD c (dc a ha b hb c h1 h2)

/-- every multi-directed animal has a translate which is read by a connected word -/
theorem exists_word {A : Finset (ℤ × ℤ)} (hA : MultiDirected A) :
    ∃ t : ℤ × ℤ, Even (t.1 + t.2) ∧ ∃ l, Good l ∧ cells l = A.image (· + t) ∧
      0 ∈ l.map Prod.fst ∧ ∀ i, i + 1 ∈ l.map Prod.fst → i ∈ l.map Prod.fst := by
  obtain ⟨a, ha, hmin⟩ := A.exists_min_image (fun q => q.1) hA.nonempty
  have ht : Even (((-a.1, a.1) : ℤ × ℤ).1 + ((-a.1, a.1) : ℤ × ℤ).2) := ⟨0, by simp⟩
  have hB := hA.shift ht
  have hpos : ∀ c ∈ A.image (· + ((-a.1, a.1) : ℤ × ℤ)), 0 ≤ c.1 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    have := hmin d hd
    simpa using this
  obtain ⟨l, h1, h2⟩ := exists_listing _ _ rfl hB.even hpos
  have mem : ∀ i : ℕ, i ∈ l.map Prod.fst ↔ ∃ c ∈ A.image (· + ((-a.1, a.1) : ℤ × ℤ)), c.1 = i := by
    intro i
    rw [← h2, List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨emb c, mem_cells.2 hc, rfl⟩
    · rintro ⟨c, hc, h⟩
      rw [cells, List.mem_toFinset, List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      exact ⟨d, hd, by simpa [emb] using h⟩
  have h0 : ∃ c ∈ A.image (· + ((-a.1, a.1) : ℤ × ℤ)), c.1 = (0 : ℕ) :=
    ⟨_, mem_image_of_mem _ ha, by simp⟩
  refine ⟨_, ht, l, h1, h2, (mem 0).2 h0, fun i hi => ?_⟩
  obtain ⟨c, hc, h3⟩ := (mem _).1 hi
  obtain ⟨d, hd, h4⟩ := h0
  exact (mem i).2 (hB.conn d hd c hc i (by rw [h4]; push_cast; omega) (by rw [h3]; push_cast; omega))

/-- translates have the same interleavings -/
theorem proj_of_translate {l l' : List (ℕ × ℤ)} (h : Good l) (h' : Good l')
    (h0 : 0 ∈ l.map Prod.fst) (h0' : 0 ∈ l'.map Prod.fst) {t : ℤ × ℤ}
    (e : cells l' = (cells l).image (· + t)) :
    proj (l.map Prod.fst) = proj (l'.map Prod.fst) := by
  have mem' : ∀ c, c ∈ cells l' ↔ ∃ d ∈ l, emb d + t = c := by
    intro c
    rw [e, mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rw [cells, List.mem_toFinset, List.mem_map] at hd
      obtain ⟨d, hd, rfl⟩ := hd
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨_, mem_cells.2 hd, rfl⟩
  have nn : ∀ c ∈ cells l', 0 ≤ c.1 := by
    intro c hc
    rw [cells, List.mem_toFinset, List.mem_map] at hc
    obtain ⟨d, _, rfl⟩ := hc
    simp [emb]
  have t0 : t.1 = 0 := by
    rw [List.mem_map] at h0 h0'
    obtain ⟨c, hc, hc0⟩ := h0
    obtain ⟨c', hc', hc0'⟩ := h0'
    have h1 := nn _ ((mem' _).2 ⟨c, hc, rfl⟩)
    obtain ⟨d, _, h2⟩ := (mem' _).1 (mem_cells.2 hc')
    have h3 := congrArg Prod.fst h2
    simp only [emb, Prod.fst_add, hc0, hc0'] at h1 h3
    push_cast at h1 h3
    omega
  have hg : Good (l.map (fun c => (c.1, c.2 + t.2))) := by
    rw [Good, List.pairwise_map]
    exact h.imp fun hab h1 h2 => by have := hab h1 h2; simp only; omega
  have hc : cells (l.map (fun c => (c.1, c.2 + t.2))) = cells l' := by
    ext c
    rw [mem', cells, List.mem_toFinset, List.mem_map]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨d, hd, Prod.ext (by simp [emb, t0]) (by simp [emb])⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, ⟨d, hd, rfl⟩, Prod.ext (by simp [emb, t0]) (by simp [emb])⟩
  have := proj_of_cells hg h' hc
  rw [← this, List.map_map]
  rfl

theorem translates_eq {A : Finset (ℤ × ℤ)} {t : ℤ × ℤ} (ht : Even (t.1 + t.2)) :
    translates (A.image (· + t)) = translates A := by
  ext B
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨t + s, ?_, ?_⟩
    · have := ht.add hs
      rw [Prod.fst_add, Prod.snd_add, add_add_add_comm]; exact this
    · rw [image_image]; exact image_congr fun c _ => by simp [add_assoc]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s - t, ?_, ?_⟩
    · have := hs.sub ht
      rw [Prod.fst_sub, Prod.snd_sub]
      rw [show s.1 - t.1 + (s.2 - t.2) = s.1 + s.2 - (t.1 + t.2) by ring]; exact this
    · rw [image_image]; exact image_congr fun c _ => by simp

theorem self_mem_translates (A : Finset (ℤ × ℤ)) : A ∈ translates A :=
  ⟨0, by simp, by simp⟩

/-- The interleavings of the translates of an animal. -/
def Rel (n : ℕ) (C : Set (Finset (ℤ × ℤ))) (P : ℕ → List Bool) : Prop :=
  ∃ l, Good l ∧ l.length = n ∧ MultiDirected (cells l) ∧ C = translates (cells l) ∧
    0 ∈ l.map Prod.fst ∧ (∀ i, i + 1 ∈ l.map Prod.fst → i ∈ l.map Prod.fst) ∧
    P = proj (l.map Prod.fst)

theorem ncard_eq {n : ℕ} (hn : 1 ≤ n) : a₂ n = (proj '' ⋃ c ∈ Icc 1 n, Wd n c).ncard := by
  classical
  have memW : ∀ w : List ℕ, w ∈ (⋃ c ∈ Icc 1 n, Wd n c) ↔
      w.length = n ∧ 0 ∈ w ∧ ∀ i, i + 1 ∈ w → i ∈ w := by
    intro w
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨c, hc, h1, h2, h3⟩
      rw [mem_Icc] at hc
      exact ⟨h1, List.count_pos_iff.1 (by omega), h3⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : 0 < w.count 0 := List.count_pos_iff.2 h2
      have h5 : w.count 0 ≤ w.length := List.count_le_length
      exact ⟨w.count 0, by rw [mem_Icc]; omega, h1, rfl, h3⟩
  have left : ∀ C ∈ {C : Set (Finset (ℤ × ℤ)) | ∃ A, MultiDirected A ∧ A.card = n ∧
      C = translates A}, ∃ P, Rel n C P := by
    rintro C ⟨A, hA, hc, rfl⟩
    obtain ⟨t, ht, l, h1, h2, h3, h4⟩ := exists_word hA
    refine ⟨_, l, h1, ?_, h2 ▸ hA.shift ht, by rw [h2, translates_eq ht], h3, h4, rfl⟩
    rw [← good_card h1, h2, card_image_of_injective _ (add_left_injective t), hc]
  have right : ∀ P ∈ proj '' ⋃ c ∈ Icc 1 n, Wd n c, ∃ C, Rel n C P := by
    rintro P ⟨w, hw, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (memW w).1 hw
    obtain ⟨l, h4, h5, h6⟩ := exists_animal h2 h3
    subst h5
    exact ⟨_, l, h4, by simpa using h1, h6, rfl, h2, h3, rfl⟩
  have relW : ∀ C P, Rel n C P → P ∈ proj '' ⋃ c ∈ Icc 1 n, Wd n c := by
    rintro C P ⟨l, _, h2, _, _, h5, h6, rfl⟩
    exact ⟨_, (memW _).2 ⟨by simpa using h2, h5, h6⟩, rfl⟩
  have relC : ∀ C P, Rel n C P → C ∈ {C : Set (Finset (ℤ × ℤ)) | ∃ A, MultiDirected A ∧
      A.card = n ∧ C = translates A} := by
    rintro C P ⟨l, h1, h2, h3, h4, _⟩
    exact ⟨_, h3, by rw [good_card h1, h2], h4⟩
  have fun1 : ∀ C P P', Rel n C P → Rel n C P' → P = P' := by
    rintro C P P' ⟨l, h1, _, _, h4, h5, _, rfl⟩ ⟨l', h1', _, _, h4', h5', _, rfl⟩
    have : cells l' ∈ translates (cells l) := by rw [← h4, h4']; exact self_mem_translates _
    obtain ⟨t, _, h⟩ := this
    exact proj_of_translate h1 h1' h5 h5' h
  have fun2 : ∀ C C' P, Rel n C P → Rel n C' P → C = C' := by
    rintro C C' P ⟨l, h1, _, h3, rfl, _, _, h7⟩ ⟨l', h1', _, h3', rfl, _, _, h7'⟩
    obtain ⟨t, ht, h⟩ := translate_of_proj h1 h1' h3 h3' (h7.symm.trans h7')
    rw [h, translates_eq ht]
  choose! F hF using left
  rw [a₂]
  refine Set.ncard_congr (fun C _ => F C) (fun C hC => relW _ _ (hF C hC))
    (fun C C' hC hC' h => ?_) (fun P hP => ?_)
  · have h1 := hF C hC
    rw [h] at h1
    exact fun2 _ _ _ h1 (hF C' hC')
  · obtain ⟨C, hC⟩ := right P hP
    have h1 := relC _ _ hC
    exact ⟨C, h1, fun1 _ _ _ (hF C h1) hC⟩

theorem a₂_eq {n : ℕ} (hn : 1 ≤ n) : a₂ n = ∑ j ∈ range n, L 2 (n - 1) j := by
  classical
  rw [ncard_eq hn]
  choose F hF1 hF2 using exists_cnt n
  have h2 : proj '' (⋃ c ∈ Icc 1 n, Wd n c) = ((Icc 1 n).biUnion F : Finset _) := by
    rw [coe_biUnion, Set.image_iUnion₂]
    simp only [hF1]
    rfl
  rw [h2, Set.ncard_coe_finset, card_biUnion]
  · rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun p hp => ?_
    simp only [Nat.add_sub_cancel, mem_range] at hp
    rw [hF2, cnt, if_neg (by omega), if_pos (by omega), show 1 + p - 1 = p by omega]
  · intro c _ d _ hne
    rw [Function.onFun, disjoint_left]
    intro P h3 h4
    rw [← mem_coe, hF1] at h3 h4
    obtain ⟨w, hw, rfl⟩ := h3
    obtain ⟨w', hw', h⟩ := h4
    apply hne
    rw [← hw.2.1, ← hw'.2.1, ← count_proj_false, ← count_proj_false, h]

theorem a₂_zero : a₂ 0 = 0 := by
  rw [a₂]
  have : {C : Set (Finset (ℤ × ℤ)) | ∃ A, MultiDirected A ∧ A.card = 0 ∧ C = translates A} = ∅ := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, hA, h0, _⟩
    have := card_pos.2 hA.nonempty
    omega
  rw [this, Set.ncard_empty]

end Counting

end MDA

theorem OMA.solution : type_of% @OMA.S_mo_453695_c2.main :=
  ⟨fun _ hn => MDA.L1_sum hn, fun _ hn => MDA.a₂_eq hn,
    ⟨MDA.sqrt_form, MDA.closed_form _ MDA.a₂_zero fun _ hn => MDA.a₂_eq hn⟩, MDA.L1_coeff⟩
