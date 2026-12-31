import OMAStatements.S_mo_429258_c2

open OMA.S_mo_429258_c2

namespace Mo429258C2Proof

private lemma int_not_between_zero_one (k : ℤ) (h0 : (0 : ℝ) < (k : ℝ)) (h1 : (k : ℝ) < 1) :
    False := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast h1
  omega

private lemma dirichlet_pigeonhole_pair (α : ℝ) (N : ℕ) (hN : 0 < N) {u v : ℕ}
    (huv : u < v) (hv : v ≤ N)
    (heq : ⌊(N : ℝ) * Int.fract ((u : ℝ) * α)⌋₊ = ⌊(N : ℝ) * Int.fract ((v : ℝ) * α)⌋₊) :
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (N : ℝ) := by
  refine ⟨v - u, ⌊(v : ℝ) * α⌋ - ⌊(u : ℝ) * α⌋, by omega, by omega, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff : ((v - u : ℕ) : ℝ) * α - ((⌊(v : ℝ) * α⌋ - ⌊(u : ℝ) * α⌋ : ℤ) : ℝ) =
      Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α) := by
    rw [Nat.cast_sub (le_of_lt huv), Int.cast_sub]
    simp only [Int.fract]
    ring
  rw [hdiff]
  set r : ℕ := ⌊(N : ℝ) * Int.fract ((u : ℝ) * α)⌋₊
  have hu_le : (r : ℝ) ≤ (N : ℝ) * Int.fract ((u : ℝ) * α) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
  have hu_lt : (N : ℝ) * Int.fract ((u : ℝ) * α) < (r : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hv_le : (r : ℝ) ≤ (N : ℝ) * Int.fract ((v : ℝ) * α) := by
    rw [heq]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
  have hv_lt : (N : ℝ) * Int.fract ((v : ℝ) * α) < (r : ℝ) + 1 := by
    rw [heq]
    exact Nat.lt_floor_add_one _
  rw [abs_lt]
  constructor
  · rw [← neg_div, div_lt_iff₀ hNpos]
    linarith
  · rw [lt_div_iff₀ hNpos]
    linarith

private lemma dirichlet_pigeonhole (α : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q ≤ N ∧ |(q : ℝ) * α - (p : ℝ)| < 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let bin : Fin (N + 1) → Fin N := fun k =>
    ⟨⌊(N : ℝ) * Int.fract ((k.val : ℝ) * α)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))]
      calc
        (N : ℝ) * Int.fract ((k.val : ℝ) * α) < (N : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (Int.fract_lt_one _) hNpos
        _ = (N : ℝ) := mul_one _⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by
    simp
  obtain ⟨i, j, hij, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hval : ⌊(N : ℝ) * Int.fract ((i.val : ℝ) * α)⌋₊ =
      ⌊(N : ℝ) * Int.fract ((j.val : ℝ) * α)⌋₊ :=
    congrArg Fin.val hbin
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact dirichlet_pigeonhole_pair α N hN hlt (Nat.lt_succ_iff.mp j.isLt) hval
  · exact dirichlet_pigeonhole_pair α N hN hgt (Nat.lt_succ_iff.mp i.isLt) hval.symm

private lemma irrational_exists_pos_linear_form (α : ℝ) (hα : Irrational α)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℤ, 0 < (a : ℝ) * α + (b : ℝ) ∧ (a : ℝ) * α + (b : ℝ) < ε := by
  let N : ℕ := ⌊1 / ε⌋₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hinv_lt : 1 / (N : ℝ) < ε := by
    have hlt : 1 / ε < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (1 / ε)
    rw [div_lt_iff₀ hNpos]
    have h1 : 1 < ε * (N : ℝ) := by
      have h2 := (div_lt_iff₀ hε).mp hlt
      linarith
    linarith
  obtain ⟨q, p, hq1, _, hbound⟩ := dirichlet_pigeonhole α N hN
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_eps : |(q : ℝ) * α - (p : ℝ)| < ε := lt_trans hbound hinv_lt
  have hne : (q : ℝ) * α - (p : ℝ) ≠ 0 := by
    intro h0
    apply hα
    refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
    push_cast
    have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
    field_simp
    linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨-(q : ℤ), p, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      have habs : |(q : ℝ) * α - (p : ℝ)| = -((q : ℝ) * α - (p : ℝ)) := abs_of_neg hneg
      linarith
  · refine ⟨(q : ℤ), -p, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      have habs : |(q : ℝ) * α - (p : ℝ)| = (q : ℝ) * α - (p : ℝ) := abs_of_pos hpos
      linarith

private lemma irrational_mul_rat_ne_zero {α : ℝ} (hα : Irrational α)
    {p : ℤ} {q : ℕ} (hp : p ≠ 0) (hq : 0 < q) :
    Irrational (((p : ℝ) / (q : ℝ)) * α) := by
  rintro ⟨r, hr⟩
  apply hα
  refine ⟨r * (q : ℚ) / (p : ℚ), ?_⟩
  have hp' : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast at hr ⊢
  field_simp at hr ⊢
  linarith

private lemma a_ne_zero_of_forms {α : ℝ} {a b : ℕ → ℤ}
    (h : ∀ n : ℕ, 0 < (a n : ℝ) * α + (b n : ℝ) ∧
      (a n : ℝ) * α + (b n : ℝ) < 1 / (n.factorial : ℝ))
    (n : ℕ) : a n ≠ 0 := by
  intro ha
  have hn := h n
  rw [ha, Int.cast_zero, zero_mul, zero_add] at hn
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hle : 1 / (n.factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hfac (by positivity)
  exact int_not_between_zero_one (b n) hn.1 (lt_of_lt_of_le hn.2 hle)

private lemma clause1b :
    ∀ (x : ℝ) (a b : ℕ → ℤ),
      (∀ n : ℕ, 0 < (a n : ℝ) * x * Real.pi + (b n : ℝ) ∧
        (a n : ℝ) * x * Real.pi + (b n : ℝ) < 1 / (n.factorial : ℝ)) →
      Irrational (x * Real.pi) := by
  intro x a b h
  rintro ⟨r, hr⟩
  let s : ℕ := r.den
  let m : ℤ := r.num
  have hs_pos : 0 < s := r.pos
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hrat : x * Real.pi = (m : ℝ) / (s : ℝ) := by
    rw [← hr, Rat.cast_def]
  let n : ℕ := s + 1
  have hn := h n
  let I : ℤ := a n * m + (s : ℤ) * b n
  have hI_eq : (I : ℝ) = (s : ℝ) * ((a n : ℝ) * x * Real.pi + (b n : ℝ)) := by
    have hs_ne : (s : ℝ) ≠ 0 := hs_pos_r.ne'
    dsimp only [I]
    rw [mul_assoc, hrat]
    push_cast
    field_simp
  have hI_pos : (0 : ℝ) < (I : ℝ) := by
    rw [hI_eq]
    exact mul_pos hs_pos_r hn.1
  have hI_lt : (I : ℝ) < 1 := by
    rw [hI_eq]
    have hlt_fac : (s : ℝ) < (n.factorial : ℝ) := by
      have h1 : s < n := Nat.lt_succ_self s
      have h2 : n ≤ n.factorial := Nat.self_le_factorial n
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc
      (s : ℝ) * ((a n : ℝ) * x * Real.pi + (b n : ℝ))
          < (s : ℝ) * (1 / (n.factorial : ℝ)) := mul_lt_mul_of_pos_left hn.2 hs_pos_r
      _ = (s : ℝ) / (n.factorial : ℝ) := by ring
      _ < 1 := (div_lt_one hfac_pos).mpr hlt_fac
  exact int_not_between_zero_one I hI_pos hI_lt

private lemma clause1c :
    ∀ (p : ℤ) (q : ℕ), p ≠ 0 → 0 < q →
      ∃ a b : ℕ → ℤ,
        (∀ n : ℕ, 0 < (a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ) ∧
          (a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ) < 1 / (n.factorial : ℝ)) ∧
        (∀ n : ℕ, 1 ≤ n → a n ≠ 0) := by
  intro p q hp hq
  let α : ℝ := ((p : ℝ) / (q : ℝ)) * Real.pi
  have hα : Irrational α := irrational_mul_rat_ne_zero irrational_pi hp hq
  have hex : ∀ n : ℕ, ∃ ab : ℤ × ℤ,
      0 < (ab.1 : ℝ) * α + (ab.2 : ℝ) ∧ (ab.1 : ℝ) * α + (ab.2 : ℝ) < 1 / (n.factorial : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n.factorial : ℝ) := by
      exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
    obtain ⟨a, b, h1, h2⟩ := irrational_exists_pos_linear_form α hα (1 / (n.factorial : ℝ)) hpos
    exact ⟨(a, b), h1, h2⟩
  let a : ℕ → ℤ := fun n => (Classical.choose (hex n)).1
  let b : ℕ → ℤ := fun n => (Classical.choose (hex n)).2
  have hab : ∀ n : ℕ, 0 < (a n : ℝ) * α + (b n : ℝ) ∧
      (a n : ℝ) * α + (b n : ℝ) < 1 / (n.factorial : ℝ) := fun n =>
    Classical.choose_spec (hex n)
  refine ⟨a, b, ?_, ?_⟩
  · intro n
    have hn := hab n
    simpa only [α, mul_assoc] using hn
  · intro n _
    exact a_ne_zero_of_forms hab n

private lemma clause1a :
    ¬ (∀ x : ℝ,
      (∀ n : ℕ, ∃ a b : ℤ, 0 < (a : ℝ) * x * Real.pi + b ∧
        (a : ℝ) * x * Real.pi + b < 1 / (n.factorial : ℝ)) → Irrational x) := by
  intro H
  obtain ⟨a, b, hab, _⟩ := clause1c 1 1 (by norm_num) (by norm_num)
  have hirr : Irrational (1 : ℝ) := by
    apply H 1
    intro n
    refine ⟨a n, b n, ?_⟩
    have hn := hab n
    simpa using hn
  exact hirr ⟨1, by simp⟩

-- Part 2: Leibniz series, integral remainder, Kummer-Legendre divisibility, and divergence

private lemma odd_dvd_lcmUpTo (m k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
    2 * k + 1 ∣ lcmUpTo m := by
  have hlt : k < m + 1 := Finset.mem_range.mp hk
  have hmem : 2 * k + 1 ∈ Finset.Icc 1 (2 * m + 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact Finset.dvd_lcm hmem

private lemma lcmUpTo_pos (m : ℕ) : 0 < lcmUpTo m := by
  refine Nat.pos_of_ne_zero ?_
  rw [lcmUpTo, Finset.lcm_ne_zero_iff]
  intro x hx
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  simpa using (show x ≠ 0 by omega)

private lemma clause2a :
    ∀ (m : ℕ) (a b p : ℤ) (q : ℕ),
      ∃ I : ℤ,
        (I : ℝ) = (lcmUpTo m : ℝ) * (4 * (a : ℝ) * (p : ℝ) * leibnizSum m + (q : ℝ) * (b : ℝ)) ∧
        (q ≠ 0 →
          (I : ℝ) =
            (q : ℝ) * (lcmUpTo m : ℝ) * ((a : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b : ℝ)) +
            (lcmUpTo m : ℝ) * (a : ℝ) * (p : ℝ) * (4 * leibnizSum m - Real.pi)) := by
  intro m a b p q
  let c : ℕ → ℕ := fun k => lcmUpTo m / (2 * k + 1)
  let S : ℤ := ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (c k : ℤ)
  let I : ℤ := 4 * a * p * S + (q : ℤ) * (lcmUpTo m : ℤ) * b
  have hS : (S : ℝ) = (lcmUpTo m : ℝ) * leibnizSum m := by
    rw [leibnizSum, Finset.mul_sum]
    dsimp only [S]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hdvd : 2 * k + 1 ∣ lcmUpTo m := odd_dvd_lcmUpTo m k hk
    have hmul : c k * (2 * k + 1) = lcmUpTo m := Nat.div_mul_cancel hdvd
    have hmulR : (c k : ℝ) * (2 * (k : ℝ) + 1) = (lcmUpTo m : ℝ) := by
      exact_mod_cast hmul
    have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [← hmulR]
    field_simp
  have hI : (I : ℝ) = (lcmUpTo m : ℝ) *
      (4 * (a : ℝ) * (p : ℝ) * leibnizSum m + (q : ℝ) * (b : ℝ)) := by
    dsimp only [I]
    push_cast
    rw [hS]
    ring
  refine ⟨I, hI, ?_⟩
  intro hq
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [hI]
  field_simp
  ring

private lemma leibniz_integrand_identity (m : ℕ) (t : ℝ) :
    1 / (1 + t ^ 2) - ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * t ^ (2 * k) =
      (-1 : ℝ) ^ (m + 1) * (t ^ (2 * m + 2) / (1 + t ^ 2)) := by
  have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  induction m with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, mul_one, zero_add,
      pow_one]
    field_simp
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    field_simp
    ring

private lemma clause2b :
    ∀ m : ℕ,
      (-1 : ℝ) ^ (m + 1) * (Real.pi - 4 * leibnizSum m) =
        4 * ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) ∧
      2 / (2 * (m : ℝ) + 3) ≤ |Real.pi - 4 * leibnizSum m| ∧
      |Real.pi - 4 * leibnizSum m| ≤ 4 / (2 * (m : ℝ) + 3) := by
  intro m
  have hcont_inv : Continuous (fun t : ℝ => 1 / (1 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have hcont_rem : Continuous (fun t : ℝ => t ^ (2 * m + 2) / (1 + t ^ 2)) :=
    (continuous_pow (2 * m + 2)).div (continuous_const.add (continuous_pow 2))
      (fun t => by positivity)
  have hint_inv : IntervalIntegrable (fun t : ℝ => 1 / (1 + t ^ 2)) MeasureTheory.volume 0 1 :=
    hcont_inv.intervalIntegrable 0 1
  have hint_term : ∀ k : ℕ,
      IntervalIntegrable (fun t : ℝ => (-1 : ℝ) ^ k * t ^ (2 * k)) MeasureTheory.volume 0 1 :=
    fun k => (continuous_const.mul (continuous_pow (2 * k))).intervalIntegrable 0 1
  have hint_sum :
      IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * t ^ (2 * k))
        MeasureTheory.volume 0 1 :=
    (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_pow (2 * k))).intervalIntegrable 0 1
  have hint_rem :
      IntervalIntegrable (fun t : ℝ => t ^ (2 * m + 2) / (1 + t ^ 2)) MeasureTheory.volume 0 1 :=
    hcont_rem.intervalIntegrable 0 1
  have h_atan : ∫ t in (0 : ℝ)..1, (1 : ℝ) / (1 + t ^ 2) = Real.pi / 4 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt Real.arctan ((1 : ℝ) / (1 + t ^ 2)) t := by
      intro t _
      simpa [one_div] using Real.hasDerivAt_arctan t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv,
      Real.arctan_one, Real.arctan_zero, sub_zero]
  have h_sum_int :
      ∫ t in (0 : ℝ)..1, (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) =
        leibnizSum m := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => hint_term k)]
    rw [leibnizSum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_pow (2 * k)]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero (2 * k)), sub_zero]
    push_cast
    ring
  have h_eq_int :
      Real.pi / 4 - leibnizSum m =
        (-1 : ℝ) ^ (m + 1) * ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) := by
    have hcongr :
        ∫ t in (0 : ℝ)..1,
          (1 / (1 + t ^ 2) - ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) =
        ∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ (m + 1) * (t ^ (2 * m + 2) / (1 + t ^ 2)) :=
      intervalIntegral.integral_congr (fun t _ => leibniz_integrand_identity m t)
    rw [intervalIntegral.integral_sub hint_inv hint_sum, h_atan, h_sum_int,
      intervalIntegral.integral_const_mul] at hcongr
    exact hcongr
  have h_sign_sq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← sq, ← pow_mul, mul_comm (m + 1) 2, pow_mul]
    norm_num
  have h_ident : (-1 : ℝ) ^ (m + 1) * (Real.pi - 4 * leibnizSum m) =
      4 * ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) := by
    have h4 : Real.pi - 4 * leibnizSum m =
        4 * ((-1 : ℝ) ^ (m + 1) * ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2)) := by
      linarith [h_eq_int]
    rw [h4]
    calc
      (-1 : ℝ) ^ (m + 1) *
          (4 * ((-1 : ℝ) ^ (m + 1) * ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2)))
          = 4 * (((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) *
              ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2)) := by ring
      _ = 4 * ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) := by rw [h_sign_sq, one_mul]
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t ht => by
      have ht0 : 0 ≤ t := ht.1
      positivity)
  have habs_eq : |Real.pi - 4 * leibnizSum m| =
      4 * ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) := by
    have h1 : |(-1 : ℝ) ^ (m + 1) * (Real.pi - 4 * leibnizSum m)| =
        |Real.pi - 4 * leibnizSum m| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, h_ident, abs_of_nonneg (by linarith)]
  have hint_pow : ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) = 1 / (2 * (m : ℝ) + 3) := by
    rw [integral_pow (2 * m + 2)]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero (2 * m + 2)), sub_zero]
    push_cast
    ring
  have hint_lower :
      (1 : ℝ) / (2 * (2 * (m : ℝ) + 3)) ≤ ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) := by
    have hmono :
        ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / 2 ≤
          ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((continuous_pow (2 * m + 2)).div_const 2).intervalIntegrable 0 1) hint_rem ?_
      intro t ht
      have hden_le : 1 + t ^ 2 ≤ 2 := by nlinarith [ht.1, ht.2]
      have hden_pos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      exact div_le_div_of_nonneg_left (pow_nonneg ht.1 _) hden_pos hden_le
    have hhalf : ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / 2 =
        1 / (2 * (2 * (m : ℝ) + 3)) := by
      rw [intervalIntegral.integral_div, hint_pow, div_div, mul_comm (2 * (m : ℝ) + 3) 2]
    linarith
  have hint_upper :
      ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) ≤ 1 / (2 * (m : ℝ) + 3) := by
    have hmono :
        ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) / (1 + t ^ 2) ≤
          ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint_rem
        ((continuous_pow (2 * m + 2)).intervalIntegrable 0 1) ?_
      intro t ht
      have hden_ge : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [ht.1]
      exact div_le_self (pow_nonneg ht.1 _) hden_ge
    linarith [hint_pow]
  refine ⟨h_ident, ?_, ?_⟩
  · rw [habs_eq]
    have h4 : 2 / (2 * (m : ℝ) + 3) = 4 * (1 / (2 * (2 * (m : ℝ) + 3))) := by
      rw [one_div, mul_inv, ← mul_assoc]
      ring
    linarith
  · rw [habs_eq]
    have h4 : 4 / (2 * (m : ℝ) + 3) = 4 * (1 / (2 * (m : ℝ) + 3)) := by ring
    linarith

private lemma nat_div_two_mul_le (m d : ℕ) (hd : 0 < d) :
    2 * m / d ≤ 2 * (m / d) + 1 := by
  have hmod : m % d < d := Nat.mod_lt m hd
  have hdm : d * (m / d) + m % d = m := Nat.div_add_mod m d
  have hlt : 2 * m < (2 * (m / d) + 2) * d := by nlinarith
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr hlt)

private lemma choose_dvd_lcmUpTo (m : ℕ) : Nat.choose (2 * m) m ∣ lcmUpTo m := by
  cases m with
  | zero =>
    simp [lcmUpTo]
  | succ m' =>
    let m : ℕ := m' + 1
    have hm : 1 ≤ m := Nat.succ_pos m'
    have hch_ne : Nat.choose (2 * m) m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hlcm_ne : lcmUpTo m ≠ 0 := (lcmUpTo_pos m).ne'
    rw [← Nat.factorization_le_iff_dvd hch_ne hlcm_ne]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      let L : ℕ := Nat.log p (2 * m)
      have hfac_eq :
          (Nat.choose (2 * m) m).factorization p + m.factorial.factorization p +
            m.factorial.factorization p = (2 * m).factorial.factorization p := by
        have hmul : Nat.choose (2 * m) m * m.factorial * m.factorial = (2 * m).factorial := by
          have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
          have hsub : 2 * m - m = m := by omega
          simpa [hsub] using h
        rw [← hmul,
          Nat.factorization_mul (mul_ne_zero hch_ne (Nat.factorial_ne_zero m))
            (Nat.factorial_ne_zero m),
          Nat.factorization_mul hch_ne (Nat.factorial_ne_zero m)]
        simp
      have h2m_leg :
          (2 * m).factorial.factorization p =
            ∑ i ∈ Finset.Ico 1 (L + 1), (2 * m) / p ^ i := by
        rw [Nat.factorization_def _ hp, padicValNat_factorial (Nat.lt_succ_self L)]
      have hm_leg :
          m.factorial.factorization p =
            ∑ i ∈ Finset.Ico 1 (L + 1), m / p ^ i := by
        have hlog_le : Nat.log p m < L + 1 :=
          Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
        rw [Nat.factorization_def _ hp, padicValNat_factorial hlog_le]
      have hsum_le :
          (2 * m).factorial.factorization p ≤ 2 * m.factorial.factorization p + L := by
        rw [h2m_leg, hm_leg]
        calc
          ∑ i ∈ Finset.Ico 1 (L + 1), (2 * m) / p ^ i
              ≤ ∑ i ∈ Finset.Ico 1 (L + 1), (2 * (m / p ^ i) + 1) := by
                refine Finset.sum_le_sum ?_
                intro i _
                exact nat_div_two_mul_le m (p ^ i) (pow_pos hp.pos i)
          _ = 2 * (∑ i ∈ Finset.Ico 1 (L + 1), m / p ^ i) + (Finset.Ico 1 (L + 1)).card := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
                  mul_one]
          _ = 2 * (∑ i ∈ Finset.Ico 1 (L + 1), m / p ^ i) + L := by
                simp
      have he_le : (Nat.choose (2 * m) m).factorization p ≤ L := by omega
      have hpow_le : p ^ ((Nat.choose (2 * m) m).factorization p) ≤ 2 * m + 1 := by
        calc
          p ^ ((Nat.choose (2 * m) m).factorization p)
              ≤ p ^ L := Nat.pow_le_pow_right hp.pos he_le
          _ ≤ 2 * m := Nat.pow_log_le_self p (by omega)
          _ ≤ 2 * m + 1 := by omega
      have hpow_mem : p ^ ((Nat.choose (2 * m) m).factorization p) ∈ Finset.Icc 1 (2 * m + 1) :=
        Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, hpow_le⟩
      have hpow_dvd : p ^ ((Nat.choose (2 * m) m).factorization p) ∣ lcmUpTo m :=
        Finset.dvd_lcm hpow_mem
      exact (hp.pow_dvd_iff_le_factorization hlcm_ne).mp hpow_dvd
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

private lemma clause2c :
    ∀ m : ℕ,
      Nat.choose (2 * m) m ∣ lcmUpTo m ∧
      2 * (4 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) ≤
        (lcmUpTo m : ℝ) * |Real.pi - 4 * leibnizSum m| ∧
      (1 ≤ m →
        4 * (m : ℝ) * (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 3) ≤
          (lcmUpTo m : ℝ) * |Real.pi - 4 * leibnizSum m|) := by
  intro m
  have hdvd : Nat.choose (2 * m) m ∣ lcmUpTo m := choose_dvd_lcmUpTo m
  have hleib : 2 / (2 * (m : ℝ) + 3) ≤ |Real.pi - 4 * leibnizSum m| := (clause2b m).2.1
  have hlcm_pos : 0 < lcmUpTo m := lcmUpTo_pos m
  refine ⟨hdvd, ?_, ?_⟩
  · have h4_le : 4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
      have hpow : 4 ^ m = 2 ^ (2 * m) := by
        rw [pow_mul]
        norm_num
      rw [hpow, ← Nat.sum_range_choose (2 * m)]
      calc
        ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
            ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
              refine Finset.sum_le_sum ?_
              intro k _
              have hmid := Nat.choose_le_middle k (2 * m)
              have hdiv : 2 * m / 2 = m := by omega
              simpa [hdiv] using hmid
        _ = (2 * m + 1) * Nat.choose (2 * m) m := by
              simp
    have hch_le : Nat.choose (2 * m) m ≤ lcmUpTo m := Nat.le_of_dvd hlcm_pos hdvd
    have hlcm_ge : (4 : ℝ) ^ m / (2 * (m : ℝ) + 1) ≤ (lcmUpTo m : ℝ) := by
      have h1 : (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * (lcmUpTo m : ℝ) := by
        have hnat : 4 ^ m ≤ (2 * m + 1) * lcmUpTo m :=
          le_trans h4_le (Nat.mul_le_mul_left _ hch_le)
        exact_mod_cast hnat
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)).mpr (by linarith)
    calc
      2 * (4 : ℝ) ^ m / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))
          = ((4 : ℝ) ^ m / (2 * (m : ℝ) + 1)) * (2 / (2 * (m : ℝ) + 3)) := by
            rw [div_mul_div_comm, mul_comm ((4 : ℝ) ^ m) 2]
      _ ≤ (lcmUpTo m : ℝ) * |Real.pi - 4 * leibnizSum m| :=
          mul_le_mul hlcm_ge hleib (by positivity) (Nat.cast_nonneg _)
  · intro hm
    have h2m_dvd : 2 * m ∣ lcmUpTo m :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h2m1_dvd : 2 * m + 1 ∣ lcmUpTo m :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcop : Nat.Coprime (2 * m) (2 * m + 1) := by
      simp [Nat.coprime_self_add_right]
    have hprod_dvd : (2 * m) * (2 * m + 1) ∣ lcmUpTo m :=
      hcop.mul_dvd_of_dvd_of_dvd h2m_dvd h2m1_dvd
    have hlcm_ge : (2 * (m : ℝ)) * (2 * (m : ℝ) + 1) ≤ (lcmUpTo m : ℝ) := by
      have hnat : (2 * m) * (2 * m + 1) ≤ lcmUpTo m := Nat.le_of_dvd hlcm_pos hprod_dvd
      exact_mod_cast hnat
    calc
      4 * (m : ℝ) * (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 3)
          = (2 * (m : ℝ) * (2 * (m : ℝ) + 1)) * (2 / (2 * (m : ℝ) + 3)) := by ring
      _ ≤ (lcmUpTo m : ℝ) * |Real.pi - 4 * leibnizSum m| :=
          mul_le_mul hlcm_ge hleib (by positivity) (Nat.cast_nonneg _)

private lemma clause2d :
    ∀ (p : ℤ) (q : ℕ) (a b : ℕ → ℤ) (m : ℕ → ℕ),
      p ≠ 0 → 0 < q →
      (∀ n : ℕ, 0 < (a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ) ∧
        (a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ) < 1 / (n.factorial : ℝ)) →
      Filter.Tendsto m Filter.atTop Filter.atTop →
      (∀ n : ℕ, 1 ≤ n → a n ≠ 0) ∧
      Filter.Tendsto
        (fun n => |(lcmUpTo (m n) : ℝ) * (a n : ℝ) * (p : ℝ) * (4 * leibnizSum (m n) - Real.pi)|)
        Filter.atTop Filter.atTop ∧
      (Filter.Tendsto
        (fun n => (q : ℝ) * (lcmUpTo (m n) : ℝ) *
          ((a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ)))
        Filter.atTop (nhds 0) →
        Filter.Tendsto
          (fun n => |(lcmUpTo (m n) : ℝ) *
            (4 * (a n : ℝ) * (p : ℝ) * leibnizSum (m n) + (q : ℝ) * (b n : ℝ))|)
          Filter.atTop Filter.atTop) := by
  intro p q a b m hp hq hab hm
  have ha_ne : ∀ n : ℕ, a n ≠ 0 := by
    intro n
    have hab' : ∀ k : ℕ,
        0 < (a k : ℝ) * (((p : ℝ) / (q : ℝ)) * Real.pi) + (b k : ℝ) ∧
        (a k : ℝ) * (((p : ℝ) / (q : ℝ)) * Real.pi) + (b k : ℝ) < 1 / (k.factorial : ℝ) := by
      intro k
      simpa only [mul_assoc] using hab k
    exact a_ne_zero_of_forms hab' n
  have hp_ge : (1 : ℝ) ≤ |(p : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |p| := Int.one_le_abs hp
    exact_mod_cast h1
  have hdiv_err :
      Filter.Tendsto
        (fun n => |(lcmUpTo (m n) : ℝ) * (a n : ℝ) * (p : ℝ) * (4 * leibnizSum (m n) - Real.pi)|)
        Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    let M : ℕ := max 1 (Nat.ceil B + 1)
    obtain ⟨N0, hN0⟩ := (Filter.tendsto_atTop_atTop.mp hm) M
    refine ⟨N0, ?_⟩
    intro n hn
    have hmn : M ≤ m n := hN0 n hn
    have hm1 : 1 ≤ m n := le_trans (le_max_left _ _) hmn
    have ha_ge : (1 : ℝ) ≤ |(a n : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |a n| := Int.one_le_abs (ha_ne n)
      exact_mod_cast h1
    have hlin := (clause2c (m n)).2.2 hm1
    have hmn_le : (m n : ℝ) ≤ 4 * (m n : ℝ) * (2 * (m n : ℝ) + 1) / (2 * (m n : ℝ) + 3) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m n : ℝ) + 3)]
      have hmn_nonneg : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hB_le : B ≤ (m n : ℝ) := by
      have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      have hM : (Nat.ceil B : ℝ) ≤ (M : ℝ) := by
        have hnat : Nat.ceil B ≤ M := le_trans (Nat.le_succ _) (le_max_right _ _)
        exact_mod_cast hnat
      have hmnR : (M : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hmn
      linarith
    have hprod_ge : (1 : ℝ) ≤ |(a n : ℝ)| * |(p : ℝ)| :=
      one_le_mul_of_one_le_of_one_le ha_ge hp_ge
    have hstep :
        (lcmUpTo (m n) : ℝ) * |Real.pi - 4 * leibnizSum (m n)| ≤
          |(lcmUpTo (m n) : ℝ) * (a n : ℝ) * (p : ℝ) * (4 * leibnizSum (m n) - Real.pi)| := by
      have habsL : |(lcmUpTo (m n) : ℝ)| = (lcmUpTo (m n) : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg (lcmUpTo (m n)))
      rw [abs_mul, abs_mul, abs_mul, habsL,
        abs_sub_comm (4 * leibnizSum (m n)) Real.pi]
      have hnonneg : 0 ≤ (lcmUpTo (m n) : ℝ) * |Real.pi - 4 * leibnizSum (m n)| :=
        mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      calc
        (lcmUpTo (m n) : ℝ) * |Real.pi - 4 * leibnizSum (m n)|
            = 1 * ((lcmUpTo (m n) : ℝ) * |Real.pi - 4 * leibnizSum (m n)|) := (one_mul _).symm
        _ ≤ (|(a n : ℝ)| * |(p : ℝ)|) *
              ((lcmUpTo (m n) : ℝ) * |Real.pi - 4 * leibnizSum (m n)|) :=
            mul_le_mul_of_nonneg_right hprod_ge hnonneg
        _ = (lcmUpTo (m n) : ℝ) * |(a n : ℝ)| * |(p : ℝ)| *
              |Real.pi - 4 * leibnizSum (m n)| := by ring
    linarith
  refine ⟨fun n _ => ha_ne n, hdiv_err, ?_⟩
  intro hsmall
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hsmall 1 (by norm_num)
  obtain ⟨N2, hN2⟩ := (Filter.tendsto_atTop_atTop.mp hdiv_err) (B + 1)
  refine ⟨max N1 N2, ?_⟩
  intro n hn
  have h1 : |(q : ℝ) * (lcmUpTo (m n) : ℝ) *
      ((a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ))| < 1 := by
    have hd := hN1 n (le_trans (le_max_left _ _) hn)
    simpa [Real.dist_eq] using hd
  have h2 : B + 1 ≤
      |(lcmUpTo (m n) : ℝ) * (a n : ℝ) * (p : ℝ) * (4 * leibnizSum (m n) - Real.pi)| :=
    hN2 n (le_trans (le_max_right _ _) hn)
  obtain ⟨I, hI1, hI2⟩ := clause2a (m n) (a n) (b n) p q
  have hdecomp :
      (lcmUpTo (m n) : ℝ) * (4 * (a n : ℝ) * (p : ℝ) * leibnizSum (m n) + (q : ℝ) * (b n : ℝ)) =
        (q : ℝ) * (lcmUpTo (m n) : ℝ) *
          ((a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ)) +
        (lcmUpTo (m n) : ℝ) * (a n : ℝ) * (p : ℝ) * (4 * leibnizSum (m n) - Real.pi) := by
    rw [← hI1, hI2 hq.ne']
  rw [hdecomp]
  set A : ℝ := (q : ℝ) * (lcmUpTo (m n) : ℝ) *
    ((a n : ℝ) * ((p : ℝ) / (q : ℝ)) * Real.pi + (b n : ℝ))
  set E : ℝ := (lcmUpTo (m n) : ℝ) * (a n : ℝ) * (p : ℝ) * (4 * leibnizSum (m n) - Real.pi)
  have htri : |E| ≤ |A + E| + |A| := by
    have h := abs_add_le (A + E) (-A)
    simpa [abs_neg] using h
  linarith

-- Part 3: Positive rational-approximation irrationality criterion and non-vacuous witness

private lemma clause3a :
    ∀ (x : ℝ) (a b P : ℕ → ℤ) (Q : ℕ → ℕ),
      (∀ n : ℕ, 0 < Q n) →
      (∀ n : ℕ, 0 < (a n : ℝ) * x * Real.pi + (b n : ℝ)) →
      (∀ C : ℝ, 0 < C → ∃ n : ℕ,
        (Q n : ℝ) * ((a n : ℝ) * x * Real.pi + (b n : ℝ)) < 1 / (2 * C) ∧
        (Q n : ℝ) * |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)| < 1 / (2 * C) ∧
        |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)| <
          ((a n : ℝ) * x * Real.pi + (b n : ℝ)) / C) →
      Irrational x := by
  intro x a b P Q hQ hc happrox
  rintro ⟨r, hr⟩
  let p : ℤ := r.num
  let q : ℕ := r.den
  have hq : 0 < q := r.pos
  have hx : x = (p : ℝ) / (q : ℝ) := by
    rw [← hr, Rat.cast_def]
  by_cases hp : p = 0
  · have hx0 : x = 0 := by simp [hx, hp]
    obtain ⟨n, h1, _, _⟩ := happrox 1 (by norm_num)
    have hbn_pos : (0 : ℝ) < (b n : ℝ) := by
      have h := hc n
      simpa [hx0] using h
    have hbn_ge : (1 : ℝ) ≤ (b n : ℝ) := by
      have hz : (0 : ℤ) < b n := by exact_mod_cast hbn_pos
      have hz1 : (1 : ℤ) ≤ b n := by omega
      exact_mod_cast hz1
    have hQn_ge : (1 : ℝ) ≤ (Q n : ℝ) := by
      have h1' : 1 ≤ Q n := hQ n
      exact_mod_cast h1'
    have hprod_ge : (1 : ℝ) ≤ (Q n : ℝ) * (b n : ℝ) :=
      one_le_mul_of_one_le_of_one_le hQn_ge hbn_ge
    simp only [hx0, mul_zero, zero_mul, zero_add] at h1
    linarith
  · let C : ℝ := max (q : ℝ) |(p : ℝ)|
    have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_le_C : (q : ℝ) ≤ C := le_max_left _ _
    have hp_le_C : |(p : ℝ)| ≤ C := le_max_right _ _
    have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans hq_ge hq_le_C)
    obtain ⟨n, h1, h2, h3⟩ := happrox C hC_pos
    set c : ℝ := (a n : ℝ) * x * Real.pi + (b n : ℝ)
    have hc_pos : 0 < c := hc n
    have hQn_pos : (0 : ℝ) < (Q n : ℝ) := Nat.cast_pos.mpr (hQ n)
    have hp_pos : 0 < |(p : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hp)
    let I : ℤ := a n * p * P n + (q : ℤ) * b n * (Q n : ℤ)
    let E : ℝ := (Q n : ℝ) * (a n : ℝ) * (p : ℝ) * ((P n : ℝ) / (Q n : ℝ) - Real.pi)
    have hI_eq : (I : ℝ) = (q : ℝ) * (Q n : ℝ) * c + E := by
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hQn_ne : (Q n : ℝ) ≠ 0 := hQn_pos.ne'
      dsimp only [I, E, c]
      rw [hx]
      push_cast
      field_simp
      ring
    have hE_abs : |E| = (Q n : ℝ) * |(p : ℝ)| *
        (|(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)|) := by
      dsimp only [E]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hQn_pos, abs_sub_comm]
      ring
    have hE_lt_main : |E| < (q : ℝ) * (Q n : ℝ) * c := by
      rw [hE_abs]
      have hQp_pos : 0 < (Q n : ℝ) * |(p : ℝ)| := mul_pos hQn_pos hp_pos
      calc
        (Q n : ℝ) * |(p : ℝ)| * (|(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)|)
            < (Q n : ℝ) * |(p : ℝ)| * (c / C) := mul_lt_mul_of_pos_left h3 hQp_pos
        _ ≤ (Q n : ℝ) * C * (c / C) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hc_pos.le hC_pos.le)
            exact mul_le_mul_of_nonneg_left hp_le_C hQn_pos.le
        _ = (Q n : ℝ) * c := by field_simp [hC_pos.ne']
        _ ≤ (q : ℝ) * (Q n : ℝ) * c := by
            have hQc_nonneg : 0 ≤ (Q n : ℝ) * c := mul_nonneg hQn_pos.le hc_pos.le
            calc
              (Q n : ℝ) * c = 1 * ((Q n : ℝ) * c) := (one_mul _).symm
              _ ≤ (q : ℝ) * ((Q n : ℝ) * c) := mul_le_mul_of_nonneg_right hq_ge hQc_nonneg
              _ = (q : ℝ) * (Q n : ℝ) * c := by ring
    have hI_pos : (0 : ℝ) < (I : ℝ) := by
      rw [hI_eq]
      have hneg : -|E| ≤ E := neg_abs_le E
      linarith
    have hI_lt : (I : ℝ) < 1 := by
      rw [hI_eq]
      have hfirst : (q : ℝ) * (Q n : ℝ) * c < 1 / 2 := by
        calc
          (q : ℝ) * (Q n : ℝ) * c = (q : ℝ) * ((Q n : ℝ) * c) := by ring
          _ ≤ C * ((Q n : ℝ) * c) :=
              mul_le_mul_of_nonneg_right hq_le_C (mul_nonneg hQn_pos.le hc_pos.le)
          _ < C * (1 / (2 * C)) := mul_lt_mul_of_pos_left h1 hC_pos
          _ = 1 / 2 := by field_simp [hC_pos.ne']
      have hsecond : |E| < 1 / 2 := by
        rw [hE_abs]
        have hnonneg : 0 ≤ (Q n : ℝ) * |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)| :=
          mul_nonneg (mul_nonneg hQn_pos.le (abs_nonneg _)) (abs_nonneg _)
        calc
          (Q n : ℝ) * |(p : ℝ)| * (|(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)|)
              = |(p : ℝ)| * ((Q n : ℝ) * |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)|) := by
                ring
          _ ≤ C * ((Q n : ℝ) * |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)|) :=
              mul_le_mul_of_nonneg_right hp_le_C hnonneg
          _ < C * (1 / (2 * C)) := mul_lt_mul_of_pos_left h2 hC_pos
          _ = 1 / 2 := by field_simp [hC_pos.ne']
      have hE_le : E ≤ |E| := le_abs_self E
      linarith
    exact int_not_between_zero_one I hI_pos hI_lt

private lemma irrational_lower_bound_single (α : ℝ) (hα : Irrational α) (q : ℕ) (hq : 1 ≤ q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : ℤ, δ ≤ |(q : ℝ) * α - (P : ℝ)| := by
  let f : ℝ := Int.fract ((q : ℝ) * α)
  have hf_pos : 0 < f := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) ?_
    intro h0
    have hf0 : Int.fract ((q : ℝ) * α) = 0 := h0.symm
    rw [Int.fract_eq_zero_iff] at hf0
    obtain ⟨k, hk⟩ := hf0
    apply hα
    refine ⟨(k : ℚ) / (q : ℚ), ?_⟩
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    linarith
  have h1f_pos : 0 < 1 - f := sub_pos.mpr (Int.fract_lt_one _)
  refine ⟨min f (1 - f), lt_min hf_pos h1f_pos, ?_⟩
  intro P
  rcases le_or_gt P ⌊(q : ℝ) * α⌋ with hle | hgt
  · have hleR : (P : ℝ) ≤ (⌊(q : ℝ) * α⌋ : ℝ) := by exact_mod_cast hle
    have hge : f ≤ (q : ℝ) * α - (P : ℝ) := by
      dsimp only [f, Int.fract]
      linarith
    exact le_trans (min_le_left _ _) (le_trans hge (le_abs_self _))
  · have hgeZ : ⌊(q : ℝ) * α⌋ + 1 ≤ P := hgt
    have hgeR : (⌊(q : ℝ) * α⌋ : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast hgeZ
    have hge : 1 - f ≤ (P : ℝ) - (q : ℝ) * α := by
      dsimp only [f, Int.fract]
      linarith
    have habs : (P : ℝ) - (q : ℝ) * α ≤ |(q : ℝ) * α - (P : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_trans (min_le_right _ _) (le_trans hge habs)

private lemma irrational_lower_bound_upto (α : ℝ) (hα : Irrational α) (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℕ, 1 ≤ q → q ≤ M → ∀ P : ℤ, δ ≤ |(q : ℝ) * α - (P : ℝ)| := by
  induction M with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro q h1 h0
    omega
  | succ M ih =>
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := ih
    obtain ⟨δ2, hδ2_pos, hδ2⟩ := irrational_lower_bound_single α hα (M + 1) (Nat.succ_pos M)
    refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, ?_⟩
    intro q hq1 hqM P
    rcases Nat.lt_or_eq_of_le hqM with hlt | heq
    · exact le_trans (min_le_left _ _) (hδ1 q hq1 (Nat.lt_succ_iff.mp hlt) P)
    · subst heq
      exact le_trans (min_le_right _ _) (hδ2 P)

private lemma dirichlet_large_denom (α : ℝ) (hα : Irrational α) (M : ℕ) :
    ∃ (P : ℤ) (Q : ℕ), M < Q ∧ |α - (P : ℝ) / (Q : ℝ)| < 1 / ((Q : ℝ) ^ 2) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := irrational_lower_bound_upto α hα M
  let N : ℕ := ⌊1 / δ⌋₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hinv_lt : 1 / (N : ℝ) < δ := by
    have hlt : 1 / δ < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (1 / δ)
    rw [div_lt_iff₀ hNpos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hlt
    linarith
  obtain ⟨Q, P, hQ1, hQN, hbound⟩ := dirichlet_pigeonhole α N hN
  have hMQ : M < Q := by
    by_contra hle
    have hlow := hδ Q hQ1 (not_lt.mp hle) P
    linarith
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_le_N : (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQN
  have hinv_le : 1 / (N : ℝ) ≤ 1 / (Q : ℝ) := one_div_le_one_div_of_le hQpos hQ_le_N
  have hlt_invQ : |(Q : ℝ) * α - (P : ℝ)| < 1 / (Q : ℝ) := lt_of_lt_of_le hbound hinv_le
  refine ⟨P, Q, hMQ, ?_⟩
  have heq : |α - (P : ℝ) / (Q : ℝ)| = |(Q : ℝ) * α - (P : ℝ)| / (Q : ℝ) := by
    have hne : (Q : ℝ) ≠ 0 := hQpos.ne'
    have h1 : α - (P : ℝ) / (Q : ℝ) = ((Q : ℝ) * α - (P : ℝ)) / (Q : ℝ) := by
      field_simp
    rw [h1, abs_div, abs_of_pos hQpos]
  rw [heq]
  calc
    |(Q : ℝ) * α - (P : ℝ)| / (Q : ℝ)
        < (1 / (Q : ℝ)) / (Q : ℝ) := div_lt_div_of_pos_right hlt_invQ hQpos
    _ = 1 / ((Q : ℝ) ^ 2) := by ring

private noncomputable def dirichletPi (M : ℕ) : ℤ × ℕ :=
  let h := dirichlet_large_denom Real.pi irrational_pi M
  let P := Classical.choose h
  let Q := Classical.choose (Classical.choose_spec h)
  (P, Q)

private lemma dirichletPi_gt (M : ℕ) : M < (dirichletPi M).2 := by
  dsimp only [dirichletPi]
  exact (Classical.choose_spec (Classical.choose_spec (dirichlet_large_denom Real.pi irrational_pi M))).1

private lemma dirichletPi_approx (M : ℕ) :
    |Real.pi - ((dirichletPi M).1 : ℝ) / ((dirichletPi M).2 : ℝ)| <
      1 / (((dirichletPi M).2 : ℝ) ^ 2) := by
  dsimp only [dirichletPi]
  exact (Classical.choose_spec (Classical.choose_spec (dirichlet_large_denom Real.pi irrational_pi M))).2

private noncomputable def witnessTriple : ℕ → ℕ × ℤ × ℕ
  | 0 => (0, dirichletPi (2 ^ 0 * (0 + 2).factorial * 16))
  | n + 1 =>
    let prev := witnessTriple n
    let k' := prev.1 + Nat.log 2 (4 * (n + 1).factorial * prev.2.2) + 1
    (k', dirichletPi (2 ^ k' * (n + 3).factorial * 16))

private noncomputable def wk (n : ℕ) : ℕ := (witnessTriple n).1
private noncomputable def wP (n : ℕ) : ℤ := (witnessTriple n).2.1
private noncomputable def wQ (n : ℕ) : ℕ := (witnessTriple n).2.2

private lemma wk_zero : wk 0 = 0 := rfl

private lemma wk_succ (n : ℕ) :
    wk (n + 1) = wk n + Nat.log 2 (4 * (n + 1).factorial * wQ n) + 1 := rfl

private lemma wQ_gt (n : ℕ) : 2 ^ wk n * (n + 2).factorial * 16 < wQ n := by
  cases n with
  | zero =>
    exact dirichletPi_gt _
  | succ m =>
    exact dirichletPi_gt _

private lemma wQ_pos (n : ℕ) : 0 < wQ n := by
  have h := wQ_gt n
  have hpos : 0 < 2 ^ wk n * (n + 2).factorial * 16 := by positivity
  omega

private lemma wPQ_approx (n : ℕ) :
    |Real.pi - (wP n : ℝ) / (wQ n : ℝ)| < 1 / ((wQ n : ℝ) ^ 2) := by
  cases n with
  | zero =>
    exact dirichletPi_approx _
  | succ m =>
    exact dirichletPi_approx _

private lemma wk_succ_sub (n : ℕ) :
    wk (n + 1) - wk n = Nat.log 2 (4 * (n + 1).factorial * wQ n) + 1 := by
  rw [wk_succ]
  omega

private lemma wk_step_lower (n : ℕ) :
    4 * (n + 1).factorial * wQ n < 2 ^ (wk (n + 1) - wk n) := by
  rw [wk_succ_sub]
  exact Nat.lt_pow_succ_log_self (by norm_num) _

private lemma wk_step_upper (n : ℕ) :
    2 ^ (wk (n + 1) - wk n) ≤ 8 * (n + 1).factorial * wQ n := by
  rw [wk_succ_sub, pow_succ]
  have hne : 4 * (n + 1).factorial * wQ n ≠ 0 := by
    have h1 : 0 < (n + 1).factorial := Nat.factorial_pos _
    have h2 : 0 < wQ n := wQ_pos n
    positivity
  have hlog : 2 ^ Nat.log 2 (4 * (n + 1).factorial * wQ n) ≤ 4 * (n + 1).factorial * wQ n :=
    Nat.pow_log_le_self 2 hne
  calc
    2 ^ Nat.log 2 (4 * (n + 1).factorial * wQ n) * 2
        ≤ (4 * (n + 1).factorial * wQ n) * 2 := Nat.mul_le_mul_right 2 hlog
    _ = 8 * (n + 1).factorial * wQ n := by ring

private lemma wk_add_ge (n m : ℕ) : wk n + m ≤ wk (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : wk (n + m) + 1 ≤ wk (n + m + 1) := by
      rw [wk_succ]
      omega
    rw [← Nat.add_assoc n m 1]
    omega

private lemma wk_strictMono : StrictMono wk := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  rw [wk_succ]
  omega

private lemma wk_ge_self (j : ℕ) : j ≤ wk j := by
  have h := wk_add_ge 0 j
  simpa [wk_zero] using h

private lemma summable_wy : Summable (fun j : ℕ => (1 : ℝ) / (2 : ℝ) ^ (wk j)) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) ?_ summable_geometric_two
  intro j
  rw [one_div_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (wk_ge_self j)

private lemma summable_wtail (n : ℕ) :
    Summable (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ (wk (m + (n + 1)) - wk n)) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) ?_
    (summable_geometric_two.mul_left ((1 : ℝ) / (2 : ℝ) ^ (wk (n + 1) - wk n)))
  intro m
  have hmon : wk n ≤ wk (n + 1) := wk_strictMono.monotone (Nat.le_succ n)
  have hge : wk (n + 1) + m ≤ wk (m + (n + 1)) := by
    rw [add_comm m (n + 1)]
    exact wk_add_ge (n + 1) m
  have hsub : (wk (n + 1) - wk n) + m ≤ wk (m + (n + 1)) - wk n := by omega
  have hpow : (2 : ℝ) ^ ((wk (n + 1) - wk n) + m) ≤
      (2 : ℝ) ^ (wk (m + (n + 1)) - wk n) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsub
  calc
    (1 : ℝ) / (2 : ℝ) ^ (wk (m + (n + 1)) - wk n)
        ≤ (1 : ℝ) / (2 : ℝ) ^ ((wk (n + 1) - wk n) + m) :=
          one_div_le_one_div_of_le (by positivity) hpow
    _ = ((1 : ℝ) / (2 : ℝ) ^ (wk (n + 1) - wk n)) * (1 / 2 : ℝ) ^ m := by
          rw [pow_add, one_div_pow]
          ring

private lemma clause3b :
    ∃ (x : ℝ) (a b P : ℕ → ℤ) (Q : ℕ → ℕ),
      (∀ n : ℕ, 0 < Q n) ∧
      (∀ n : ℕ, 0 < (a n : ℝ) * x * Real.pi + (b n : ℝ) ∧
        (a n : ℝ) * x * Real.pi + (b n : ℝ) < 1 / (n.factorial : ℝ)) ∧
      (∀ C : ℝ, 0 < C → ∃ n : ℕ,
        (Q n : ℝ) * ((a n : ℝ) * x * Real.pi + (b n : ℝ)) < 1 / (2 * C) ∧
        (Q n : ℝ) * |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)| < 1 / (2 * C) ∧
        |(a n : ℝ)| * |Real.pi - (P n : ℝ) / (Q n : ℝ)| <
          ((a n : ℝ) * x * Real.pi + (b n : ℝ)) / C) := by
  let y : ℝ := tsum (fun j : ℕ => (1 : ℝ) / (2 : ℝ) ^ (wk j))
  let x : ℝ := y / Real.pi
  let a : ℕ → ℤ := fun n => (2 : ℤ) ^ (wk n)
  let b : ℕ → ℤ := fun n => - ∑ j ∈ Finset.range (n + 1), (2 : ℤ) ^ (wk n - wk j)
  have hform : ∀ n : ℕ,
      (a n : ℝ) * x * Real.pi + (b n : ℝ) =
        tsum (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ (wk (m + (n + 1)) - wk n)) := by
    intro n
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hax : (a n : ℝ) * x * Real.pi = (2 : ℝ) ^ (wk n) * y := by
      dsimp only [a, x]
      push_cast
      field_simp
    rw [hax]
    have hsplit : y = (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (2 : ℝ) ^ (wk j)) +
        tsum (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ (wk (m + (n + 1)))) :=
      (summable_wy.sum_add_tsum_nat_add (n + 1)).symm
    rw [hsplit, mul_add, Finset.mul_sum]
    have hfin :
        ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ (wk n) * ((1 : ℝ) / (2 : ℝ) ^ (wk j)) = -(b n : ℝ) := by
      dsimp only [b]
      push_cast
      rw [neg_neg]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hkle : wk j ≤ wk n := wk_strictMono.monotone hjn
      have hpow : (2 : ℝ) ^ (wk n) = (2 : ℝ) ^ (wk n - wk j) * (2 : ℝ) ^ (wk j) := by
        rw [← pow_add, Nat.sub_add_cancel hkle]
      have hne : (2 : ℝ) ^ (wk j) ≠ 0 := by positivity
      rw [hpow]
      field_simp
    have hcancel :
        -(b n : ℝ) + (2 : ℝ) ^ (wk n) *
          tsum (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ (wk (m + (n + 1)))) + (b n : ℝ) =
        (2 : ℝ) ^ (wk n) *
          tsum (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ (wk (m + (n + 1)))) := by
      ring
    rw [hfin, hcancel, ← tsum_mul_left]
    refine tsum_congr ?_
    intro m
    have hkle : wk n ≤ wk (m + (n + 1)) := wk_strictMono.monotone (by omega)
    have hpow : (2 : ℝ) ^ (wk (m + (n + 1))) =
        (2 : ℝ) ^ (wk (m + (n + 1)) - wk n) * (2 : ℝ) ^ (wk n) := by
      rw [← pow_add, Nat.sub_add_cancel hkle]
    have hne : (2 : ℝ) ^ (wk n) ≠ 0 := by positivity
    rw [hpow]
    field_simp
  have hlower : ∀ n : ℕ,
      (1 : ℝ) / (2 : ℝ) ^ (wk (n + 1) - wk n) ≤ (a n : ℝ) * x * Real.pi + (b n : ℝ) := by
    intro n
    rw [hform n]
    have h := (summable_wtail n).le_tsum 0 (fun m _ => by positivity)
    simpa using h
  have hupper : ∀ n : ℕ,
      (a n : ℝ) * x * Real.pi + (b n : ℝ) ≤ 2 / (2 : ℝ) ^ (wk (n + 1) - wk n) := by
    intro n
    rw [hform n]
    have hsum_le :
        tsum (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ (wk (m + (n + 1)) - wk n)) ≤
          tsum (fun m : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (wk (n + 1) - wk n)) * (1 / 2 : ℝ) ^ m) := by
      refine (summable_wtail n).tsum_le_tsum ?_
        (summable_geometric_two.mul_left ((1 : ℝ) / (2 : ℝ) ^ (wk (n + 1) - wk n)))
      intro m
      have hmon : wk n ≤ wk (n + 1) := wk_strictMono.monotone (Nat.le_succ n)
      have hge : wk (n + 1) + m ≤ wk (m + (n + 1)) := by
        rw [add_comm m (n + 1)]
        exact wk_add_ge (n + 1) m
      have hsub : (wk (n + 1) - wk n) + m ≤ wk (m + (n + 1)) - wk n := by omega
      have hpow : (2 : ℝ) ^ ((wk (n + 1) - wk n) + m) ≤
          (2 : ℝ) ^ (wk (m + (n + 1)) - wk n) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsub
      calc
        (1 : ℝ) / (2 : ℝ) ^ (wk (m + (n + 1)) - wk n)
            ≤ (1 : ℝ) / (2 : ℝ) ^ ((wk (n + 1) - wk n) + m) :=
              one_div_le_one_div_of_le (by positivity) hpow
        _ = ((1 : ℝ) / (2 : ℝ) ^ (wk (n + 1) - wk n)) * (1 / 2 : ℝ) ^ m := by
              rw [pow_add, one_div_pow]
              ring
    rw [tsum_mul_left, tsum_geometric_two] at hsum_le
    linarith [show ((1 : ℝ) / (2 : ℝ) ^ (wk (n + 1) - wk n)) * 2 =
      2 / (2 : ℝ) ^ (wk (n + 1) - wk n) by ring]
  refine ⟨x, a, b, wP, wQ, wQ_pos, ?_, ?_⟩
  · intro n
    have hlow := hlower n
    have hup := hupper n
    have hstep_lo : (4 : ℝ) * ((n + 1).factorial : ℝ) * (wQ n : ℝ) <
        (2 : ℝ) ^ (wk (n + 1) - wk n) := by
      exact_mod_cast wk_step_lower n
    have hQn_ge : (1 : ℝ) ≤ (wQ n : ℝ) := by exact_mod_cast wQ_pos n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hfac_succ : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    constructor
    · exact lt_of_lt_of_le (by positivity) hlow
    · calc
        (a n : ℝ) * x * Real.pi + (b n : ℝ)
            ≤ 2 / (2 : ℝ) ^ (wk (n + 1) - wk n) := hup
        _ < 2 / (4 * ((n + 1).factorial : ℝ) * (wQ n : ℝ)) :=
            div_lt_div_of_pos_left (by norm_num) (by positivity) hstep_lo
        _ ≤ 1 / (n.factorial : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hfac_pos]
            rw [hfac_succ]
            have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith
  · intro C hC
    let n : ℕ := ⌊C⌋₊
    have hC_lt : C < (n : ℝ) + 1 := Nat.lt_floor_add_one C
    have hQn_pos : (0 : ℝ) < (wQ n : ℝ) := Nat.cast_pos.mpr (wQ_pos n)
    have hstep_lo : (4 : ℝ) * ((n + 1).factorial : ℝ) * (wQ n : ℝ) <
        (2 : ℝ) ^ (wk (n + 1) - wk n) := by
      exact_mod_cast wk_step_lower n
    have hstep_hi : (2 : ℝ) ^ (wk (n + 1) - wk n) ≤
        8 * ((n + 1).factorial : ℝ) * (wQ n : ℝ) := by
      exact_mod_cast wk_step_upper n
    have hQ_gt : (2 : ℝ) ^ (wk n) * ((n + 2).factorial : ℝ) * 16 < (wQ n : ℝ) := by
      exact_mod_cast wQ_gt n
    have ha_abs : |(a n : ℝ)| = (2 : ℝ) ^ (wk n) := by
      dsimp only [a]
      push_cast
      exact abs_of_pos (by positivity)
    have happrox_n := wPQ_approx n
    have hfac1_ge : (n : ℝ) + 1 ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.self_le_factorial (n + 1)
    have hfac2_eq : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      have h := Nat.factorial_succ (n + 1)
      have hcast : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
        exact_mod_cast h
      push_cast at hcast
      linarith
    refine ⟨n, ?_, ?_, ?_⟩
    · -- (1) Q n * c n < 1 / (2 * C)
      calc
        (wQ n : ℝ) * ((a n : ℝ) * x * Real.pi + (b n : ℝ))
            ≤ (wQ n : ℝ) * (2 / (2 : ℝ) ^ (wk (n + 1) - wk n)) :=
              mul_le_mul_of_nonneg_left (hupper n) hQn_pos.le
        _ < (wQ n : ℝ) * (2 / (4 * ((n + 1).factorial : ℝ) * (wQ n : ℝ))) :=
              mul_lt_mul_of_pos_left
                (div_lt_div_of_pos_left (by norm_num) (by positivity) hstep_lo) hQn_pos
        _ = 1 / (2 * ((n + 1).factorial : ℝ)) := by
              field_simp [hQn_pos.ne']
              ring
        _ < 1 / (2 * C) := by
              refine one_div_lt_one_div_of_lt (by positivity) ?_
              linarith
    · -- (2) Q n * |a n| * |pi - P n / Q n| < 1 / (2 * C)
      rw [ha_abs]
      have hfac2_ge : (n : ℝ) + 1 ≤ ((n + 2).factorial : ℝ) := by
        have h1 : n + 1 ≤ (n + 2).factorial :=
          le_trans (Nat.le_succ (n + 1)) (Nat.self_le_factorial (n + 2))
        exact_mod_cast h1
      calc
        (wQ n : ℝ) * (2 : ℝ) ^ (wk n) * |Real.pi - (wP n : ℝ) / (wQ n : ℝ)|
            < (wQ n : ℝ) * (2 : ℝ) ^ (wk n) * (1 / ((wQ n : ℝ) ^ 2)) :=
              mul_lt_mul_of_pos_left happrox_n (by positivity)
        _ = (2 : ℝ) ^ (wk n) / (wQ n : ℝ) := by
              field_simp [hQn_pos.ne']
        _ < (2 : ℝ) ^ (wk n) / ((2 : ℝ) ^ (wk n) * ((n + 2).factorial : ℝ) * 16) :=
              div_lt_div_of_pos_left (by positivity) (by positivity) hQ_gt
        _ = 1 / (16 * ((n + 2).factorial : ℝ)) := by
              have h2ne : (2 : ℝ) ^ (wk n) ≠ 0 := by positivity
              field_simp [h2ne]
        _ < 1 / (2 * C) := by
              refine one_div_lt_one_div_of_lt (by positivity) ?_
              linarith
    · -- (3) |a n| * |pi - P n / Q n| < c n / C
      rw [ha_abs]
      have hden_lt : 8 * ((n + 1).factorial : ℝ) * (wQ n : ℝ) * C <
          16 * ((n + 2).factorial : ℝ) * (wQ n : ℝ) := by
        rw [hfac2_eq]
        have hfac1_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hC_lt2 : C < 2 * ((n : ℝ) + 2) := by linarith
        have hmul_pos : 0 < 8 * ((n + 1).factorial : ℝ) * (wQ n : ℝ) := by positivity
        nlinarith
      calc
        (2 : ℝ) ^ (wk n) * |Real.pi - (wP n : ℝ) / (wQ n : ℝ)|
            < (2 : ℝ) ^ (wk n) * (1 / ((wQ n : ℝ) ^ 2)) :=
              mul_lt_mul_of_pos_left happrox_n (by positivity)
        _ = (2 : ℝ) ^ (wk n) / ((wQ n : ℝ) * (wQ n : ℝ)) := by ring
        _ < (2 : ℝ) ^ (wk n) / (((2 : ℝ) ^ (wk n) * ((n + 2).factorial : ℝ) * 16) * (wQ n : ℝ)) :=
              div_lt_div_of_pos_left (by positivity) (by positivity)
                (mul_lt_mul_of_pos_right hQ_gt hQn_pos)
        _ = 1 / (16 * ((n + 2).factorial : ℝ) * (wQ n : ℝ)) := by
              have h2ne : (2 : ℝ) ^ (wk n) ≠ 0 := by positivity
              field_simp [h2ne]
        _ < 1 / (8 * ((n + 1).factorial : ℝ) * (wQ n : ℝ) * C) :=
              one_div_lt_one_div_of_lt (by positivity) hden_lt
        _ ≤ 1 / ((2 : ℝ) ^ (wk (n + 1) - wk n) * C) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_right hstep_hi hC.le)
        _ = (1 / (2 : ℝ) ^ (wk (n + 1) - wk n)) / C := by ring
        _ ≤ ((a n : ℝ) * x * Real.pi + (b n : ℝ)) / C :=
              div_le_div_of_nonneg_right (hlower n) hC.le

end Mo429258C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_429258_c2.main := by
  exact ⟨⟨Mo429258C2Proof.clause1a, Mo429258C2Proof.clause1b, Mo429258C2Proof.clause1c⟩,
    ⟨Mo429258C2Proof.clause2a, Mo429258C2Proof.clause2b, Mo429258C2Proof.clause2c,
      Mo429258C2Proof.clause2d⟩,
    ⟨Mo429258C2Proof.clause3a, Mo429258C2Proof.clause3b⟩⟩
