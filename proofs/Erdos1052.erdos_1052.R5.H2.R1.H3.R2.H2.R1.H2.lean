import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H2_R1

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H2_R1.H2 := by
  have hpow : ∀ n (x : ℚ), 1 ≤ x → (1 + 1 / x) ^ n ≤ 1 + 3 ^ n / x := fun n x hx => by
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      have h1 : 1 ≤ (3 : ℚ) ^ n := one_le_pow₀ (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℚ) ≤ 1 + 1 / x)
      have h3 : (1 + (3 : ℚ) ^ n / x) * (1 + 1 / x) ≤ 1 + 3 ^ (n + 1) / x := by
        rw [pow_succ]; field_simp; nlinarith
      rw [pow_succ]; exact h2.trans h3
  have hmain : ∀ k (r : ℚ), ∃ B : ℕ, ∀ (S : Finset ℕ), S.card ≤ k → ∀ x : ℕ → ℕ,
      (∀ p ∈ S, 0 < x p) → (∏ p ∈ S, (1 + 1 / (x p : ℚ))) = r → ∀ p ∈ S, x p ≤ B := by
    intro k
    induction k with
    | zero =>
      exact fun _ => ⟨0, fun S hS _ _ _ p hp => by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)] at hp⟩
    | succ k ih =>
      intro r
      by_cases hr : 1 < r
      · choose fB hfB using fun m : ℕ => ih (r / (1 + 1 / (m : ℚ)))
        set M : ℕ := ⌈(3 : ℚ) ^ (k + 1) / (r - 1)⌉₊
        refine ⟨max M ((Finset.range (M + 1)).sup fB), fun S hS x hx hprod p hp => ?_⟩
        obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S x ⟨p, hp⟩
        have hpos : (0 : ℚ) < x p₀ := by exact_mod_cast hx p₀ hp₀
        have hprod_le : r ≤ (1 + 1 / (x p₀ : ℚ)) ^ (k + 1) := by
          rw [← hprod]
          calc ∏ q ∈ S, (1 + 1 / (x q : ℚ))
              ≤ ∏ _q ∈ S, (1 + 1 / (x p₀ : ℚ)) := Finset.prod_le_prod (fun _ _ => by positivity)
                fun q hq => by linarith [one_div_le_one_div_of_le hpos (Nat.cast_le.mpr (hmin q hq))]
            _ = (1 + 1 / (x p₀ : ℚ)) ^ S.card := by simp
            _ ≤ (1 + 1 / (x p₀ : ℚ)) ^ (k + 1) := pow_le_pow_right₀ (by linarith [show (0 : ℚ) ≤ 1 / x p₀ by positivity]) hS
        have hxp0 : x p₀ ≤ M := by
          have h1 := hprod_le.trans (hpow (k + 1) _ (by exact_mod_cast hx p₀ hp₀))
          have h2 : (x p₀ : ℚ) ≤ (3 : ℚ) ^ (k + 1) / (r - 1) := by
            rw [le_div_iff₀ (by linarith)]
            linarith [(le_div_iff₀ hpos).mp (by linarith : r - 1 ≤ (3 : ℚ) ^ (k + 1) / x p₀)]
          exact Nat.cast_le.mp (h2.trans (Nat.le_ceil _))
        by_cases hpp0 : p = p₀
        · subst hpp0; exact hxp0.trans (le_max_left _ _)
        · have hprod_er : ∏ q ∈ S.erase p₀, (1 + 1 / (x q : ℚ)) = r / (1 + 1 / (x p₀ : ℚ)) := by
            rw [eq_div_iff (by positivity : (1 + 1 / (x p₀ : ℚ)) ≠ 0), mul_comm,
              Finset.mul_prod_erase S (fun q => 1 + 1 / (x q : ℚ)) hp₀, hprod]
          have hle := hfB (x p₀) (S.erase p₀) (by have := Finset.card_erase_of_mem hp₀; omega) x
            (fun q hq => hx q (Finset.mem_of_mem_erase hq)) hprod_er p (Finset.mem_erase.mpr ⟨hpp0, hp⟩)
          exact hle.trans ((Finset.le_sup (f := fB) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _))
      · refine ⟨0, fun S _ x hx hprod p hp => absurd hprod (ne_of_gt ?_)⟩
        have h1 : (0 : ℚ) < 1 / x p := by have := hx p hp; positivity
        have h2 : 1 ≤ ∏ q ∈ S.erase p, (1 + 1 / (x q : ℚ)) :=
          Finset.one_le_prod fun q _ => by linarith [show (0 : ℚ) ≤ 1 / x q by positivity]
        rw [← Finset.mul_prod_erase S _ hp]; nlinarith
  intro k
  obtain ⟨B, hB⟩ := hmain k 2
  refine ⟨B, fun S hS x hx hprod => hB S hS x hx ?_⟩
  have hden : (0 : ℚ) < ∏ q ∈ S, (x q : ℚ) := Finset.prod_pos fun q hq => by exact_mod_cast hx q hq
  have hQ : (∏ q ∈ S, (1 + (x q : ℚ))) = 2 * ∏ q ∈ S, (x q : ℚ) := by exact_mod_cast hprod
  rw [← (div_eq_iff hden.ne').mpr hQ, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun q hq => by
    have : (0 : ℚ) < x q := by exact_mod_cast hx q hq
    field_simp; ring
