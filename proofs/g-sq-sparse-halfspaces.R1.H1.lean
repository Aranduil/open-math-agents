import OMAReductions.R_g_sq_sparse_halfspaces_R1

/-!
# Packing Bound in a Signed Cap under Correlation

Proves that for any probability distribution `D` on `{0, 1}^n`, any function `h` with
`corr D h h ≤ 1`, and any finite family `T` of functions satisfying `corr D f f ≤ 1`,
`corr D f g ≤ u ^ 2 / 2` for distinct `f, g ∈ T`, and `u ≤ corr D f h` for all `f ∈ T`
(with `u > 0`), we have `(T.card : ℝ) ≤ 2 / u ^ 2`.

Method:
Let `S x = ∑ f ∈ T, f x`. Linearity gives `(T.card : ℝ) * u ≤ corr D S h`.
The nonnegativity of `∑ x, ∑ y, D x * D y * (S x * h y - S y * h x) ^ 2` yields the
weighted Cauchy-Schwarz inequality `(corr D S h) ^ 2 ≤ corr D S S * corr D h h ≤ corr D S S`.
Expanding `corr D S S = ∑ f ∈ T, (corr D f f + ∑ g ∈ T.erase f, corr D f g)` bounds
`corr D S S ≤ T.card + T.card ^ 2 * (u ^ 2 / 2)`, giving `(T.card : ℝ) * u ^ 2 ≤ 2`.
-/

theorem OMA.solution : OMA.R_g_sq_sparse_halfspaces_R1.H1 := by
  intro n D hD T h u hu hh hdiag hoff hcap
  let S : (Fin n → Bool) → ℝ := fun x => ∑ f ∈ T, f x
  have hSh_eq : OMA.S_g_sq_sparse_halfspaces.corr D S h =
      ∑ f ∈ T, OMA.S_g_sq_sparse_halfspaces.corr D f h := by
    simp only [OMA.S_g_sq_sparse_halfspaces.corr, S, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hSh_ge : (T.card : ℝ) * u ≤ OMA.S_g_sq_sparse_halfspaces.corr D S h := by
    rw [hSh_eq]
    calc (T.card : ℝ) * u = ∑ _f ∈ T, u := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ T, OMA.S_g_sq_sparse_halfspaces.corr D f h := Finset.sum_le_sum hcap
  have hSS_nonneg : 0 ≤ OMA.S_g_sq_sparse_halfspaces.corr D S S := by
    refine Finset.sum_nonneg fun x _ => ?_
    have hsq : 0 ≤ S x * S x := mul_self_nonneg (S x)
    have : D x * S x * S x = D x * (S x * S x) := mul_assoc _ _ _
    rw [this]
    exact mul_nonneg (hD.1 x) hsq
  have hCS : (OMA.S_g_sq_sparse_halfspaces.corr D S h) ^ 2 ≤
      OMA.S_g_sq_sparse_halfspaces.corr D S S * OMA.S_g_sq_sparse_halfspaces.corr D h h := by
    have hQ : 0 ≤ ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        D x * D y * (S x * h y - S y * h x) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hD.1 x) (hD.1 y)) (sq_nonneg _)
    have hexp : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          D x * D y * (S x * h y - S y * h x) ^ 2) =
        2 * OMA.S_g_sq_sparse_halfspaces.corr D S S * OMA.S_g_sq_sparse_halfspaces.corr D h h -
          2 * (OMA.S_g_sq_sparse_halfspaces.corr D S h) ^ 2 := by
      have hterm : ∀ x y : Fin n → Bool,
          D x * D y * (S x * h y - S y * h x) ^ 2 =
            (D x * S x * S x) * (D y * h y * h y) +
            (D x * h x * h x) * (D y * S y * S y) -
            2 * ((D x * S x * h x) * (D y * S y * h y)) := fun x y => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      change OMA.S_g_sq_sparse_halfspaces.corr D S S * OMA.S_g_sq_sparse_halfspaces.corr D h h +
          OMA.S_g_sq_sparse_halfspaces.corr D h h * OMA.S_g_sq_sparse_halfspaces.corr D S S -
          2 * (OMA.S_g_sq_sparse_halfspaces.corr D S h * OMA.S_g_sq_sparse_halfspaces.corr D S h) =
        2 * OMA.S_g_sq_sparse_halfspaces.corr D S S * OMA.S_g_sq_sparse_halfspaces.corr D h h -
          2 * (OMA.S_g_sq_sparse_halfspaces.corr D S h) ^ 2
      ring
    linarith
  have hSS_eq : OMA.S_g_sq_sparse_halfspaces.corr D S S =
      ∑ f ∈ T, ∑ g ∈ T, OMA.S_g_sq_sparse_halfspaces.corr D f g := by
    simp only [OMA.S_g_sq_sparse_halfspaces.corr, S, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => by ring
  have hSS_le : OMA.S_g_sq_sparse_halfspaces.corr D S S ≤
      (T.card : ℝ) + (T.card : ℝ) ^ 2 * (u ^ 2 / 2) := by
    rw [hSS_eq]
    have hrow : ∀ f ∈ T, ∑ g ∈ T, OMA.S_g_sq_sparse_halfspaces.corr D f g ≤
        1 + (T.card : ℝ) * (u ^ 2 / 2) := by
      intro f hf
      rw [← Finset.add_sum_erase T (fun g => OMA.S_g_sq_sparse_halfspaces.corr D f g) hf]
      have h1 : OMA.S_g_sq_sparse_halfspaces.corr D f f ≤ 1 := hdiag f hf
      have h2 : ∑ g ∈ T.erase f, OMA.S_g_sq_sparse_halfspaces.corr D f g ≤
          ((T.erase f).card : ℝ) * (u ^ 2 / 2) := by
        calc ∑ g ∈ T.erase f, OMA.S_g_sq_sparse_halfspaces.corr D f g
            ≤ ∑ _g ∈ T.erase f, (u ^ 2 / 2) :=
              Finset.sum_le_sum fun g hg =>
                hoff f hf g (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg).symm
          _ = ((T.erase f).card : ℝ) * (u ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((T.erase f).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset f T)
      have h3 : ((T.erase f).card : ℝ) * (u ^ 2 / 2) ≤ (T.card : ℝ) * (u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      linarith
    calc ∑ f ∈ T, ∑ g ∈ T, OMA.S_g_sq_sparse_halfspaces.corr D f g
        ≤ ∑ _f ∈ T, (1 + (T.card : ℝ) * (u ^ 2 / 2)) := Finset.sum_le_sum hrow
      _ = (T.card : ℝ) * (1 + (T.card : ℝ) * (u ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (T.card : ℝ) + (T.card : ℝ) ^ 2 * (u ^ 2 / 2) := by ring
  have hsq : ((T.card : ℝ) * u) ^ 2 ≤ (T.card : ℝ) + (T.card : ℝ) ^ 2 * (u ^ 2 / 2) := by
    have hnonneg : 0 ≤ (T.card : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu.le
    have h1 : ((T.card : ℝ) * u) ^ 2 ≤ (OMA.S_g_sq_sparse_halfspaces.corr D S h) ^ 2 :=
      pow_le_pow_left₀ hnonneg hSh_ge 2
    have h2 : OMA.S_g_sq_sparse_halfspaces.corr D S S * OMA.S_g_sq_sparse_halfspaces.corr D h h ≤
        OMA.S_g_sq_sparse_halfspaces.corr D S S := by nlinarith
    linarith
  rw [le_div_iff₀ (pow_pos hu 2)]
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · simp [h0]
  · have htpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hpos
    have hmul : (T.card : ℝ) * ((T.card : ℝ) * u ^ 2) ≤ (T.card : ℝ) * 2 := by nlinarith
    exact le_of_mul_le_mul_left hmul htpos
