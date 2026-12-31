import OMAStatements.S_nearest_neighbour_spacing_on_the_sphere_is_exponential_p_0095

-- Reduction nearest-neighbour-spacing-on-the-sphere-is-exponential-p-0095.R1
-- Proves the degenerate range t <= 0 unconditionally and factors the positive range t > 0
-- via the Bonferroni-Poisson method of moments:
--   H1: finite-moment Bonferroni convergence principle from factorial moments of local
--       scaled-ball neighbor counts to the exponential law 1 - exp(-t);
--   H2: local k-tuple correlation asymptotics on E_n for squarefree n with n % 8 != 7.

namespace OMA.R_nearest_neighbour_spacing_on_the_sphere_is_exponential_p_0095_R1

open OMA.S_nearest_neighbour_spacing_on_the_sphere_is_exponential_p_0095
open Classical

private lemma E_finite (n : ℕ) : (E n).Finite := by
  have hsub : E n ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-(n : ℤ)) (n : ℤ)) := by
    intro x hx i _
    have hsum : ∑ j : Fin 3, x j ^ 2 = (n : ℤ) := hx
    have hle : x i ^ 2 ≤ (n : ℤ) := by
      have hsingle := Finset.single_le_sum (f := fun j : Fin 3 => x j ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      linarith
    have hsq_ge : |x i| ≤ x i ^ 2 := by
      have h0 : 0 ≤ |x i| := abs_nonneg (x i)
      have h1 : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
      nlinarith
    have habs : |x i| ≤ (n : ℤ) := le_trans hsq_ge hle
    exact abs_le.mp habs
  have hpi : (Set.univ.pi fun _ : Fin 3 => Set.Icc (-(n : ℤ)) (n : ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc (-(n : ℤ)) (n : ℤ)
  exact hpi.subset hsub

private lemma close_eq_empty_of_le_zero {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ≤ 0) :
    Close n t = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, y, hy, hyx, hle⟩
  have hfin : (E n).Finite := E_finite n
  have hcard_pos : 0 < (E n).ncard := Set.ncard_pos hfin |>.mpr ⟨x, hx⟩
  have hdiff_pos : (0 : ℝ) < ∑ i : Fin 3, (((x i - y i : ℤ) : ℝ)) ^ 2 := by
    have hex : ∃ i : Fin 3, x i ≠ y i := by
      by_contra hall
      push_neg at hall
      exact hyx (funext hall).symm
    rcases hex with ⟨i0, hi0⟩
    have hterm : (0 : ℝ) < (((x i0 - y i0 : ℤ) : ℝ)) ^ 2 := by
      have hne : ((x i0 - y i0 : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr hi0
      exact sq_pos_of_ne_zero hne
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun i : Fin 3 => (((x i - y i : ℤ) : ℝ)) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i0))
  have hsqrt_pos : 0 < Real.sqrt (∑ i : Fin 3, (((x i - y i : ℤ) : ℝ)) ^ 2) :=
    Real.sqrt_pos.mpr hdiff_pos
  have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hratio_pos : 0 < (Real.sqrt (∑ i : Fin 3, (((x i - y i : ℤ) : ℝ)) ^ 2) / Real.sqrt n) ^ 2 :=
    sq_pos_of_pos (div_pos hsqrt_pos hn_pos)
  have hN_pos : (0 : ℝ) < ((E n).ncard : ℝ) / 4 := by
    have : (0 : ℝ) < ((E n).ncard : ℝ) := Nat.cast_pos.mpr hcard_pos
    linarith
  have hprod_pos : 0 < ((E n).ncard : ℝ) / 4 *
      (Real.sqrt (∑ i : Fin 3, (((x i - y i : ℤ) : ℝ)) ^ 2) / Real.sqrt n) ^ 2 :=
    mul_pos hN_pos hratio_pos
  linarith

/-- Bonferroni-Poisson finite-moment convergence principle: if the first `M` normalized factorial
moments of the local scaled-ball neighbor counts on `E n` are within `η` of `t^k / k!`, then the
fraction of points with a neighbor at scaled squared distance `≤ t` is within `δ` of `1 - exp(-t)`. -/
def H1 : Prop :=
  ∀ (t δ : ℝ), 0 < t → 0 < δ →
    ∃ (M : ℕ) (η : ℝ), 0 < η ∧
      ∀ (n : ℕ), 0 < (E n).ncard →
        (∀ k : ℕ, 1 ≤ k → k ≤ M →
          |(∑' x : Fin 3 → ℤ, if x ∈ E n then
              (Nat.choose ({y : Fin 3 → ℤ | y ∈ E n ∧ y ≠ x ∧
                ((E n).ncard : ℝ) / 4 *
                  (Real.sqrt (∑ i, (((x i - y i : ℤ) : ℝ)) ^ 2) / Real.sqrt n) ^ 2 ≤ t}).ncard k : ℝ)
            else 0) / ((E n).ncard : ℝ) - t ^ k / (k.factorial : ℝ)| < η) →
        |((Close n t).ncard : ℝ) / ((E n).ncard : ℝ) - (1 - Real.exp (-t))| < δ

/-- Local `k`-tuple factorial-moment asymptotics for integer lattice points on the sphere `E n`
along squarefree `n` with `n % 8 ≠ 7`. -/
def H2 : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ (k : ℕ), 1 ≤ k → ∀ (η : ℝ), 0 < η →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Squarefree n → n % 8 ≠ 7 →
      0 < (E n).ncard ∧
      |(∑' x : Fin 3 → ℤ, if x ∈ E n then
          (Nat.choose ({y : Fin 3 → ℤ | y ∈ E n ∧ y ≠ x ∧
            ((E n).ncard : ℝ) / 4 *
              (Real.sqrt (∑ i, (((x i - y i : ℤ) : ℝ)) ^ 2) / Real.sqrt n) ^ 2 ≤ t}).ncard k : ℝ)
        else 0) / ((E n).ncard : ℝ) - t ^ k / (k.factorial : ℝ)| < η

theorem main : H1 → H2 →
    type_of% @OMA.S_nearest_neighbour_spacing_on_the_sphere_is_exponential_p_0095.main := by
  intro hBonf hMom t δ hδ
  by_cases ht : t ≤ 0
  · refine ⟨1, fun n _ hn _ _ => ?_⟩
    rw [close_eq_empty_of_le_zero hn ht, Set.ncard_empty]
    have hFt : F t = 0 := by
      unfold F
      split_ifs with h0
      · have ht0 : t = 0 := le_antisymm ht h0
        simp [ht0]
      · rfl
    rw [hFt]
    simpa using hδ
  · have htpos : 0 < t := lt_of_not_ge ht
    rcases hBonf t δ htpos hδ with ⟨M, η, hη, hEst⟩
    have hrec : ∀ m : ℕ, 1 ≤ m →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Squarefree n → n % 8 ≠ 7 →
          0 < (E n).ncard ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ m →
            |(∑' x : Fin 3 → ℤ, if x ∈ E n then
                (Nat.choose ({y : Fin 3 → ℤ | y ∈ E n ∧ y ≠ x ∧
                  ((E n).ncard : ℝ) / 4 *
                    (Real.sqrt (∑ i, (((x i - y i : ℤ) : ℝ)) ^ 2) / Real.sqrt n) ^ 2 ≤ t}).ncard k : ℝ)
              else 0) / ((E n).ncard : ℝ) - t ^ k / (k.factorial : ℝ)| < η := by
      intro m hm
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hm' : m' = 0
        · subst hm'
          rcases hMom t htpos 1 (le_refl 1) η hη with ⟨n1, hn1⟩
          refine ⟨n1, fun n hn hnpos hsq hmod => ?_⟩
          obtain ⟨hcard, h1⟩ := hn1 n hn hnpos hsq hmod
          refine ⟨hcard, fun k hk1 hkle => ?_⟩
          have hk : k = 1 := by omega
          subst hk
          exact h1
        · rcases ih (by omega) with ⟨n1, hn1⟩
          rcases hMom t htpos (m' + 1) (by omega) η hη with ⟨n2, hn2⟩
          refine ⟨max n1 n2, fun n hn hnpos hsq hmod => ?_⟩
          obtain ⟨hcard, hall⟩ := hn1 n (le_trans (le_max_left _ _) hn) hnpos hsq hmod
          obtain ⟨_, hlast⟩ := hn2 n (le_trans (le_max_right _ _) hn) hnpos hsq hmod
          refine ⟨hcard, fun k hk1 hkle => ?_⟩
          by_cases hkeq : k = m' + 1
          · subst hkeq; exact hlast
          · exact hall k hk1 (by omega)
    rcases hrec (max 1 M) (le_max_left _ _) with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn hnpos hsq hmod => ?_⟩
    obtain ⟨hcard, hall⟩ := hn₀ n hn hnpos hsq hmod
    have hFt : F t = 1 - Real.exp (-t) := by
      unfold F
      simp [htpos.le]
    rw [hFt]
    exact hEst n hcard (fun k hk1 hkle => hall k hk1 (le_trans hkle (le_max_right _ _)))

end OMA.R_nearest_neighbour_spacing_on_the_sphere_is_exponential_p_0095_R1
