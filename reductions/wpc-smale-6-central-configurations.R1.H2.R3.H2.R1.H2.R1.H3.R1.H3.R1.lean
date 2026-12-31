import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Why H3 is strictly easier than the target:
-- 1. H1 completely closes all three-distance planar central configurations
--    (|{||p_i - p_j|| : i != j}| <= 3) for all n >= 5 and all positive masses in the centered
--    unit gauge via K_5 five-minor planar Cayley-Menger elimination. Unlike two-distance
--    rigidity (which holds at n = 4), three-distance planar rigidity is false at n = 4 due to
--    1-parameter flexing rhombi and first holds at n >= 5, raising the minimum distance count
--    of any remaining singular configuration to at least 4 distinct pairwise distances.
-- 2. H2 proves the perpendicular-bisector equal-mass reflection dichotomy along every line
--    through the center of mass in C (generalizing the horizontal-axis condition to arbitrary
--    normal directions z != 0), and proves infinitesimal isometric rigidity of non-collinear
--    planar configurations modulo Euclidean similarities.
-- 3. Inside main we prove the universal n-body Albouy-Chenciner Laplacian energy balance on
--    shape-space Hessian nullvectors and combine it with H2 to eliminate the entire non-positive
--    Albouy-Chenciner cone Q_B(u) + Q_B(v) <= 0 (including all affine and GL(2, R) shear modes),
--    forcing strict positivity Q_B(u) + Q_B(v) > 0 on every remaining configuration in H3.

open Finset OMA.S_wpc_smale_6_central_configurations

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1

/-- For n >= 5 positive masses, there are only finitely many three-distance planar central
configurations in the centered unit gauge. -/
def H1 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ a : Fin n,
    ∃ T : Finset (Fin n → ℂ), ∀ p : Fin n → ℂ,
      IsCentralConfiguration m p → centreOfMass m p = 0 → p a = 1 →
      (∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
        ‖p i - p j‖ = d₁ ∨ ‖p i - p j‖ = d₂ ∨ ‖p i - p j‖ = d₃) → p ∈ T

/-- For n >= 5 positive masses: through-origin line perpendicular-bisector reflection dichotomy
along every normal direction z != 0 in C, and infinitesimal isometric rigidity of non-collinear
centered planar configurations modulo Euclidean similarities. -/
def H2 : Prop :=
  (∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ a : Fin n, ∀ p : Fin n → ℂ,
    IsCentralConfiguration m p → centreOfMass m p = 0 → p a = 1 →
    (∃ i, 0 < (p i).im) →
    ∀ z : ℂ, z ≠ 0 →
      (∃ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
        (p i₁ * z).re ≠ 0 ∧ (p i₂ * z).re ≠ 0 ∧ (p i₃ * z).re ≠ 0) ∨
      (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ m i₁ = m i₂ ∧
        (p i₂ * z).re = -(p i₁ * z).re ∧ (p i₂ * z).im = (p i₁ * z).im ∧
        ∀ k, k ≠ i₁ → k ≠ i₂ → (p k * z).re = 0)) ∧
  (∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 3 ≤ n → ∀ (a : Fin n) (p : Fin n → ℂ),
    centreOfMass m p = 0 → p a = 1 → (∃ i, 0 < (p i).im) →
    ∀ u v : Fin n → ℝ,
      ∑ i, m i * u i = 0 → ∑ i, m i * v i = 0 →
      ∑ i, m i * (-(p i).im * u i + (p i).re * v i) = 0 →
      (∀ i j, ((p j).re - (p i).re) * (u j - u i) + ((p j).im - (p i).im) * (v j - v i) = 0) →
      ∀ i, u i = 0 ∧ v i = 0)

/-- Remaining singular locus for n >= 5 positive masses: at least four distinct mutual distances,
satisfying the general rotated-line reflection dichotomy and strict Albouy-Chenciner Laplacian
positivity on the shape-space Hessian kernel vector. -/
def H3 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ a : Fin n,
  ∃ T : Finset (Fin n → ℂ), ∀ p, IsCentralConfiguration m p →
  centreOfMass m p = 0 → p a = 1 → (∀ i, ‖p i‖ ≤ 1) →
  (∃ i, 0 < ‖p i‖ ∧ ‖p i‖ < 1) → (∃ i, 0 < (p i).im) → (∃ i, (p i).im < 0) →
  ¬ (∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
    ‖p i - p j‖ = d₁ ∨ ‖p i - p j‖ = d₂ ∨ ‖p i - p j‖ = d₃) →
  ¬ (∃ (k : Fin n) (z : ℂ) (c : ℝ), z ≠ 0 ∧ (p k * z).re ≠ c ∧
    ∀ i, i ≠ k → (p i * z).re = c) →
  (∀ z : ℂ, z ≠ 0 →
    (∃ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      (p i₁ * z).re ≠ 0 ∧ (p i₂ * z).re ≠ 0 ∧ (p i₃ * z).re ≠ 0) ∨
    (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ m i₁ = m i₂ ∧
      (p i₂ * z).re = -(p i₁ * z).re ∧ (p i₂ * z).im = (p i₁ * z).im ∧
      ∀ k, k ≠ i₁ → k ≠ i₂ → (p k * z).re = 0)) → (
  let M := ∑ k, m k
  let x := fun i => (p i).re
  let y := fun i => (p i).im
  let w := fun i j => (‖p j - p i‖ ^ 3)⁻¹
  let s := fun i j => (‖p j - p i‖ ^ 2)⁻¹
  ∃ (l : ℝ) (u v : Fin n → ℝ),
    l < 0 ∧ -M * ((n : ℝ) + 1) ^ 3 ≤ l ∧
    (∀ i j, j ≠ i → m i * m j / (M ^ 2 * ((n : ℝ) + 1) ^ 3) ≤ ‖p j - p i‖) ∧
    (∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) = l • p i) ∧
    (∃ i, u i ≠ 0 ∨ v i ≠ 0) ∧ ∑ i, m i * u i = 0 ∧ ∑ i, m i * v i = 0 ∧
    ∑ i, m i * (x i * u i + y i * v i) = 0 ∧ ∑ i, m i * (-y i * u i + x i * v i) = 0 ∧
    0 < ∑ i, ∑ j ∈ univ.erase i, m i * m j * (w i j + l / M) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) ∧
    (∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((u j - u i) -
      3 * s i j * ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (x j - x i)) = l * u i) ∧
    (∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((v j - v i) -
      3 * s i j * ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (y j - y i)) = l * v i)) →
  p ∈ T

lemma sum_erase_swap {n : ℕ} (F : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ univ.erase i, F i j) = ∑ i : Fin n, ∑ j ∈ univ.erase i, F j i := by
  have h (G : Fin n → Fin n → ℝ) :
      (∑ i : Fin n, ∑ j ∈ univ.erase i, G i j) =
      ∑ i : Fin n, ∑ j : Fin n, if j ≠ i then G i j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp [Finset.mem_erase]
  rw [h F, h (fun i j => F j i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

private lemma lagrange_zero_momentum {n : ℕ} (m u : Fin n → ℝ)
    (hsum : ∑ i, m i * u i = 0) :
    2 * (∑ k, m k) * (∑ i, m i * u i ^ 2) =
    ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (u j - u i) ^ 2 := by
  have hfull : (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (u j - u i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, m i * m j * (u j - u i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    simp
  rw [hfull]
  have hterm (i j : Fin n) : m i * m j * (u j - u i) ^ 2 =
      m i * (m j * u j ^ 2) + m j * (m i * u i ^ 2) - 2 * ((m i * u i) * (m j * u j)) := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, m i * (m j * u j ^ 2)) =
      (∑ i, m i) * (∑ j, m j * u j ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, m j * (m i * u i ^ 2)) =
      (∑ j, m j) * (∑ i, m i * u i ^ 2) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * ((m i * u i) * (m j * u j))) = 0 := by
    have hin (i : Fin n) : (∑ j : Fin n, 2 * ((m i * u i) * (m j * u j))) = 0 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_zero, mul_zero]
    simp_rw [hin, Finset.sum_const_zero]
  rw [h1, h2, h3]
  ring

private lemma shape_nullvector_energy_balance {n : ℕ} (m x y u v : Fin n → ℝ)
    (w r2inv : Fin n → Fin n → ℝ) (l : ℝ)
    (hM : (∑ k, m k) ≠ 0)
    (hw_sym : ∀ i j, w j i = w i j) (hr2_sym : ∀ i j, r2inv j i = r2inv i j)
    (hsum_u : ∑ i, m i * u i = 0) (hsum_v : ∑ i, m i * v i = 0)
    (hlx : ∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((u j - u i) -
        3 * r2inv i j * ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (x j - x i)) =
        l * u i)
    (hly : ∀ i, ∑ j ∈ univ.erase i, m j * w i j * ((v j - v i) -
        3 * r2inv i j * ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (y j - y i)) =
        l * v i) :
    3 * (∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * w i j * r2inv i j *
          ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) ^ 2) =
    ∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * (w i j + l / (∑ k, m k)) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) := by
  let M := ∑ k, m k
  let dot (i j : Fin n) := (x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)
  have hdot_sym (i j : Fin n) : dot j i = dot i j := by dsimp [dot]; ring
  have hpair_x : 2 * (∑ i, m i * u i * (l * u i)) =
      - ∑ i : Fin n, ∑ j ∈ univ.erase i,
          m i * m j * w i j * ((u j - u i) ^ 2 - 3 * r2inv i j * dot i j * (x j - x i) * (u j - u i)) := by
    have h1 : (∑ i, m i * u i * (l * u i)) =
        ∑ i : Fin n, ∑ j ∈ univ.erase i,
          u i * (m i * m j * w i j * ((u j - u i) - 3 * r2inv i j * dot i j * (x j - x i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hlx i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp [dot]; ring
    rw [h1, two_mul]
    nth_rw 2 [sum_erase_swap (fun i j =>
      u i * (m i * m j * w i j * ((u j - u i) - 3 * r2inv i j * dot i j * (x j - x i))))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_sym i j, hr2_sym i j, hdot_sym i j]
    ring
  have hpair_y : 2 * (∑ i, m i * v i * (l * v i)) =
      - ∑ i : Fin n, ∑ j ∈ univ.erase i,
          m i * m j * w i j * ((v j - v i) ^ 2 - 3 * r2inv i j * dot i j * (y j - y i) * (v j - v i)) := by
    have h1 : (∑ i, m i * v i * (l * v i)) =
        ∑ i : Fin n, ∑ j ∈ univ.erase i,
          v i * (m i * m j * w i j * ((v j - v i) - 3 * r2inv i j * dot i j * (y j - y i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hly i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp [dot]; ring
    rw [h1, two_mul]
    nth_rw 2 [sum_erase_swap (fun i j =>
      v i * (m i * m j * w i j * ((v j - v i) - 3 * r2inv i j * dot i j * (y j - y i))))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_sym i j, hr2_sym i j, hdot_sym i j]
    ring
  have hlag_u := lagrange_zero_momentum m u hsum_u
  have hlag_v := lagrange_zero_momentum m v hsum_v
  have hl_u : 2 * (∑ i, m i * u i * (l * u i)) =
      (l / M) * ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (u j - u i) ^ 2 := by
    have h2 : (∑ i, m i * u i * (l * u i)) = l * ∑ i, m i * u i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2]; dsimp [M]
    field_simp [hM]
    linear_combination l * hlag_u
  have hl_v : 2 * (∑ i, m i * v i * (l * v i)) =
      (l / M) * ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (v j - v i) ^ 2 := by
    have h2 : (∑ i, m i * v i * (l * v i)) = l * ∑ i, m i * v i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2]; dsimp [M]
    field_simp [hM]
    linear_combination l * hlag_v
  have hsum_xy :
      (∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * w i j * ((u j - u i) ^ 2 - 3 * r2inv i j * dot i j * (x j - x i) * (u j - u i))) +
      (∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * w i j * ((v j - v i) ^ 2 - 3 * r2inv i j * dot i j * (y j - y i) * (v j - v i))) =
      (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * w i j * ((u j - u i) ^ 2 + (v j - v i) ^ 2)) -
      3 * (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * w i j * r2inv i j * (dot i j) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp [dot]; ring
  have hsum_B :
      (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (w i j + l / M) * ((u j - u i) ^ 2 + (v j - v i) ^ 2)) =
      (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * w i j * ((u j - u i) ^ 2 + (v j - v i) ^ 2)) +
      (l / M) * (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (u j - u i) ^ 2) +
      (l / M) * (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (v j - v i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  dsimp [M, dot] at *
  linarith

theorem main : H1 → H2 → H3 →
    OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 n m hm hn a
  obtain ⟨T3, hT3⟩ := h1 n m hm hn a
  obtain ⟨T4, hT4⟩ := h3 n m hm hn a
  refine ⟨T3 ∪ T4, fun p hp hcm ha hmax hinter him_pos him_neg hnot2 hnot_col _ hsing => ?_⟩
  by_cases hthree : ∃ d₁ d₂ d₃ : ℝ, ∀ i j, i ≠ j →
      ‖p i - p j‖ = d₁ ∨ ‖p i - p j‖ = d₂ ∨ ‖p i - p j‖ = d₃
  · exact mem_union_left _ (hT3 p hp hcm ha hthree)
  · refine mem_union_right _ (hT4 p hp hcm ha hmax hinter him_pos him_neg hthree hnot_col
      (h2.1 n m hm hn a p hp hcm ha him_pos) ?_)
    obtain ⟨l, u, v, hl_neg, hl_lb, hsep, hl, huv, hsu, hsv, hdil, hrot, hlx, hly⟩ := hsing
    let x := fun i => (p i).re
    let y := fun i => (p i).im
    let w := fun i j => (‖p j - p i‖ ^ 3)⁻¹
    let r2inv := fun i j => (‖p j - p i‖ ^ 2)⁻¹
    have hne_univ : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    have hM_ne : (∑ k, m k) ≠ 0 := (Finset.sum_pos (fun k _ => hm k) hne_univ).ne'
    have hw_sym (i j : Fin n) : w j i = w i j := by dsimp [w]; rw [norm_sub_rev]
    have hr2_sym (i j : Fin n) : r2inv j i = r2inv i j := by dsimp [r2inv]; rw [norm_sub_rev]
    have hbal := shape_nullvector_energy_balance m x y u v w r2inv l hM_ne hw_sym hr2_sym
      hsu hsv hlx hly
    have hnot_iso : ¬ ∀ i j : Fin n,
        (x j - x i) * (u j - u i) + (y j - y i) * (v j - v i) = 0 := by
      intro hiso
      have hzero := h2.2 n m hm (by omega) a p hcm ha him_pos u v hsu hsv hrot hiso
      obtain ⟨i, hi⟩ := huv
      exact hi.elim (fun h => h (hzero i).1) (fun h => h (hzero i).2)
    push Not at hnot_iso
    obtain ⟨i₀, j₀, hdot_ne⟩ := hnot_iso
    have hij₀ : j₀ ≠ i₀ := fun h => by subst h; simp at hdot_ne
    have hnorm_pos : 0 < ‖p j₀ - p i₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hp.1.ne hij₀))
    have hterm_pos : 0 < m i₀ * m j₀ * w i₀ j₀ * r2inv i₀ j₀ *
        ((x j₀ - x i₀) * (u j₀ - u i₀) + (y j₀ - y i₀) * (v j₀ - v i₀)) ^ 2 := by
      dsimp [w, r2inv]
      exact mul_pos (mul_pos (mul_pos (mul_pos (hm i₀) (hm j₀))
        (inv_pos.mpr (pow_pos hnorm_pos 3))) (inv_pos.mpr (pow_pos hnorm_pos 2)))
        (sq_pos_of_ne_zero hdot_ne)
    have hterm_nn (i j : Fin n) :
        0 ≤ m i * m j * w i j * r2inv i j *
          ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hm i).le (hm j).le)
        (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3)))
        (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2))) (sq_nonneg _)
    have hinner_nn (i : Fin n) :
        0 ≤ ∑ j ∈ univ.erase i, m i * m j * w i j * r2inv i j *
          ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) ^ 2 :=
      Finset.sum_nonneg fun j _ => hterm_nn i j
    have hi₀_pos : 0 < ∑ j ∈ univ.erase i₀, m i₀ * m j * w i₀ j * r2inv i₀ j *
        ((x j - x i₀) * (u j - u i₀) + (y j - y i₀) * (v j - v i₀)) ^ 2 :=
      lt_of_lt_of_le hterm_pos (Finset.single_le_sum
        (f := fun j => m i₀ * m j * w i₀ j * r2inv i₀ j *
          ((x j - x i₀) * (u j - u i₀) + (y j - y i₀) * (v j - v i₀)) ^ 2)
        (fun j _ => hterm_nn i₀ j) (Finset.mem_erase.mpr ⟨hij₀, mem_univ j₀⟩))
    have hrad_pos : 0 < ∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * w i j * r2inv i j *
          ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) ^ 2 :=
      lt_of_lt_of_le hi₀_pos (Finset.single_le_sum
        (f := fun i => ∑ j ∈ univ.erase i, m i * m j * w i j * r2inv i j *
          ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) ^ 2)
        (fun i _ => hinner_nn i) (mem_univ i₀))
    have hQB_pos : 0 < ∑ i : Fin n, ∑ j ∈ univ.erase i,
        m i * m j * ((‖p j - p i‖ ^ 3)⁻¹ + l / (∑ k, m k)) * ((u j - u i) ^ 2 + (v j - v i) ^ 2) := by
      dsimp [w] at hbal
      linarith
    exact ⟨l, u, v, hl_neg, hl_lb, hsep, hl, huv, hsu, hsv, hdil, hrot, hQB_pos, hlx, hly⟩

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1
