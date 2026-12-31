import OMAReductions.R_neural_code_max_closed_dimension_grows_R2
import Mathlib

/-!
Reduction of the pairwise-good maximal intersection case of Jeffs,
arXiv:2111.01010, Conjecture 6.2 (closed case, n >= 2), building on the
parent reduction by @Alex-Bouchet and statement by @Qwert-ly.

We establish a general tag-cover realization theorem (`maxCoverBound`):
if a finite code containing the empty word is covered downwards by
k >= 3 words whose nonempty-family intersections all belong to the code,
then it admits a closed convex realization in R^{k - 1}. The construction
works inside the affine hyperplane {y : sum y_j = 1} intersected with the
ball centered at the barycenter through the simplex vertices, and cuts
isolated tangent caps along rational circles near each vertex.

Combining this with the width and pairwise-good hypotheses yields:
* Finset.univ is not in C, and every missing intersection is nonempty and
  involves at least one nonmaximal word;
* n >= 4 in all cases;
* splitting on whether all nonempty-family intersections of maximal words
  belong to C gives H1 (max-intersection-complete, where we additionally
  prove n >= 5 via an antichain bound on Fin 4 and d + 1 <= #Max(C))
  and H2 (some family of at least 3 maximal words has a missing
  intersection).
-/

namespace OMA.R_neural_code_max_closed_dimension_grows_R2_H1_R1

open OMA.S_neural_code_max_closed_dimension_grows

section CoverBound

/-- Rational circle coordinates (u(t), w(t)) with u(t)^2 + w(t)^2 = 1. -/
private noncomputable def circU (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
private noncomputable def circW (t : ℝ) : ℝ := (2 * t) / (1 + t ^ 2)

private lemma circ_norm (t : ℝ) : circU t ^ 2 + circW t ^ 2 = 1 := by
  have hd : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [circU, circW]
  field_simp [hd]
  ring

private lemma circU_lt_of_lt {s t : ℝ} (hs : 0 < s) (hst : s < t) : circU t < circU s := by
  have hs' : 0 < 1 + s ^ 2 := by positivity
  have ht' : 0 < 1 + t ^ 2 := by positivity
  simp only [circU]
  rw [div_lt_div_iff₀ ht' hs']
  nlinarith

private lemma circU_ge_one_sub {t : ℝ} : 1 - 2 * t ^ 2 ≤ circU t := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  simp only [circU]
  rw [le_div_iff₀ hd]
  nlinarith

private lemma circW_le_two_mul {t : ℝ} (ht : 0 ≤ t) : circW t ≤ 2 * t := by
  simp only [circW]
  exact div_le_self (by positivity) (by nlinarith)

private lemma circW_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ circW t :=
  div_nonneg (by positivity) (by positivity)

private lemma pt_ne_arith {k t R v : ℝ} (hk3 : 3 ≤ k) (ht0 : 0 < t) (ht : t ≤ 1 / (8 * k))
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hv1 : v ≤ 1) :
    1 / k - circU t * (1 / k) + (circW t * R) * v < 1 / (k + 1) - 1 / (4 * (k + 1)) := by
  have hk_pos : 0 < k := by linarith
  have hk1_pos : 0 < k + 1 := by linarith
  have htsq : t ^ 2 ≤ 1 / (64 * k ^ 2) := by
    have : t ^ 2 ≤ (1 / (8 * k)) ^ 2 := by nlinarith
    calc t ^ 2 ≤ (1 / (8 * k)) ^ 2 := this
      _ = 1 / (64 * k ^ 2) := by ring
  have hu_ge : 1 - 2 * t ^ 2 ≤ circU t := circU_ge_one_sub
  have hw_le : circW t ≤ 2 * t := circW_le_two_mul (le_of_lt ht0)
  have hw_nn : 0 ≤ circW t := circW_nonneg (le_of_lt ht0)
  have hpart1 : 1 / k - circU t * (1 / k) ≤ 1 / (32 * k ^ 3) := by
    have h1 : 1 - circU t ≤ 2 * t ^ 2 := by linarith
    have h2 : (1 - circU t) * (1 / k) ≤ (2 * t ^ 2) * (1 / k) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 * t ^ 2) * (1 / k) ≤ 2 * (1 / (64 * k ^ 2)) * (1 / k) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : 2 * (1 / (64 * k ^ 2)) * (1 / k) = 1 / (32 * k ^ 3) := by ring
    linarith
  have hpart2 : (circW t * R) * v ≤ 1 / (4 * k) := by
    have h1 : circW t * R ≤ circW t := mul_le_of_le_one_right hw_nn hR1
    have h2 : circW t * R * v ≤ circW t * R :=
      mul_le_of_le_one_right (mul_nonneg hw_nn hR0) hv1
    have h3 : 2 * t ≤ 1 / (4 * k) := by
      have : 2 * (1 / (8 * k)) = 1 / (4 * k) := by ring
      linarith
    linarith
  have h3 : 1 / (k + 1) - 1 / (4 * (k + 1)) = 3 / (4 * (k + 1)) := by
    field_simp [ne_of_gt hk1_pos]; ring
  rw [h3]
  have h4 : 1 / (4 * k) ≤ 1 / (3 * (k + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h5 : 1 / (32 * k ^ 3) < 1 / (4 * (k + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h6 : 1 / (3 * (k + 1)) + 1 / (4 * (k + 1)) = 7 / (12 * (k + 1)) := by
    field_simp [ne_of_gt hk1_pos]; ring
  have h7 : 7 / (12 * (k + 1)) < 3 / (4 * (k + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

private def dotE {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ l : Fin k, u l * v l

private def n2E {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) : ℝ := dotE u u

private lemma n2E_sub_add {k : ℕ} (y c d : EuclideanSpace ℝ (Fin k)) :
    n2E (y - (c + d)) = n2E (y - c) - 2 * dotE d (y - c) + n2E d := by
  simp only [n2E, dotE, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change (y l - (c l + d l)) * (y l - (c l + d l)) =
    (y l - c l) * (y l - c l) - 2 * (d l * (y l - c l)) + d l * d l
  ring

private lemma n2E_tri {k : ℕ} (x p q : EuclideanSpace ℝ (Fin k)) :
    n2E (p - q) ≤ 2 * n2E (x - p) + 2 * n2E (x - q) := by
  simp only [n2E, dotE, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  change (p l - q l) * (p l - q l) ≤
    2 * ((x l - p l) * (x l - p l)) + 2 * ((x l - q l) * (x l - q l))
  nlinarith [sq_nonneg ((x l - p l) + (x l - q l))]

private lemma coord_close_of_n2E {k : ℕ} (y p : EuclideanSpace ℝ (Fin k)) {eps : ℝ}
    (hcl : n2E (y - p) < 2 * eps)
    (heps : eps ≤ 1 / (32 * ((k : ℝ) + 1) ^ 2)) (l : Fin k) :
    |y l - p l| < 1 / (4 * ((k : ℝ) + 1)) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsq : (y l - p l) ^ 2 ≤ n2E (y - p) := by
    have h1 : (y l - p l) ^ 2 = (y - p) l * (y - p) l := by
      change (y l - p l) ^ 2 = (y l - p l) * (y l - p l); ring
    rw [h1]
    exact Finset.single_le_sum (f := fun j => (y - p) j * (y - p) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ l)
  have hlt : (y l - p l) ^ 2 < (1 / (4 * ((k : ℝ) + 1))) ^ 2 := by
    have h1 : (1 / (4 * ((k : ℝ) + 1))) ^ 2 = 2 * (1 / (32 * ((k : ℝ) + 1) ^ 2)) := by
      have hd : (k : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hd]; ring
    linarith
  exact abs_lt_of_sq_lt_sq hlt (by positivity)

private lemma exists_affine_hyperplane (k : ℕ) (hk : 3 ≤ k) :
    let c : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ : Fin k => (1 : ℝ) / (k : ℝ))
    ∃ (F : EuclideanSpace ℝ (Fin (k - 1)) → EuclideanSpace ℝ (Fin k)),
      Continuous F ∧
      (∀ x, ∑ j : Fin k, F x j = 1) ∧
      (∀ x y (a b : ℝ), a + b = 1 → F (a • x + b • y) = a • F x + b • F y) ∧
      (∀ y : EuclideanSpace ℝ (Fin k), ∑ j : Fin k, y j = 1 → ∃ x, F x = y) ∧
      (∀ x, n2E (F x - c) = ‖x‖ ^ 2) := by
  intro c
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  let sumLin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ j : Fin k, w j
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [Finset.mul_sum] }
  let H0 : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := LinearMap.ker sumLin
  have hsum_surj : Function.Surjective sumLin := by
    intro r
    let j0 : Fin k := ⟨0, by omega⟩
    refine ⟨WithLp.toLp 2 (Pi.single j0 r), ?_⟩
    simp [sumLin]
  have hdim_H0 : Module.finrank ℝ H0 = k - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker sumLin
    rw [LinearMap.range_eq_top.mpr hsum_surj, finrank_top, Module.finrank_self,
        finrank_euclideanSpace_fin] at hrn
    dsimp only [H0]
    omega
  have hdim_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin (k - 1))) = Module.finrank ℝ H0 := by
    rw [finrank_euclideanSpace_fin, hdim_H0]
  let b1 := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (k - 1)))
  let b2 := stdOrthonormalBasis ℝ H0
  let iso : EuclideanSpace ℝ (Fin (k - 1)) ≃ₗᵢ[ℝ] H0 :=
    b1.equiv (b2.reindex (Fintype.equivOfCardEq (by simp [hdim_eq]))) (Equiv.refl _)
  refine ⟨fun x => c + (iso x).val,
    continuous_const.add (continuous_subtype_val.comp iso.continuous), ?_, ?_, ?_, ?_⟩
  · intro x
    have hw : ∑ j : Fin k, (iso x).val j = 0 := (iso x).property
    change ∑ j : Fin k, (c j + (iso x).val j) = 1
    rw [Finset.sum_add_distrib, hw, add_zero]
    simp [c, hk_ne]
  · intro x y a b hab
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
    ext j
    change (1 : ℝ) / (k : ℝ) + (a * (iso x).val j + b * (iso y).val j) =
      a * ((1 : ℝ) / (k : ℝ) + (iso x).val j) + b * ((1 : ℝ) / (k : ℝ) + (iso y).val j)
    have h1 : (1 : ℝ) / (k : ℝ) = a * ((1 : ℝ) / (k : ℝ)) + b * ((1 : ℝ) / (k : ℝ)) := by
      rw [← add_mul, hab, one_mul]
    linarith
  · intro y hy
    have hw : y - c ∈ H0 := by
      change ∑ j : Fin k, (y j - c j) = 0
      rw [Finset.sum_sub_distrib, hy]
      simp [c, hk_ne]
    refine ⟨iso.symm ⟨y - c, hw⟩, ?_⟩
    simp [iso.apply_symm_apply]
  · intro x
    have hsub : c + (iso x).val - c = (iso x).val := add_sub_cancel_left c (iso x).val
    rw [hsub]
    have h1 : ‖(iso x).val‖ = ‖x‖ := iso.norm_map x
    rw [← h1]
    change ∑ l : Fin k, (iso x).val l * (iso x).val l = ‖(iso x).val‖ ^ 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]

/-- Any code containing the empty word that is covered downwards by k >= 3
words whose nonempty-family intersections all lie in C is realizable in
dimension k - 1. -/
lemma maxCoverBound {n k : ℕ} (hk : 3 ≤ k) {C : Set (Finset (Fin n))}
    (he : ∅ ∈ C) (T : Fin k → Finset (Fin n))
    (cover : ∀ s ∈ C, ∃ j : Fin k, s ⊆ T j)
    (meets : ∀ I : Finset (Fin k), I.Nonempty →
      (Finset.univ.filter fun i : Fin n => ∀ j ∈ I, i ∈ T j) ∈ C) :
    RealizableIn C (k - 1) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  -- Center c = (1/k, ..., 1/k), radius R = sqrt((k-1)/k), threshold delta = 1/(k+1).
  let c : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ : Fin k => (1 : ℝ) / (k : ℝ))
  let R2 : ℝ := ((k : ℝ) - 1) / (k : ℝ)
  have hR2_pos : 0 < R2 := div_pos (by linarith) hk_pos
  let R : ℝ := Real.sqrt R2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hR_sq : R ^ 2 = R2 := Real.sq_sqrt (le_of_lt hR2_pos)
  let delta : ℝ := 1 / ((k : ℝ) + 1)
  have hdelta_pos : 0 < delta := div_pos one_pos hk1_pos
  -- Opaque affine isometry F : R^{k-1} -> H = {y : sum y_j = 1}.
  obtain ⟨F, hF_cont, hF_sum, hF_aff, hF_surj, hnorm_eq⟩ := exists_affine_hyperplane k hk
  -- Unit vectors ej - c (norm R) and orthogonal unit vectors vj in H0.
  let ej (j : Fin k) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun l : Fin k => if l = j then (1 : ℝ) - 1 / (k : ℝ) else -(1 / (k : ℝ)))
  have hej_sum (j : Fin k) : ∑ l : Fin k, ej j l = 0 := by
    change ∑ l : Fin k, (if l = j then (1 : ℝ) - 1 / (k : ℝ) else -(1 / (k : ℝ))) = 0
    have hsplit : (∑ l : Fin k, if l = j then (1 : ℝ) else 0) = 1 := by simp
    calc ∑ l : Fin k, (if l = j then (1 : ℝ) - 1 / (k : ℝ) else -(1 / (k : ℝ)))
        = ∑ l : Fin k, ((if l = j then (1 : ℝ) else 0) - 1 / (k : ℝ)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            split_ifs <;> ring
      _ = (∑ l : Fin k, if l = j then (1 : ℝ) else 0) - ∑ _l : Fin k, (1 : ℝ) / (k : ℝ) :=
            Finset.sum_sub_distrib _ _
      _ = 1 - 1 := by simp [hsplit, hk_ne]
      _ = 0 := sub_self 1
  have hej_norm_sq (j : Fin k) : ∑ l : Fin k, (ej j l) ^ 2 = R2 := by
    change ∑ l : Fin k, (if l = j then (1 : ℝ) - 1 / (k : ℝ) else -(1 / (k : ℝ))) ^ 2 = R2
    calc ∑ l : Fin k, (if l = j then (1 : ℝ) - 1 / (k : ℝ) else -(1 / (k : ℝ))) ^ 2
        = ∑ l : Fin k, ((if l = j then (1 : ℝ) - 2 / (k : ℝ) else 0) + 1 / (k : ℝ) ^ 2) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            split_ifs <;> ring
      _ = (1 - 2 / (k : ℝ)) + (k : ℝ) * (1 / (k : ℝ) ^ 2) := by
            rw [Finset.sum_add_distrib]
            simp
      _ = R2 := by
            simp only [R2]
            field_simp [hk_ne]
            ring
  let s1 (j : Fin k) : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let s2 (j : Fin k) : Fin k := ⟨(j.val + 2) % k, Nat.mod_lt _ (by omega)⟩
  have hs1_ne_j (j : Fin k) : s1 j ≠ j := by
    intro h
    have hv : (j.val + 1) % k = j.val := congrArg Fin.val h
    have hj := j.isLt
    by_cases hlt : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : j.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hs2_ne_j (j : Fin k) : s2 j ≠ j := by
    intro h
    have hv : (j.val + 2) % k = j.val := congrArg Fin.val h
    have hj := j.isLt
    by_cases hlt : j.val + 2 < k
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : j.val + 2 = k + (j.val + 2 - k) := by omega
      have hlt2 : j.val + 2 - k < k := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2] at hv; omega
  have hs1_ne_s2 (j : Fin k) : s1 j ≠ s2 j := by
    intro h
    have hv : (j.val + 1) % k = (j.val + 2) % k := congrArg Fin.val h
    have hj := j.isLt
    by_cases h1 : j.val + 1 < k
    · by_cases h2 : j.val + 2 < k
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · have : j.val + 2 = k := by omega
        rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hv; omega
    · have h1e : j.val + 1 = k := by omega
      have h2e : j.val + 2 = k + 1 := by omega
      rw [h1e, Nat.mod_self, h2e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
      omega
  let invS2 : ℝ := 1 / Real.sqrt 2
  have hinvS2_sq : invS2 ^ 2 = 1 / 2 := by
    simp only [invS2, div_pow, one_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hinvS2_pos : 0 < invS2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  have hinvS2_le1 : invS2 ≤ 1 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_one_of_le₀ this (Real.sqrt_nonneg 2)
  let vj (j : Fin k) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun l : Fin k => if l = s1 j then invS2 else if l = s2 j then -invS2 else 0)
  have hvj_sum (j : Fin k) : ∑ l : Fin k, vj j l = 0 := by
    change ∑ l : Fin k, (if l = s1 j then invS2 else if l = s2 j then -invS2 else 0) = 0
    have hne := hs1_ne_s2 j
    calc ∑ l : Fin k, (if l = s1 j then invS2 else if l = s2 j then -invS2 else 0)
        = (∑ l : Fin k, if l = s1 j then invS2 else 0) +
          (∑ l : Fin k, if l = s2 j then -invS2 else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases h1 : l = s1 j
            · subst h1; simp [hne]
            · simp [h1]
      _ = invS2 + (-invS2) := by simp
      _ = 0 := add_neg_cancel _
  have hvj_norm_sq (j : Fin k) : ∑ l : Fin k, (vj j l) ^ 2 = 1 := by
    change ∑ l : Fin k, (if l = s1 j then invS2 else if l = s2 j then -invS2 else 0) ^ 2 = 1
    have hne := hs1_ne_s2 j
    calc ∑ l : Fin k, (if l = s1 j then invS2 else if l = s2 j then -invS2 else 0) ^ 2
        = (∑ l : Fin k, if l = s1 j then invS2 ^ 2 else 0) +
          (∑ l : Fin k, if l = s2 j then invS2 ^ 2 else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases h1 : l = s1 j
            · subst h1; simp [hne]
            · by_cases h2 : l = s2 j
              · subst h2; simp [h1]
              · simp [h1, h2]
      _ = invS2 ^ 2 + invS2 ^ 2 := by simp
      _ = 1 := by rw [hinvS2_sq]; ring
  have hej_vj_dot (j : Fin k) : ∑ l : Fin k, ej j l * vj j l = 0 := by
    change ∑ l : Fin k, (if l = j then (1 : ℝ) - 1 / (k : ℝ) else -(1 / (k : ℝ))) *
      (if l = s1 j then invS2 else if l = s2 j then -invS2 else 0) = 0
    have h1j := hs1_ne_j j
    have h2j := hs2_ne_j j
    calc ∑ l : Fin k, (if l = j then (1 : ℝ) - 1 / (k : ℝ) else -(1 / (k : ℝ))) *
          (if l = s1 j then invS2 else if l = s2 j then -invS2 else 0)
        = ∑ l : Fin k, (-(1 / (k : ℝ))) * vj j l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases hl : l = j
            · subst hl; simp [vj, h1j.symm, h2j.symm]
            · simp [vj, hl]
      _ = (-(1 / (k : ℝ))) * ∑ l : Fin k, vj j l := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hvj_sum, mul_zero]
  -- Parameterize distinct points w_s on the sphere S_{k-2} inside H_0.
  let Cpos := {s : Finset (Fin n) // s ∈ C ∧ s ≠ ∅}
  let : Fintype Cpos := Fintype.ofFinite Cpos
  let enc : Cpos ≃ Fin (Fintype.card Cpos) := Fintype.equivFin Cpos
  let denom : ℝ := 8 * (k : ℝ) * ((Fintype.card Cpos : ℝ) + 1)
  have hdenom_pos : 0 < denom := by positivity
  let th (s : Cpos) : ℝ := ((enc s).val + 1 : ℝ) / denom
  have hth_pos (s : Cpos) : 0 < th s := by
    exact div_pos (by positivity) hdenom_pos
  have hth_le (s : Cpos) : th s ≤ 1 / (8 * (k : ℝ)) := by
    have hle : ((enc s).val + 1 : ℝ) ≤ (Fintype.card Cpos : ℝ) + 1 := by
      have : (enc s).val < Fintype.card Cpos := (enc s).isLt
      exact_mod_cast (by omega : (enc s).val + 1 ≤ Fintype.card Cpos + 1)
    simp only [th, denom]
    rw [div_le_div_iff₀ hdenom_pos (by positivity : (0 : ℝ) < 8 * (k : ℝ))]
    nlinarith
  have hth_inj : Function.Injective th := by
    intro a b h
    simp only [th] at h
    have hval : ((enc a).val + 1 : ℝ) = ((enc b).val + 1 : ℝ) :=
      (div_left_inj' (ne_of_gt hdenom_pos)).mp h
    have hnat : (enc a).val = (enc b).val := by
      have : (enc a).val + 1 = (enc b).val + 1 := by exact_mod_cast hval
      omega
    exact enc.injective (Fin.ext hnat)
  let tagOf (s : Cpos) : Fin k := (cover s.val s.property.1).choose
  have htag_sub (s : Cpos) : s.val ⊆ T (tagOf s) := (cover s.val s.property.1).choose_spec
  let dir (s : Cpos) : EuclideanSpace ℝ (Fin k) :=
    circU (th s) • ej (tagOf s) + (circW (th s) * R) • vj (tagOf s)
  have hdir_sum (s : Cpos) : ∑ l : Fin k, dir s l = 0 := by
    change ∑ l : Fin k, (circU (th s) * ej (tagOf s) l + (circW (th s) * R) * vj (tagOf s) l) = 0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hej_sum, hvj_sum]
    ring
  have hdir_norm_sq (s : Cpos) : ∑ l : Fin k, (dir s l) ^ 2 = R2 := by
    change ∑ l : Fin k, (circU (th s) * ej (tagOf s) l + (circW (th s) * R) * vj (tagOf s) l) ^ 2 = R2
    calc ∑ l : Fin k, (circU (th s) * ej (tagOf s) l + (circW (th s) * R) * vj (tagOf s) l) ^ 2
        = circU (th s) ^ 2 * (∑ l : Fin k, (ej (tagOf s) l) ^ 2) +
          2 * circU (th s) * (circW (th s) * R) * (∑ l : Fin k, ej (tagOf s) l * vj (tagOf s) l) +
          (circW (th s) * R) ^ 2 * (∑ l : Fin k, (vj (tagOf s) l) ^ 2) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
      _ = circU (th s) ^ 2 * R2 + 0 + circW (th s) ^ 2 * R2 := by
            rw [hej_norm_sq, hej_vj_dot, hvj_norm_sq, mul_pow, hR_sq]
            ring
      _ = (circU (th s) ^ 2 + circW (th s) ^ 2) * R2 := by ring
      _ = R2 := by rw [circ_norm, one_mul]
  -- Point p(s) = c + dir(s), its coordinate bounds and pairwise distinctness.
  let pt (s : Cpos) : EuclideanSpace ℝ (Fin k) := c + dir s
  have hpt_j (s : Cpos) : pt s (tagOf s) > delta + 1 / (2 * ((k : ℝ) + 1)) := by
    have htv := hth_le s
    have htp := hth_pos s
    have htsq : th s ^ 2 ≤ 1 / (64 * (k : ℝ) ^ 2) := by
      have : th s ^ 2 ≤ (1 / (8 * (k : ℝ))) ^ 2 := by nlinarith
      calc th s ^ 2 ≤ (1 / (8 * (k : ℝ))) ^ 2 := this
        _ = 1 / (64 * (k : ℝ) ^ 2) := by ring
    have hu_ge : 1 - 2 * th s ^ 2 ≤ circU (th s) := by
      have hd : 0 < 1 + th s ^ 2 := by positivity
      simp only [circU]
      rw [le_div_iff₀ hd]
      nlinarith
    have hvd : vj (tagOf s) (tagOf s) = 0 := by
      change (if tagOf s = s1 (tagOf s) then invS2 else
        if tagOf s = s2 (tagOf s) then -invS2 else 0) = 0
      simp [(hs1_ne_j (tagOf s)).symm, (hs2_ne_j (tagOf s)).symm]
    have hed : ej (tagOf s) (tagOf s) = 1 - 1 / (k : ℝ) := by
      change (if tagOf s = tagOf s then (1 : ℝ) - 1 / (k : ℝ) else -(1 / (k : ℝ))) = 1 - 1 / (k : ℝ)
      simp
    have hval : pt s (tagOf s) = 1 / (k : ℝ) + circU (th s) * (1 - 1 / (k : ℝ)) := by
      change 1 / (k : ℝ) + (circU (th s) * ej (tagOf s) (tagOf s) +
        (circW (th s) * R) * vj (tagOf s) (tagOf s)) = _
      rw [hed, hvd]; ring
    rw [hval]
    have hcoef_pos : 0 < 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by linarith)
      linarith
    have hlo : 1 - 1 / (32 * (k : ℝ) ^ 2) ≤ 1 - 2 * th s ^ 2 := by
      have hmul : 2 * (1 / (64 * (k : ℝ) ^ 2)) = 1 / (32 * (k : ℝ) ^ 2) := by ring
      linarith [htsq]
    have hge1 : 1 - 1 / (32 * (k : ℝ) ^ 2) ≤ circU (th s) := le_trans hlo hu_ge
    have hbound : 1 / (k : ℝ) + (1 - 1 / (32 * (k : ℝ) ^ 2)) * (1 - 1 / (k : ℝ)) >
        delta + 1 / (2 * ((k : ℝ) + 1)) := by
      simp only [delta]
      have h1 : 1 - 1 / (32 * (k : ℝ) ^ 2) ≥ 31 / 32 := by
        have : 1 / (32 * (k : ℝ) ^ 2) ≤ 1 / 32 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          nlinarith
        linarith
      have h2 : 1 / (k : ℝ) + (31 / 32) * (1 - 1 / (k : ℝ)) ≥ 31 / 32 := by
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        nlinarith
      have h3 : 1 / ((k : ℝ) + 1) + 1 / (2 * ((k : ℝ) + 1)) = 3 / (2 * ((k : ℝ) + 1)) := by
        field_simp [ne_of_gt hk1_pos]; ring
      rw [h3]
      have h4 : 3 / (2 * ((k : ℝ) + 1)) ≤ 3 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith
    nlinarith
  have hpt_ne (s : Cpos) (l : Fin k) (hl : l ≠ tagOf s) :
      pt s l < delta - 1 / (4 * ((k : ℝ) + 1)) := by
    have hR_le1 : R ≤ 1 := by
      have hle : R2 ≤ 1 := by
        show ((k : ℝ) - 1) / (k : ℝ) ≤ 1
        exact (div_le_one hk_pos).mpr (by linarith)
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hle
    have hv_le : vj (tagOf s) l ≤ 1 := by
      change (if l = s1 (tagOf s) then invS2 else
        if l = s2 (tagOf s) then -invS2 else 0) ≤ 1
      by_cases h1 : l = s1 (tagOf s)
      · rw [if_pos h1]; exact hinvS2_le1
      · rw [if_neg h1]
        by_cases h2 : l = s2 (tagOf s)
        · rw [if_pos h2]; linarith [hinvS2_pos]
        · rw [if_neg h2]; norm_num
    have hed : ej (tagOf s) l = -(1 / (k : ℝ)) := by
      change (if l = tagOf s then (1 : ℝ) - 1 / (k : ℝ) else -(1 / (k : ℝ))) = -(1 / (k : ℝ))
      rw [if_neg hl]
    have hval : pt s l = 1 / (k : ℝ) - circU (th s) * (1 / (k : ℝ)) +
        (circW (th s) * R) * vj (tagOf s) l := by
      change 1 / (k : ℝ) + (circU (th s) * ej (tagOf s) l +
        (circW (th s) * R) * vj (tagOf s) l) = _
      rw [hed]; ring
    rw [hval]
    exact pt_ne_arith hk_ge3 (hth_pos s) (hth_le s) (le_of_lt hR_pos) hR_le1 hv_le
  have hpt_inj : Function.Injective pt := by
    intro a b h
    have hdir : dir a = dir b := by
      ext l
      have hl := congrFun (congrArg WithLp.ofLp h) l
      change c l + dir a l = c l + dir b l at hl
      linarith
    have htag : tagOf a = tagOf b := by
      by_contra hne
      have ha := hpt_j a
      have hb := hpt_ne b (tagOf a) hne
      rw [show pt b = pt a from h.symm] at hb
      have hp1 : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
      have hp2 : (0 : ℝ) < 1 / (4 * ((k : ℝ) + 1)) := by positivity
      linarith
    have hj_eq := congrFun (congrArg WithLp.ofLp hdir) (tagOf b)
    have hvd : vj (tagOf b) (tagOf b) = 0 := by
      change (if tagOf b = s1 (tagOf b) then invS2 else
        if tagOf b = s2 (tagOf b) then -invS2 else 0) = 0
      simp [(hs1_ne_j (tagOf b)).symm, (hs2_ne_j (tagOf b)).symm]
    have hed : ej (tagOf b) (tagOf b) = 1 - 1 / (k : ℝ) := by
      change (if tagOf b = tagOf b then (1 : ℝ) - 1 / (k : ℝ) else -(1 / (k : ℝ))) = 1 - 1 / (k : ℝ)
      simp
    dsimp only [dir] at hj_eq
    rw [htag] at hj_eq
    change circU (th a) * ej (tagOf b) (tagOf b) + (circW (th a) * R) * vj (tagOf b) (tagOf b) =
      circU (th b) * ej (tagOf b) (tagOf b) + (circW (th b) * R) * vj (tagOf b) (tagOf b) at hj_eq
    rw [hed, hvd] at hj_eq
    have hcoef_ne : (1 : ℝ) - 1 / (k : ℝ) ≠ 0 := by
      have : 1 / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by linarith)
      linarith
    have hu_eq : circU (th a) = circU (th b) := by
      have : (circU (th a) - circU (th b)) * (1 - 1 / (k : ℝ)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hcoef_ne)
    have ht_eq : th a = th b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_gt (circU_lt_of_lt (hth_pos a) hlt) hu_eq
      · exact ne_of_lt (circU_lt_of_lt (hth_pos b) hgt) hu_eq
    exact hth_inj ht_eq
  -- Choose epsilon > 0 separating all caps and keeping each cap inside its tag region.
  let d2 (a b : Cpos) : ℝ := ∑ l : Fin k, (pt a l - pt b l) ^ 2
  have hd2_pos {a b : Cpos} (hne : a ≠ b) : 0 < d2 a b := by
    by_contra hle
    push Not at hle
    have hnn (l : Fin k) : 0 ≤ (pt a l - pt b l) ^ 2 := sq_nonneg _
    have hz : ∑ l : Fin k, (pt a l - pt b l) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun l _ => hnn l)
    have heq : pt a = pt b := by
      ext l
      have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn l)).mp hz l (Finset.mem_univ l)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hl)
    exact hne (hpt_inj heq)
  let baseEps : ℝ := 1 / (32 * ((k : ℝ) + 1) ^ 2)
  have hbaseEps_pos : 0 < baseEps := by positivity
  let pairs : Finset (Cpos × Cpos) := Finset.univ.filter fun p => p.1 ≠ p.2
  have heps_exists : ∃ eps : ℝ, 0 < eps ∧ eps ≤ baseEps ∧
      ∀ a b : Cpos, a ≠ b → eps ≤ d2 a b / 16 := by
    by_cases hp : pairs.Nonempty
    · let m := pairs.inf' hp fun p => d2 p.1 p.2 / 16
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro p hp'
        exact div_pos (hd2_pos (Finset.mem_filter.mp hp').2) (by norm_num)
      refine ⟨min baseEps m, lt_min hbaseEps_pos hm_pos, min_le_left _ _, fun a b hne => ?_⟩
      exact le_trans (min_le_right _ _)
        (Finset.inf'_le (f := fun p : Cpos × Cpos => d2 p.1 p.2 / 16)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hne⟩))
    · refine ⟨baseEps, hbaseEps_pos, le_refl _, fun a b hne => ?_⟩
      exact absurd ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hne⟩⟩ hp
  obtain ⟨eps, heps_pos, heps_base, heps_sep⟩ := heps_exists
  -- Inner product helper on R^k.
  have hball_close (y : EuclideanSpace ℝ (Fin k)) (hy : n2E (y - c) ≤ R2)
      (s : Cpos) (hbad : ¬ dotE (dir s) (y - c) ≤ R2 - eps) :
      n2E (y - pt s) < 2 * eps := by
    have hgt : R2 - eps < dotE (dir s) (y - c) := lt_of_not_ge hbad
    have hexp : n2E (y - pt s) = n2E (y - c) - 2 * dotE (dir s) (y - c) + n2E (dir s) :=
      n2E_sub_add y c (dir s)
    have hds : n2E (dir s) = R2 := by
      simpa only [n2E, dotE, sq] using hdir_norm_sq s
    rw [hexp, hds]
    linarith
  have hcoord_close (y : EuclideanSpace ℝ (Fin k)) (s : Cpos) (hcl : n2E (y - pt s) < 2 * eps)
      (l : Fin k) : |y l - pt s l| < 1 / (4 * ((k : ℝ) + 1)) :=
    coord_close_of_n2E y (pt s) hcl heps_base l
  -- Define closed convex sets U_i in R^{k-1}.
  let ballSet : Set (EuclideanSpace ℝ (Fin (k - 1))) :=
    {x | ‖x‖ ≤ R}
  let capSet (s : Cpos) : Set (EuclideanSpace ℝ (Fin (k - 1))) :=
    {x | dotE (dir s) (F x - c) ≤ R2 - eps}
  let tagSet (j : Fin k) : Set (EuclideanSpace ℝ (Fin (k - 1))) :=
    {x | F x j ≤ delta}
  let U (i : Fin n) : Set (EuclideanSpace ℝ (Fin (k - 1))) :=
    ballSet ∩
    (⋂ j : Fin k, ⋂ (_ : i ∉ T j), tagSet j) ∩
    (⋂ s : Cpos, ⋂ (_ : i ∉ s.val), capSet s)
  have hmem (x : EuclideanSpace ℝ (Fin (k - 1))) (i : Fin n) :
      x ∈ U i ↔ n2E (F x - c) ≤ R2 ∧
        (∀ j : Fin k, i ∉ T j → F x j ≤ delta) ∧
        (∀ s : Cpos, i ∉ s.val → dotE (dir s) (F x - c) ≤ R2 - eps) := by
    simp only [U, ballSet, tagSet, capSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      and_assoc]
    constructor
    · rintro ⟨hb, ht, hc⟩
      refine ⟨?_, ht, hc⟩
      rw [hnorm_eq]
      exact (sq_le_sq₀ (norm_nonneg x) (le_of_lt hR_pos)).mpr hb |>.trans_eq hR_sq
    · rintro ⟨hb, ht, hc⟩
      refine ⟨?_, ht, hc⟩
      rw [hnorm_eq] at hb
      exact (sq_le_sq₀ (norm_nonneg x) (le_of_lt hR_pos)).mp (hb.trans_eq hR_sq.symm)
  have hgeom (i : Fin n) : IsClosed (U i) ∧ Convex ℝ (U i) := by
    have hball_cl : IsClosed ballSet := isClosed_le continuous_norm continuous_const
    have hball_cv : Convex ℝ ballSet := by
      simpa only [ballSet, Metric.closedBall, dist_zero_right] using
        convex_closedBall (0 : EuclideanSpace ℝ (Fin (k - 1))) R
    have hcoord_cont (j : Fin k) : Continuous (fun x => F x j) :=
      (EuclideanSpace.proj j).continuous.comp hF_cont
    have htag_cl (j : Fin k) : IsClosed (tagSet j) := isClosed_le (hcoord_cont j) continuous_const
    have htag_cv (j : Fin k) : Convex ℝ (tagSet j) := by
      intro x hx y hy a b ha hb hab
      change F (a • x + b • y) j ≤ delta
      rw [hF_aff x y a b hab]
      change a * F x j + b * F y j ≤ delta
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, hab, one_mul])
    have hcap_cont (s : Cpos) : Continuous (fun x => dotE (dir s) (F x - c)) :=
      continuous_finsetSum _ fun l _ => continuous_const.mul ((hcoord_cont l).sub continuous_const)
    have hcap_cl (s : Cpos) : IsClosed (capSet s) := isClosed_le (hcap_cont s) continuous_const
    have hcap_cv (s : Cpos) : Convex ℝ (capSet s) := by
      intro x hx y hy a b ha hb hab
      change dotE (dir s) (F (a • x + b • y) - c) ≤ R2 - eps
      have hlin : dotE (dir s) (F (a • x + b • y) - c) =
          a * dotE (dir s) (F x - c) + b * dotE (dir s) (F y - c) := by
        rw [hF_aff x y a b hab]
        simp only [dotE, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        change dir s l * (a * F x l + b * F y l - c l) =
          a * (dir s l * (F x l - c l)) + b * (dir s l * (F y l - c l))
        have hc_eq : a * F x l + b * F y l - c l = a * (F x l - c l) + b * (F y l - c l) := by
          have : c l = (a + b) * c l := by rw [hab, one_mul]
          linarith
        rw [hc_eq]; ring
      rw [hlin]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, hab, one_mul])
    constructor
    · exact (hball_cl.inter (isClosed_iInter fun j => isClosed_iInter fun _ => htag_cl j)).inter
        (isClosed_iInter fun s => isClosed_iInter fun _ => hcap_cl s)
    · exact (hball_cv.inter (convex_iInter fun j => convex_iInter fun _ => htag_cv j)).inter
        (convex_iInter fun s => convex_iInter fun _ => hcap_cv s)
  -- At any x inside the ball where cap s fails, the exact active set is s.
  have hatCap (x : EuclideanSpace ℝ (Fin (k - 1))) (hb : n2E (F x - c) ≤ R2)
      (s : Cpos) (hbad : ¬ dotE (dir s) (F x - c) ≤ R2 - eps) :
      ∀ i : Fin n, x ∈ U i ↔ i ∈ s.val := by
    have hcl : n2E (F x - pt s) < 2 * eps := hball_close (F x) hb s hbad
    intro i
    rw [hmem]
    constructor
    · intro h
      exact Classical.byContradiction fun hi => hbad (h.2.2 s hi)
    · intro hi
      refine ⟨hb, fun j hj => ?_, fun w hw => ?_⟩
      · have hne : j ≠ tagOf s := fun heq => hj (heq ▸ htag_sub s hi)
        have hc1 := hcoord_close (F x) s hcl j
        have hlt := hpt_ne s j hne
        have := (abs_lt.mp hc1).2
        linarith
      · have hne : w ≠ s := fun heq => hw (heq ▸ hi)
        have hd_ge : 16 * eps ≤ d2 s w := by linarith [heps_sep s w (Ne.symm hne)]
        have htri : n2E (pt s - pt w) ≤ 2 * n2E (F x - pt s) + 2 * n2E (F x - pt w) :=
          n2E_tri (F x) (pt s) (pt w)
        have hxw_gt : 2 * eps ≤ n2E (F x - pt w) := by
          have : n2E (pt s - pt w) = d2 s w := by
            simp only [n2E, dotE, d2, sq]
            refine Finset.sum_congr rfl fun l _ => rfl
          linarith
        have hexp : n2E (F x - pt w) = n2E (F x - c) - 2 * dotE (dir w) (F x - c) + n2E (dir w) :=
          n2E_sub_add (F x) c (dir w)
        have hdw : n2E (dir w) = R2 := by
          simpa only [n2E, dotE, sq] using hdir_norm_sq w
        linarith
  -- Conclude Codes C U.
  refine ⟨U, ?_, hgeom⟩
  intro s
  constructor
  · intro hs
    by_cases h0 : s = ∅
    · subst s
      -- Pick a point outside the closed ball of radius R.
      let v0 : EuclideanSpace ℝ (Fin (k - 1)) :=
        WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (R + 1))
      have hv0_norm : ‖v0‖ = R + 1 := by
        rw [EuclideanSpace.norm_eq]
        have : ∑ j : Fin (k - 1), ‖v0 j‖ ^ 2 = (R + 1) ^ 2 := by
          simp [v0, Pi.single_apply]
        rw [this, Real.sqrt_sq (by linarith)]
      refine ⟨v0, fun i => iff_of_false ?_ (Finset.notMem_empty i)⟩
      intro hi
      have hle : ‖v0‖ ≤ R := hi.1.1
      linarith
    · let sp : Cpos := ⟨s, hs, h0⟩
      obtain ⟨x, hx⟩ := hF_surj (pt sp) (by
        change ∑ l : Fin k, (c l + dir sp l) = 1
        rw [Finset.sum_add_distrib, hdir_sum sp, add_zero]
        simp [c, hk_ne])
      have hb : n2E (F x - c) ≤ R2 := by
        rw [hx, show pt sp - c = dir sp by simp [pt]]
        have : n2E (dir sp) = R2 := by
          simpa only [n2E, dotE, sq] using hdir_norm_sq sp
        linarith
      have hbad : ¬ dotE (dir sp) (F x - c) ≤ R2 - eps := by
        rw [hx, show pt sp - c = dir sp by simp [pt]]
        have : dotE (dir sp) (dir sp) = R2 := by
          simpa only [dotE, sq] using hdir_norm_sq sp
        linarith
      exact ⟨x, hatCap x hb sp hbad⟩
  · rintro ⟨x, hx⟩
    by_cases h0 : s = ∅
    · rwa [h0]
    obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have hb : n2E (F x - c) ≤ R2 := ((hmem x j0).mp ((hx j0).mpr hj0)).1
    by_cases hall : ∀ w : Cpos, dotE (dir w) (F x - c) ≤ R2 - eps
    · -- No cap fails: active set is the nonempty intersection of {T j | F x j > delta}.
      let I : Finset (Fin k) := Finset.univ.filter fun j => delta < F x j
      have hI_ne : I.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hle_all (j : Fin k) : F x j ≤ delta := by
          by_contra hgt
          have : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hgt⟩
          simp [hempty] at this
        have hsum_le : ∑ j : Fin k, F x j ≤ (k : ℝ) * delta := by
          calc ∑ j : Fin k, F x j ≤ ∑ _j : Fin k, delta := Finset.sum_le_sum fun j _ => hle_all j
            _ = (k : ℝ) * delta := by simp
        rw [hF_sum x] at hsum_le
        have hlt1 : (k : ℝ) * delta < 1 := by
          simp only [delta]
          rw [mul_one_div, div_lt_one hk1_pos]
          linarith
        linarith
      have hseq : s = Finset.univ.filter fun i : Fin n => ∀ j ∈ I, i ∈ T j := by
        ext i
        rw [← hx i, hmem, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ht, _⟩ j hj
          by_contra hni
          have h1 := ht j hni
          have h2 := (Finset.mem_filter.mp hj).2
          linarith
        · intro hallT
          refine ⟨hb, fun j hni => ?_, fun w _ => hall w⟩
          by_contra hgt
          exact hni (hallT j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hgt⟩))
      rw [hseq]
      exact meets I hI_ne
    · obtain ⟨w, hw⟩ := not_forall.mp hall
      have hseq : s = w.val := Finset.ext fun i => (hx i).symm.trans (hatCap x hb w hw i)
      exact hseq.symm ▸ w.property.1

end CoverBound

section Combinatorics

/-- Every maximal subset has size <= 3 in an antichain on a 3-element set. -/
private lemma antichain_card_le_three {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.card = 3) (F : Finset (Finset α))
    (hsub : ∀ a ∈ F, a ⊆ s)
    (hanti : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b) : F.card ≤ 3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs
  by_cases hempty : ∅ ∈ F
  · have : F = {∅} := by
      ext a
      constructor
      · intro ha; simpa using (hanti ∅ hempty a ha (Finset.empty_subset a)).symm
      · intro ha; simp only [Finset.mem_singleton] at ha; rwa [ha]
    rw [this]; norm_num
  by_cases hfull : ({x, y, z} : Finset α) ∈ F
  · have : F = {{x, y, z}} := by
      ext a
      constructor
      · intro ha; simpa using hanti a ha {x, y, z} hfull (hsub a ha)
      · intro ha; simp only [Finset.mem_singleton] at ha; rwa [ha]
    rw [this]; norm_num
  -- Partition the 6 proper nonempty subsets into 3 comparable pairs.
  let P1 : Finset (Finset α) := {{x}, {x, y}}
  let P2 : Finset (Finset α) := {{y}, {y, z}}
  let P3 : Finset (Finset α) := {{z}, {z, x}}
  have hcover : F ⊆ P1 ∪ P2 ∪ P3 := by
    intro a ha
    have ha_sub := hsub a ha
    by_cases hx : x ∈ a <;> by_cases hy : y ∈ a <;> by_cases hz : z ∈ a
    · exfalso; apply hfull
      have : a = {x, y, z} := by
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu; simpa using ha_sub hu
        · rintro (rfl | rfl | rfl) <;> assumption
      rwa [← this]
    · have : a = {x, y} := by
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          have := ha_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hu hz
        · rintro (rfl | rfl) <;> assumption
      simp [P1, this]
    · have : a = {z, x} := by
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          have := ha_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd hu hy
          · exact Or.inl rfl
        · rintro (rfl | rfl) <;> assumption
      simp [P3, this]
    · have : a = {x} := by
        ext u; simp only [Finset.mem_singleton]
        constructor
        · intro hu
          have := ha_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · rfl
          · exact absurd hu hy
          · exact absurd hu hz
        · rintro rfl; assumption
      simp [P1, this]
    · have : a = {y, z} := by
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          have := ha_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact absurd hu hx
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> assumption
      simp [P2, this]
    · have : a = {y} := by
        ext u; simp only [Finset.mem_singleton]
        constructor
        · intro hu
          have := ha_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact absurd hu hx
          · rfl
          · exact absurd hu hz
        · rintro rfl; assumption
      simp [P2, this]
    · have : a = {z} := by
        ext u; simp only [Finset.mem_singleton]
        constructor
        · intro hu
          have := ha_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact absurd hu hx
          · exact absurd hu hy
          · rfl
        · rintro rfl; assumption
      simp [P3, this]
    · exfalso; apply hempty
      have : a = ∅ := by
        ext u; simp only [Finset.notMem_empty, iff_false]
        intro hu
        have := ha_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> contradiction
      rwa [← this]
  have hpair (u v : Finset α) (huv : u ⊆ v) : (F ∩ {u, v}).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
    · rfl
    · exact hanti _ ha.1 _ hb.1 huv
    · exact (hanti _ hb.1 _ ha.1 huv).symm
    · rfl
  calc F.card
      = (F ∩ (P1 ∪ P2 ∪ P3)).card := by rw [Finset.inter_eq_left.mpr hcover]
    _ = ((F ∩ P1) ∪ (F ∩ P2) ∪ (F ∩ P3)).card := by simp [Finset.inter_union_distrib_left]
    _ ≤ (F ∩ P1).card + (F ∩ P2).card + (F ∩ P3).card := by
        calc ((F ∩ P1) ∪ (F ∩ P2) ∪ (F ∩ P3)).card
            ≤ ((F ∩ P1) ∪ (F ∩ P2)).card + (F ∩ P3).card := Finset.card_union_le _ _
          _ ≤ (F ∩ P1).card + (F ∩ P2).card + (F ∩ P3).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + 1 + 1 :=
        Nat.add_le_add (Nat.add_le_add (hpair _ _ (by intro u hu; simp_all))
          (hpair _ _ (by intro u hu; simp_all))) (hpair _ _ (by intro u hu; simp_all))
    _ = 3 := rfl

/-- On Fin 4, an antichain of nonempty proper subsets of cardinality >= 5
consists exclusively of 2-element sets. -/
private lemma antichain_fin4_all_card_two {M : Finset (Finset (Fin 4))}
    (hsize : 5 ≤ M.card)
    (hne : ∀ m ∈ M, m.Nonempty)
    (hnu : ∀ m ∈ M, m ≠ Finset.univ)
    (hanti : ∀ a ∈ M, ∀ b ∈ M, a ⊆ b → a = b) :
    ∀ m ∈ M, m.card = 2 := by
  intro m hm
  have hlo : 1 ≤ m.card := Finset.card_pos.mpr (hne m hm)
  have hhi : m.card ≤ 3 := by
    have hlt : m.card < (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_lt_card ⟨Finset.subset_univ m, fun h =>
        hnu m hm (Finset.Subset.antisymm (Finset.subset_univ m) h)⟩
    simp only [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  by_contra hne2
  have hor : m.card = 1 ∨ m.card = 3 := by omega
  rcases hor with h1 | h3
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    let s : Finset (Fin 4) := Finset.univ.erase i
    have hs_card : s.card = 3 := by simp [s]
    let F := M.erase {i}
    have hF_sub : ∀ a ∈ F, a ⊆ s := by
      intro a ha
      have haM := (Finset.mem_erase.mp ha).2
      have hane := (Finset.mem_erase.mp ha).1
      intro u hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
      rintro rfl
      exact hane (hanti {u} hm a haM (Finset.singleton_subset_iff.mpr hu)).symm
    have hF_anti : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b :=
      fun a ha b hb h => hanti a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 h
    have hle := antichain_card_le_three s hs_card F hF_sub hF_anti
    have hcard : F.card = M.card - 1 := Finset.card_erase_of_mem hm
    omega
  · have hcomp_card : (Finset.univ \ m).card = 1 := by
      have h : (Finset.univ \ m).card = (Finset.univ : Finset (Fin 4)).card - (m ∩ Finset.univ).card :=
        Finset.card_sdiff
      rw [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h
      omega
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcomp_card
    have hi_not : i ∉ m := by
      have : i ∈ Finset.univ \ m := by rw [hi_eq]; simp
      exact (Finset.mem_sdiff.mp this).2
    let s : Finset (Fin 4) := Finset.univ.erase i
    have hs_card : s.card = 3 := by simp [s]
    let F := (M.erase m).image fun a => a.erase i
    have hF_sub : ∀ a ∈ F, a ⊆ s := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      intro u hu
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, Finset.mem_univ u⟩
    have hi_mem : ∀ b ∈ M.erase m, i ∈ b := by
      intro b hb
      by_contra hni
      have hbM := (Finset.mem_erase.mp hb).2
      have hbne := (Finset.mem_erase.mp hb).1
      have hsub : b ⊆ m := by
        intro u hu
        by_contra hnm
        have : u ∈ Finset.univ \ m := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnm⟩
        rw [hi_eq, Finset.mem_singleton] at this
        exact hni (this ▸ hu)
      exact hbne (hanti b hbM m hm hsub)
    have hF_anti : ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b := by
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      have hsub : a' ⊆ b' := by
        intro u hu
        by_cases h : u = i
        · exact h ▸ hi_mem b' hb'
        · exact Finset.mem_of_mem_erase (hab (Finset.mem_erase.mpr ⟨h, hu⟩))
      rw [hanti a' (Finset.mem_erase.mp ha').2 b' (Finset.mem_erase.mp hb').2 hsub]
    have hF_card : F.card = (M.erase m).card := by
      refine Finset.card_image_of_injOn ?_
      intro a ha b hb hab
      have h1 : insert i (a.erase i) = a := Finset.insert_erase (hi_mem a ha)
      have h2 : insert i (b.erase i) = b := Finset.insert_erase (hi_mem b hb)
      dsimp only at hab
      rw [← h1, ← h2, hab]
    have hle := antichain_card_le_three s hs_card F hF_sub hF_anti
    have hcard : (M.erase m).card = M.card - 1 := Finset.card_erase_of_mem hm
    omega

/-- Any missing intersection implies univ is not in C under the width axiom. -/
lemma univ_notMem {n : ℕ} {C : Set (Finset (Fin n))}
    (wide : ∀ a ∈ C, ∀ b ∈ C, ∃ s ∈ C, ¬ s ⊆ a ∧ ¬ s ⊆ b) :
    Finset.univ ∉ C := by
  intro hu
  obtain ⟨s, _, hns, _⟩ := wide Finset.univ hu Finset.univ hu
  exact hns (Finset.subset_univ s)

/-- Under ∅ in C and pairwise-good maximal words, every missing intersection
is nonempty and involves at least one nonmaximal word. -/
lemma gap_nonmax {n : ℕ} {C : Set (Finset (Fin n))}
    (he : ∅ ∈ C)
    (good : ∀ a b, Maximal (· ∈ C) a → Maximal (· ∈ C) b → a ∩ b ∈ C) :
    ∀ a ∈ C, ∀ b ∈ C, a ∩ b ∉ C →
      (a ∩ b).Nonempty ∧ (¬ Maximal (· ∈ C) a ∨ ¬ Maximal (· ∈ C) b) := by
  intro a _ b _ hmiss
  refine ⟨Finset.nonempty_iff_ne_empty.mpr fun h => hmiss (h.symm ▸ he), ?_⟩
  by_contra h
  push Not at h
  exact hmiss (good a b h.1 h.2)

/-- Width + univ not in C + pairwise-good forces n >= 4. -/
lemma four_le_n {n : ℕ} {C : Set (Finset (Fin n))}
    (he : ∅ ∈ C) (hnu : Finset.univ ∉ C)
    (gap : ∃ a ∈ C, ∃ b ∈ C, a ∩ b ∉ C)
    (good : ∀ a b, Maximal (· ∈ C) a → Maximal (· ∈ C) b → a ∩ b ∈ C) :
    4 ≤ n := by
  obtain ⟨a, ha, b, hb, hmiss⟩ := gap
  have hne : (a ∩ b).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h => hmiss (h.symm ▸ he)
  have hpos : 0 < (a ∩ b).card := Finset.card_pos.mpr hne
  have hsa : a ∩ b ⊂ a := ⟨Finset.inter_subset_left, fun h =>
    hmiss (by rwa [Finset.Subset.antisymm Finset.inter_subset_left h])⟩
  have hsb : a ∩ b ⊂ b := ⟨Finset.inter_subset_right, fun h =>
    hmiss (by rwa [Finset.Subset.antisymm Finset.inter_subset_right h])⟩
  have hau : a ⊂ Finset.univ := ⟨Finset.subset_univ a, fun h =>
    hnu (Finset.Subset.antisymm (Finset.subset_univ a) h ▸ ha)⟩
  have hbu : b ⊂ Finset.univ := ⟨Finset.subset_univ b, fun h =>
    hnu (Finset.Subset.antisymm (Finset.subset_univ b) h ▸ hb)⟩
  have hca := Finset.card_lt_card hsa
  have hcb := Finset.card_lt_card hsb
  have hcau := Finset.card_lt_card hau
  have hcbu := Finset.card_lt_card hbu
  rw [Finset.card_univ, Fintype.card_fin] at hcau hcbu
  by_contra hlt
  have hn3 : n = 3 := by omega
  have hma : Maximal (· ∈ C) a := by
    refine ⟨ha, fun t ht hat => ?_⟩
    by_contra hta
    have hlt' : a ⊂ t := ⟨hat, hta⟩
    have htu : t ⊂ Finset.univ := ⟨Finset.subset_univ t, fun h =>
      hnu (Finset.Subset.antisymm (Finset.subset_univ t) h ▸ ht)⟩
    have := Finset.card_lt_card hlt'
    have := Finset.card_lt_card htu
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hmb : Maximal (· ∈ C) b := by
    refine ⟨hb, fun t ht hbt => ?_⟩
    by_contra htb
    have hlt' : b ⊂ t := ⟨hbt, htb⟩
    have htu : t ⊂ Finset.univ := ⟨Finset.subset_univ t, fun h =>
      hnu (Finset.Subset.antisymm (Finset.subset_univ t) h ▸ ht)⟩
    have := Finset.card_lt_card hlt'
    have := Finset.card_lt_card htu
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  exact hmiss (good a b hma hmb)

/-- Every word in a finite code extends to a maximal word. -/
private lemma exists_max_sup {n : ℕ} {C : Set (Finset (Fin n))} {s : Finset (Fin n)}
    (hs : s ∈ C) : ∃ m, Maximal (· ∈ C) m ∧ s ⊆ m := by
  let T := {t ∈ C | s ⊆ t}
  obtain ⟨m, hm⟩ := (Set.toFinite T).exists_maximal ⟨s, hs, Finset.Subset.refl s⟩
  exact ⟨m, ⟨hm.1.1, fun t ht hmt => hm.2 ⟨ht, hm.1.2.trans hmt⟩ hmt⟩, hm.1.2⟩

/-- Width forces at least 3 maximal words. -/
private lemma three_le_max_card {n : ℕ} {C : Set (Finset (Fin n))}
    (he : ∅ ∈ C)
    (wide : ∀ a ∈ C, ∀ b ∈ C, ∃ s ∈ C, ¬ s ⊆ a ∧ ¬ s ⊆ b) :
    3 ≤ {m : Finset (Fin n) | Maximal (· ∈ C) m}.ncard := by
  classical
  let M : Finset (Finset (Fin n)) := (Set.toFinite {m | Maximal (· ∈ C) m}).toFinset
  have hM_card : M.card = {m : Finset (Fin n) | Maximal (· ∈ C) m}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext m; simp [M]
  rw [← hM_card]
  obtain ⟨m1, hm1, _⟩ := exists_max_sup he
  obtain ⟨s, hs, hns1, _⟩ := wide m1 hm1.1 m1 hm1.1
  obtain ⟨m2, hm2, hsm2⟩ := exists_max_sup hs
  have hm12 : m1 ≠ m2 := fun h => hns1 (h ▸ hsm2)
  obtain ⟨t, ht, hnt1, hnt2⟩ := wide m1 hm1.1 m2 hm2.1
  obtain ⟨m3, hm3, htm3⟩ := exists_max_sup ht
  have hm13 : m1 ≠ m3 := fun h => hnt1 (h ▸ htm3)
  have hm23 : m2 ≠ m3 := fun h => hnt2 (h ▸ htm3)
  have hsub : ({m1, m2, m3} : Finset (Finset (Fin n))) ⊆ M := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [M, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rcases hu with rfl | rfl | rfl <;> assumption
  calc 3 = ({m1, m2, m3} : Finset (Finset (Fin n))).card := by
          simp [hm12, hm13, hm23]
    _ ≤ M.card := Finset.card_le_card hsub

end Combinatorics

/-- Max-intersection-complete subcase: every nonempty family of maximal words
has its intersection in C. We additionally have n >= 5 and d + 1 <= #Max(C). -/
def H1 : Prop :=
  ∀ (n d : ℕ), 5 ≤ n → n ≤ d → ∀ C : Set (Finset (Fin n)),
    ∅ ∈ C → Finset.univ ∉ C → IsLeast {k | RealizableIn C k} d →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → (∃ k, RealizableIn B k) → RealizableIn B d) →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → B.ncard < C.ncard →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ B : Set (Finset (Fin (n - 1))), ∅ ∈ B →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ a ∈ C, ∀ b ∈ C, ∃ s ∈ C, ¬ s ⊆ a ∧ ¬ s ⊆ b) →
    (∃ a ∈ C, ∃ b ∈ C, a ∩ b ∉ C) →
    (∀ a b, Maximal (· ∈ C) a → Maximal (· ∈ C) b → a ∩ b ∈ C) →
    (∀ a ∈ C, ∀ b ∈ C, a ∩ b ∉ C →
      (a ∩ b).Nonempty ∧ (¬ Maximal (· ∈ C) a ∨ ¬ Maximal (· ∈ C) b)) →
    d + 1 ≤ {m : Finset (Fin n) | Maximal (· ∈ C) m}.ncard →
    (∀ S : Finset (Finset (Fin n)), S.Nonempty → (∀ m ∈ S, Maximal (· ∈ C) m) →
      (Finset.univ.filter fun i : Fin n => ∀ m ∈ S, i ∈ m) ∈ C) →
    ∃ D : Set (Finset (Fin (n + 1))), ∅ ∈ D ∧ (∃ k, RealizableIn D k) ∧ ¬ RealizableIn D d

/-- Higher-order missing maximal intersection subcase: every pair of maximal
words intersects in C, yet some family of at least 3 maximal words has a
missing intersection. We additionally have n >= 4 and univ not in C. -/
def H2 : Prop :=
  ∀ (n d : ℕ), 4 ≤ n → n ≤ d → ∀ C : Set (Finset (Fin n)),
    ∅ ∈ C → Finset.univ ∉ C → IsLeast {k | RealizableIn C k} d →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → (∃ k, RealizableIn B k) → RealizableIn B d) →
    (∀ B : Set (Finset (Fin n)), ∅ ∈ B → B.ncard < C.ncard →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ B : Set (Finset (Fin (n - 1))), ∅ ∈ B →
      (∃ k, RealizableIn B k) → RealizableIn B (d - 1)) →
    (∀ a ∈ C, ∀ b ∈ C, ∃ s ∈ C, ¬ s ⊆ a ∧ ¬ s ⊆ b) →
    (∃ a ∈ C, ∃ b ∈ C, a ∩ b ∉ C) →
    (∀ a b, Maximal (· ∈ C) a → Maximal (· ∈ C) b → a ∩ b ∈ C) →
    (∀ a ∈ C, ∀ b ∈ C, a ∩ b ∉ C →
      (a ∩ b).Nonempty ∧ (¬ Maximal (· ∈ C) a ∨ ¬ Maximal (· ∈ C) b)) →
    (∃ S : Finset (Finset (Fin n)), 3 ≤ S.card ∧ (∀ m ∈ S, Maximal (· ∈ C) m) ∧
      (Finset.univ.filter fun i : Fin n => ∀ m ∈ S, i ∈ m) ∉ C) →
    ∃ D : Set (Finset (Fin (n + 1))), ∅ ∈ D ∧ (∃ k, RealizableIn D k) ∧ ¬ RealizableIn D d

theorem main : H1 → H2 → OMA.R_neural_code_max_closed_dimension_grows_R2.H1 := by
  classical
  intro hcomplete hmissing n d _ nd C he hd same few prev wide gap good
  have hnu : Finset.univ ∉ C := univ_notMem wide
  have hnm := gap_nonmax he good
  have hn4 : 4 ≤ n := four_le_n he hnu gap good
  by_cases hall : ∀ S : Finset (Finset (Fin n)), S.Nonempty → (∀ m ∈ S, Maximal (· ∈ C) m) →
      (Finset.univ.filter fun i : Fin n => ∀ m ∈ S, i ∈ m) ∈ C
  · -- Compute d + 1 <= #Max(C) from maxCoverBound.
    have hmax3 : 3 ≤ {m : Finset (Fin n) | Maximal (· ∈ C) m}.ncard :=
      three_le_max_card he wide
    let Mset := (Set.toFinite {m : Finset (Fin n) | Maximal (· ∈ C) m}).toFinset
    have hM_eq : Mset.card = {m : Finset (Fin n) | Maximal (· ∈ C) m}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext m; simp [Mset]
    let eM := Mset.equivFin
    let T : Fin Mset.card → Finset (Fin n) := fun j => (eM.symm j).val
    have hT_max (j : Fin Mset.card) : Maximal (· ∈ C) (T j) := by
      have := (eM.symm j).property
      simpa [Mset] using this
    have hcover : ∀ s ∈ C, ∃ j : Fin Mset.card, s ⊆ T j := by
      intro s hs
      obtain ⟨m, hm, hsm⟩ := exists_max_sup hs
      have hm' : m ∈ Mset := by simpa [Mset] using hm
      exact ⟨eM ⟨m, hm'⟩, by simpa [T] using hsm⟩
    have hmeets : ∀ I : Finset (Fin Mset.card), I.Nonempty →
        (Finset.univ.filter fun i : Fin n => ∀ j ∈ I, i ∈ T j) ∈ C := by
      intro I hI
      let S := I.image T
      have hS_ne : S.Nonempty := hI.image T
      have hS_max : ∀ m ∈ S, Maximal (· ∈ C) m := by
        intro m hm
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
        exact hT_max j
      have heq : (Finset.univ.filter fun i : Fin n => ∀ j ∈ I, i ∈ T j) =
          (Finset.univ.filter fun i : Fin n => ∀ m ∈ S, i ∈ m) := by
        ext i; simp [S]
      rw [heq]
      exact hall S hS_ne hS_max
    have hreal : RealizableIn C (Mset.card - 1) :=
      maxCoverBound (by omega : 3 ≤ Mset.card) he T hcover hmeets
    have hd_le : d ≤ Mset.card - 1 := hd.2 hreal
    have hmax_bound : d + 1 ≤ {m : Finset (Fin n) | Maximal (· ∈ C) m}.ncard := by
      omega
    -- Rule out n = 4 using the Fin 4 antichain lemma.
    have hn5 : 5 ≤ n := by
      by_contra hlt
      have hn4_eq : n = 4 := by omega
      subst n
      have hM5 : 5 ≤ Mset.card := by omega
      have hM_ne : ∀ m ∈ Mset, m.Nonempty := by
        intro m hm
        have hmax : Maximal (· ∈ C) m := by simpa [Mset] using hm
        obtain ⟨s, hs, hns, _⟩ := wide m hmax.1 m hmax.1
        by_contra h0
        have hm0 : m = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
        have hsub : m ⊆ s := by rw [hm0]; exact Finset.empty_subset s
        have heq := hmax.2 hs hsub
        have hs0 : s = ∅ := Finset.subset_empty.mp (hm0 ▸ heq)
        exact hns (by rw [hs0, hm0])
      have hM_nu : ∀ m ∈ Mset, m ≠ Finset.univ := by
        intro m hm heq
        have hmax : Maximal (· ∈ C) m := by simpa [Mset] using hm
        exact hnu (heq ▸ hmax.1)
      have hM_anti : ∀ a ∈ Mset, ∀ b ∈ Mset, a ⊆ b → a = b := by
        intro a ha b hb hab
        have ha' : Maximal (· ∈ C) a := by simpa [Mset] using ha
        have hb' : Maximal (· ∈ C) b := by simpa [Mset] using hb
        exact Finset.Subset.antisymm hab (ha'.2 hb'.1 hab)
      have hcard2 := antichain_fin4_all_card_two hM5 hM_ne hM_nu hM_anti
      obtain ⟨a, ha, b, hb, hmiss⟩ := gap
      obtain ⟨ma, hma, hama⟩ := exists_max_sup ha
      obtain ⟨mb, hmb, hbmb⟩ := exists_max_sup hb
      have hma2 : ma.card = 2 := hcard2 ma (by simpa [Mset] using hma)
      have hmb2 : mb.card = 2 := hcard2 mb (by simpa [Mset] using hmb)
      have hpos : 0 < (a ∩ b).card := Finset.card_pos.mpr (hnm a ha b hb hmiss).1
      have hlt_a : (a ∩ b).card < a.card :=
        Finset.card_lt_card ⟨Finset.inter_subset_left, fun h =>
          hmiss (by rwa [Finset.Subset.antisymm Finset.inter_subset_left h])⟩
      have hlt_b : (a ∩ b).card < b.card :=
        Finset.card_lt_card ⟨Finset.inter_subset_right, fun h =>
          hmiss (by rwa [Finset.Subset.antisymm Finset.inter_subset_right h])⟩
      have hle_ma : a.card ≤ ma.card := Finset.card_le_card hama
      have hle_mb : b.card ≤ mb.card := Finset.card_le_card hbmb
      have ha_eq : a = ma := Finset.eq_of_subset_of_card_le hama (by omega)
      have hb_eq : b = mb := Finset.eq_of_subset_of_card_le hbmb (by omega)
      exact hmiss (good a b (ha_eq.symm ▸ hma) (hb_eq.symm ▸ hmb))
    exact hcomplete n d hn5 nd C he hnu hd same few prev wide gap good hnm hmax_bound hall
  · push Not at hall
    obtain ⟨S, hS_ne, hS_max, hS_miss⟩ := hall
    have hS3 : 3 ≤ S.card := by
      by_contra hlt
      have hle2 : S.card ≤ 2 := by omega
      have hpos : 0 < S.card := Finset.card_pos.mpr hS_ne
      rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
      · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp h1
        apply hS_miss
        have : (Finset.univ.filter fun i : Fin n => ∀ x ∈ ({m} : Finset (Finset (Fin n))), i ∈ x) = m := by
          ext i; simp
        rw [this]
        exact (hS_max m (by simp)).1
      · obtain ⟨m1, m2, hne, rfl⟩ := Finset.card_eq_two.mp h2
        apply hS_miss
        have : (Finset.univ.filter fun i : Fin n => ∀ x ∈ ({m1, m2} : Finset (Finset (Fin n))), i ∈ x) =
            m1 ∩ m2 := by
          ext i; simp
        rw [this]
        exact good m1 m2 (hS_max m1 (by simp)) (hS_max m2 (by simp))
    exact hmissing n d hn4 nd C he hnu hd same few prev wide gap good hnm ⟨S, hS3, hS_max, hS_miss⟩

end OMA.R_neural_code_max_closed_dimension_grows_R2_H1_R1
