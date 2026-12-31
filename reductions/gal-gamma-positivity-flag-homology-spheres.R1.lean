import OMAStatements.S_gal_gamma_positivity_flag_homology_spheres

-- Reduction gal-gamma-positivity-flag-homology-spheres.R1 of Gal's gamma-positivity conjecture for flag rational homology spheres
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_gal_gamma_positivity_flag_homology_spheres_R1

open Polynomial
open OMA.S_gal_gamma_positivity_flag_homology_spheres
  (IsComplex HasDim IsFlag link chains boundary HasSphereHomology IsHomologySphere hPoly)

-- Settled case (Davis-Okun 2001, Geometry & Topology 5): Charney-Davis conjecture for flag
-- rational homology 3-spheres (d = 4, gamma_2 = f_1 - 5 f_0 + 16 >= 0).
def H1 : Prop :=
  ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
    IsHomologySphere K 4 → IsFlag K →
    5 * (K.filter fun σ => σ.card = 1).card ≤ (K.filter fun σ => σ.card = 2).card + 16

-- Open frontier (Gal 2005 Conjecture 2.1.7): nonnegativity of gamma_i for 5 <= d and 2 <= i <= d/2.
def H2 : Prop :=
  ∀ (n d : ℕ) (K : Finset (Finset (Fin n))),
    5 ≤ d → IsHomologySphere K d → IsFlag K →
    ∀ γ : ℕ → ℚ,
      hPoly K d = ∑ i ∈ Finset.range (d / 2 + 1), C (γ i) * X ^ i * (1 + X) ^ (d - 2 * i) →
      ∀ i : ℕ, 2 ≤ i → i ≤ d / 2 → 0 ≤ γ i

section Helpers

private lemma finrank_chains {n : ℕ} (K : Finset (Finset (Fin n))) (k : ℕ) :
    Module.finrank ℚ ↥(chains K k) = (K.filter fun σ => σ.card = k).card := by
  let S : Finset (Finset (Fin n)) := K.filter fun σ => σ.card = k
  let e : ↥(chains K k) ≃ₗ[ℚ] (↥S → ℚ) :=
    { toFun := fun c τ => c.1 τ.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun τ => if h : τ ∈ S then f ⟨τ, h⟩ else 0, by
          intro τ hτ
          have hnot : τ ∉ S := by
            simp only [S, Finset.mem_filter]
            exact hτ
          simp [hnot]⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext τ
        by_cases hτ : τ ∈ S
        · simp [hτ]
        · have hnot : ¬ (τ ∈ K ∧ τ.card = k) := by
            simpa [S, Finset.mem_filter] using hτ
          simp [hτ, c.2 τ hnot]
      right_inv := fun f => by
        funext τ
        simp [τ.2] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma chains_zero_map_boundary {n : ℕ} (K : Finset (Finset (Fin n))) :
    (chains K 0).map (boundary n) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨c, hc, rfl⟩
  rw [Submodule.mem_bot]
  funext τ
  change ∑ v ∈ τᶜ, (-1 : ℚ) ^ (τ.filter fun u => u < v).card * c (insert v τ) = 0
  refine Finset.sum_eq_zero (fun v hv => ?_)
  have hvnot : v ∉ τ := Finset.mem_compl.mp hv
  have hcard : (insert v τ).card ≠ 0 := by
    rw [Finset.card_insert_of_notMem hvnot]; omega
  rw [hc (insert v τ) (fun h => hcard h.2), mul_zero]

private lemma chains_eq_bot_of_gt {n m k : ℕ} {K : Finset (Finset (Fin n))}
    (hdim : ∀ σ ∈ K, σ.card ≤ m) (hgt : m < k) :
    chains K k = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Submodule.mem_bot]
  funext τ
  exact hc τ (fun h => by have := hdim τ h.1; omega)

private lemma euler_char_of_sphere_homology {n m : ℕ} {K : Finset (Finset (Fin n))}
    (hdim : ∀ σ ∈ K, σ.card ≤ m) (hsph : HasSphereHomology K m) :
    (∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * ((K.filter fun σ => σ.card = k).card : ℤ)) = (-1 : ℤ) ^ m := by
  let b : ℕ → ℕ := fun k => Module.finrank ℚ ↥((chains K k).map (boundary n))
  have hb0 : b 0 = 0 := by
    change Module.finrank ℚ ↥((chains K 0).map (boundary n)) = 0
    rw [chains_zero_map_boundary, finrank_bot]
  have hbm1 : b (m + 1) = 0 := by
    change Module.finrank ℚ ↥((chains K (m + 1)).map (boundary n)) = 0
    rw [chains_eq_bot_of_gt hdim (by omega), Submodule.map_bot, finrank_bot]
  have hrank_null : ∀ k : ℕ,
      (K.filter fun σ => σ.card = k).card =
        b k + b (k + 1) + if k = m then 1 else 0 := by
    intro k
    let f : ↥(chains K k) →ₗ[ℚ] (Finset (Fin n) → ℚ) := (boundary n).domRestrict (chains K k)
    have hrange : LinearMap.range f = (chains K k).map (boundary n) := by
      ext y
      simp [f, Submodule.mem_map]
    have hker_eq : Module.finrank ℚ ↥(LinearMap.ker f) =
        Module.finrank ℚ ↥(chains K k ⊓ LinearMap.ker (boundary n)) := by
      let e : ↥(LinearMap.ker f) ≃ₗ[ℚ] ↥(chains K k ⊓ LinearMap.ker (boundary n)) :=
        { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
    rw [(LinearMap.quotKerEquivRange f).finrank_eq, hrange, hker_eq, finrank_chains, hsph k] at hrn
    change b k + (b (k + 1) + if k = m then 1 else 0) = (K.filter fun σ => σ.card = k).card at hrn
    omega
  have htele : ∀ t : ℕ,
      (∑ k ∈ Finset.range t, (-1 : ℤ) ^ k * ((b k : ℤ) + (b (k + 1) : ℤ))) =
        (b 0 : ℤ) - (-1 : ℤ) ^ t * (b t : ℤ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hsum : (∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * ((K.filter fun σ => σ.card = k).card : ℤ)) =
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * ((b k : ℤ) + (b (k + 1) : ℤ))) +
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (if k = m then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hrank_null k]
    split_ifs <;> push_cast <;> ring
  rw [hsum, htele (m + 1), hb0, hbm1]
  have hdelta : (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (if k = m then (1 : ℤ) else 0)) =
      (-1 : ℤ) ^ m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [hkm]
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  rw [hdelta]
  simp

private lemma euler_sum_faces {n m : ℕ} {K : Finset (Finset (Fin n))}
    (hdim : ∀ σ ∈ K, σ.card ≤ m) (hsph : HasSphereHomology K m) :
    (∑ σ ∈ K, (-1 : ℚ) ^ σ.card) = (-1 : ℚ) ^ m := by
  have hfib : (∑ σ ∈ K, (-1 : ℚ) ^ σ.card) =
      ∑ k ∈ Finset.range (m + 1),
        ∑ σ ∈ K.filter (fun σ => σ.card = k), (-1 : ℚ) ^ σ.card := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun σ hσ => ?_) _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hdim σ hσ))
  rw [hfib]
  have hinner : ∀ k ∈ Finset.range (m + 1),
      (∑ σ ∈ K.filter (fun σ => σ.card = k), (-1 : ℚ) ^ σ.card) =
        (-1 : ℚ) ^ k * ((K.filter fun σ => σ.card = k).card : ℚ) := by
    intro k _
    have hcongr : (∑ σ ∈ K.filter (fun σ => σ.card = k), (-1 : ℚ) ^ σ.card) =
        ∑ _σ ∈ K.filter (fun σ => σ.card = k), (-1 : ℚ) ^ k :=
      Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner]
  have hz := euler_char_of_sphere_homology hdim hsph
  have hq := congrArg (Int.cast (R := ℚ)) hz
  simpa using hq

private lemma link_dim_le {n d : ℕ} {K : Finset (Finset (Fin n))}
    (hdim : ∀ σ ∈ K, σ.card ≤ d) (σ : Finset (Fin n)) :
    ∀ τ ∈ link K σ, τ.card ≤ d - σ.card := by
  intro τ hτ
  obtain ⟨_, hdisj, hunion⟩ := Finset.mem_filter.mp hτ
  have hle := hdim (τ ∪ σ) hunion
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

private lemma hPoly_eq_sum_faces {n d : ℕ} {K : Finset (Finset (Fin n))}
    (hdim : ∀ σ ∈ K, σ.card ≤ d) :
    hPoly K d = ∑ σ ∈ K, (X : ℚ[X]) ^ σ.card * (1 - X) ^ (d - σ.card) := by
  unfold hPoly
  have hfib : (∑ σ ∈ K, (X : ℚ[X]) ^ σ.card * (1 - X) ^ (d - σ.card)) =
      ∑ i ∈ Finset.range (d + 1),
        ∑ σ ∈ K.filter (fun σ => σ.card = i), (X : ℚ[X]) ^ σ.card * (1 - X) ^ (d - σ.card) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun σ hσ => ?_) _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hdim σ hσ))
  rw [hfib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hcongr : (∑ σ ∈ K.filter (fun σ => σ.card = i),
        (X : ℚ[X]) ^ σ.card * (1 - X) ^ (d - σ.card)) =
      ∑ _σ ∈ K.filter (fun σ => σ.card = i), (X : ℚ[X]) ^ i * (1 - X) ^ (d - i) :=
    Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rfl

private lemma powerset_sub_one_sub_X {n : ℕ} (σ : Finset (Fin n)) :
    (X : ℚ[X]) ^ σ.card =
      ∑ τ ∈ σ.powerset, (-1 : ℚ[X]) ^ (σ.card - τ.card) * (1 - X) ^ (σ.card - τ.card) := by
  have hrew : (X : ℚ[X]) = 1 + (-(1 - X)) := by ring
  have hsum : (1 + (-(1 - X)) : ℚ[X]) ^ σ.card =
      ∑ τ ∈ σ.powerset, (-(1 - X) : ℚ[X]) ^ (σ.card - τ.card) := by
    rw [Finset.sum_powerset_apply_card (f := fun k => (-(1 - X) : ℚ[X]) ^ (σ.card - k))]
    rw [add_pow]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [one_pow, one_mul, nsmul_eq_mul, mul_comm]
  conv_lhs => rw [hrew, hsum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [show (-(1 - X) : ℚ[X]) = (-1) * (1 - X) by ring, mul_pow]

private lemma hPoly_eq_sum_X_sub_one {n d : ℕ} {K : Finset (Finset (Fin n))}
    (hsph : IsHomologySphere K d) :
    hPoly K d = ∑ τ ∈ K, ((X : ℚ[X]) - 1) ^ (d - τ.card) := by
  obtain ⟨hK, hdim, hlink⟩ := hsph
  rw [hPoly_eq_sum_faces hdim.1]
  have h1 : (∑ σ ∈ K, (X : ℚ[X]) ^ σ.card * (1 - X) ^ (d - σ.card)) =
      ∑ σ ∈ K, ∑ τ ∈ σ.powerset,
        (-1 : ℚ[X]) ^ (σ.card - τ.card) * (1 - X) ^ (d - τ.card) := by
    refine Finset.sum_congr rfl (fun σ hσ => ?_)
    rw [powerset_sub_one_sub_X σ, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun τ hτ => ?_)
    have hsub : τ ⊆ σ := Finset.mem_powerset.mp hτ
    have hcard_le : τ.card ≤ σ.card := Finset.card_le_card hsub
    have hσ_le : σ.card ≤ d := hdim.1 σ hσ
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  rw [h1]
  have hswap : (∑ σ ∈ K, ∑ τ ∈ σ.powerset,
        (-1 : ℚ[X]) ^ (σ.card - τ.card) * (1 - X) ^ (d - τ.card)) =
      ∑ τ ∈ K, ∑ ρ ∈ link K τ,
        (-1 : ℚ[X]) ^ ρ.card * (1 - X) ^ (d - τ.card) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨σ, τ⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset, link, Finset.mem_filter] at hp ⊢
      refine ⟨hK.2 σ hp.1 τ hp.2, hK.2 σ hp.1 (σ \ τ) Finset.sdiff_subset,
        Finset.sdiff_disjoint, ?_⟩
      rw [Finset.sdiff_union_of_subset hp.2]
      exact hp.1
    · rintro ⟨σ₁, τ₁⟩ hp₁ ⟨σ₂, τ₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
      have hτ : τ₁ = τ₂ := congrArg Sigma.fst heq
      subst hτ
      have hsdiff : σ₁ \ τ₁ = σ₂ \ τ₁ := by simpa using heq
      have hσ : σ₁ = σ₂ := by
        rw [← Finset.sdiff_union_of_subset hp₁.2, hsdiff, Finset.sdiff_union_of_subset hp₂.2]
      subst hσ; rfl
    · rintro ⟨τ, ρ⟩ hq
      simp only [Finset.mem_sigma, link, Finset.mem_filter] at hq
      refine ⟨⟨ρ ∪ τ, τ⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powerset]
        exact ⟨hq.2.2.2, Finset.subset_union_right⟩
      · simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
        exact Finset.union_sdiff_cancel_right hq.2.2.1
    · rintro ⟨σ, τ⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hp.2]
  rw [hswap]
  refine Finset.sum_congr rfl (fun τ hτ => ?_)
  rw [← Finset.sum_mul]
  have heul : (∑ ρ ∈ link K τ, (-1 : ℚ[X]) ^ ρ.card) = (-1 : ℚ[X]) ^ (d - τ.card) := by
    have hq := euler_sum_faces (link_dim_le hdim.1 τ) (hlink τ hτ)
    have hC := congrArg (Polynomial.C (R := ℚ)) hq
    simpa [map_sum, map_pow] using hC
  rw [heul, ← mul_pow]
  congr 1
  ring

private lemma coeff_X_pow_mul_one_sub_X_pow (d i k : ℕ) (hi : i ≤ d) (hk : k ≤ d) :
    ((X : ℚ[X]) ^ i * (1 - X) ^ (d - i)).coeff (d - k) =
      (((X : ℚ[X]) - 1) ^ (d - i)).coeff k := by
  have h1 : (1 - X : ℚ[X]) ^ (d - i) =
      ∑ j ∈ Finset.range (d - i + 1), C ((-1 : ℚ) ^ j * ((d - i).choose j : ℚ)) * X ^ j := by
    rw [show (1 - X : ℚ[X]) = (-X) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_one, show (-X : ℚ[X]) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow,
        ← map_natCast C, map_mul]
    ring
  have h2 : ((X : ℚ[X]) - 1) ^ (d - i) =
      ∑ j ∈ Finset.range (d - i + 1), C ((-1 : ℚ) ^ (d - i - j) * ((d - i).choose j : ℚ)) * X ^ j := by
    rw [show ((X : ℚ[X]) - 1) = X + C (-1 : ℚ) by simp [sub_eq_add_neg], add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← map_pow, ← map_natCast C]
    have hring : (X : ℚ[X]) ^ j * C ((-1 : ℚ) ^ (d - i - j)) * C (((d - i).choose j : ℕ) : ℚ) =
        C ((-1 : ℚ) ^ (d - i - j) * ((d - i).choose j : ℚ)) * X ^ j := by
      rw [map_mul]; ring
    exact hring
  rw [h1, h2, Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hterm1 : ∀ j : ℕ,
      ((X : ℚ[X]) ^ i * (C ((-1 : ℚ) ^ j * ((d - i).choose j : ℚ)) * X ^ j)).coeff (d - k) =
        if i + j = d - k then (-1 : ℚ) ^ j * ((d - i).choose j : ℚ) else 0 := by
    intro j
    rw [show (X : ℚ[X]) ^ i * (C ((-1 : ℚ) ^ j * ((d - i).choose j : ℚ)) * X ^ j) =
        C ((-1 : ℚ) ^ j * ((d - i).choose j : ℚ)) * X ^ (i + j) by rw [pow_add]; ring]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : d - k = i + j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  simp_rw [hterm1, Polynomial.coeff_C_mul_X_pow]
  by_cases hkle : k ≤ d - i
  · rw [Finset.sum_eq_single (d - i - k)]
    · rw [Finset.sum_eq_single k]
      · rw [if_pos (by omega), if_pos rfl, Nat.choose_symm hkle]
      · intro j _ hjk; rw [if_neg (Ne.symm hjk)]
      · intro hk_not; exact absurd (Finset.mem_range.mpr (by omega)) hk_not
    · intro j _ hj; rw [if_neg (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega)]

private lemma coeff_one_sub_X_pow_eq_zero_of_gt (m r : ℕ) (h : m < r) :
    ((1 - X : ℚ[X]) ^ m).coeff r = 0 := by
  induction m generalizing r with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one, if_neg (by omega)]
  | succ m ih =>
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [pow_succ, show ((1 - X : ℚ[X]) ^ m * (1 - X)) = (1 - X) ^ m - X * (1 - X) ^ m by ring,
        Polynomial.coeff_sub, Polynomial.coeff_X_mul, ih (r' + 1) (by omega), ih r' (by omega),
        sub_self]

private lemma hPoly_coeff_eq_zero_of_gt {n d k : ℕ} (K : Finset (Finset (Fin n))) (hgt : d < k) :
    (hPoly K d).coeff k = 0 := by
  unfold hPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  let c : ℚ := ((K.filter fun σ : Finset (Fin n) => σ.card = i).card : ℚ)
  change (C c * X ^ i * (1 - X) ^ (d - i)).coeff k = 0
  rw [show C c * X ^ i * (1 - X) ^ (d - i) = X ^ i * (C c * (1 - X) ^ (d - i)) by ring]
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C_mul]
  rw [coeff_one_sub_X_pow_eq_zero_of_gt (d - i) (k - i) (by omega), mul_zero]

private lemma hPoly_palindromic {n d : ℕ} {K : Finset (Finset (Fin n))}
    (hsph : IsHomologySphere K d) :
    ∀ k ≤ d, (hPoly K d).coeff (d - k) = (hPoly K d).coeff k := by
  intro k hk
  have hdim := hsph.2.1.1
  have h1 := hPoly_eq_sum_faces hdim
  have h2 := hPoly_eq_sum_X_sub_one hsph
  conv_lhs => rw [h1]
  conv_rhs => rw [h2]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun σ hσ => ?_)
  exact coeff_X_pow_mul_one_sub_X_pow d σ.card k (hdim σ hσ) hk

private lemma coeff_one_add_X_pow (m k : ℕ) :
    ((1 + X : ℚ[X]) ^ m).coeff k = (m.choose k : ℚ) := by
  rw [show (1 + X : ℚ[X]) = X + 1 by ring, add_pow]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow]
    · intro j _ hjk
      simp [Polynomial.coeff_X_pow, Ne.symm hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    simp [Polynomial.coeff_X_pow, show k ≠ j by omega]

private lemma exists_gamma_of_palindromic :
    ∀ d : ℕ, ∀ P : ℚ[X],
      (∀ k : ℕ, d < k → P.coeff k = 0) →
      (∀ k : ℕ, k ≤ d → P.coeff (d - k) = P.coeff k) →
      ∃ γ : ℕ → ℚ,
        P = ∑ i ∈ Finset.range (d / 2 + 1), C (γ i) * X ^ i * (1 + X) ^ (d - 2 * i) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro P hdeg hpal
    match d with
    | 0 =>
      refine ⟨fun _ => P.coeff 0, ?_⟩
      ext k
      simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        mul_zero, Nat.sub_zero]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [hdeg k (by omega), Polynomial.coeff_C, if_neg hk]
    | 1 =>
      refine ⟨fun _ => P.coeff 0, ?_⟩
      ext k
      simp only [show (1 : ℕ) / 2 = 0 by decide, zero_add, Finset.range_one, Finset.sum_singleton,
        pow_zero, mul_one, mul_zero, Nat.sub_zero, pow_one, Polynomial.coeff_C_mul]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk1 : k = 1
        · subst hk1
          have hp := hpal 0 (by omega)
          simp [Polynomial.coeff_one, Polynomial.coeff_X] at hp ⊢
          exact hp
        · rw [hdeg k (by omega)]
          have h1k : ((1 + X : ℚ[X]).coeff k) = 0 := by
            rw [show (1 + X : ℚ[X]) = (1 + X : ℚ[X]) ^ 1 by simp, coeff_one_add_X_pow]
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
          rw [h1k, mul_zero]
    | d' + 2 =>
      let c : ℚ := P.coeff 0
      let Q : ℚ[X] := P - C c * (1 + X) ^ (d' + 2)
      have hQ_coeff : ∀ k : ℕ, Q.coeff k = P.coeff k - c * ((d' + 2).choose k : ℚ) := by
        intro k
        simp [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_one_add_X_pow]
      have hQ0 : Q.coeff 0 = 0 := by rw [hQ_coeff 0]; simp [c]
      have hQdeg : ∀ k : ℕ, d' + 2 < k → Q.coeff k = 0 := by
        intro k hk
        rw [hQ_coeff k, hdeg k hk, Nat.choose_eq_zero_of_lt hk]; simp
      have hQpal : ∀ k : ℕ, k ≤ d' + 2 → Q.coeff (d' + 2 - k) = Q.coeff k := by
        intro k hk
        rw [hQ_coeff (d' + 2 - k), hQ_coeff k, hpal k hk, Nat.choose_symm hk]
      have hQtop : Q.coeff (d' + 2) = 0 := by
        have := hQpal 0 (by omega)
        simpa [hQ0] using this
      let R : ℚ[X] := ∑ k ∈ Finset.range (d' + 1), C (Q.coeff (k + 1)) * X ^ k
      have hR_coeff : ∀ k : ℕ, R.coeff k = if k ≤ d' then Q.coeff (k + 1) else 0 := by
        intro k
        simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        by_cases hk : k ≤ d'
        · rw [if_pos hk, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; rw [if_neg (Ne.symm hjk)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [if_neg hk]
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hj' := Finset.mem_range.mp hj
          rw [if_neg (by omega)]
      have hQR : Q = X * R := by
        ext k
        cases k with
        | zero => simp [hQ0]
        | succ k =>
          rw [Polynomial.coeff_X_mul, hR_coeff k]
          by_cases hk : k ≤ d'
          · rw [if_pos hk]
          · rw [if_neg hk]
            by_cases hk1 : k = d' + 1
            · subst hk1; exact hQtop
            · exact hQdeg (k + 1) (by omega)
      have hRdeg : ∀ k : ℕ, d' < k → R.coeff k = 0 := by
        intro k hk; rw [hR_coeff k, if_neg (by omega)]
      have hRpal : ∀ k : ℕ, k ≤ d' → R.coeff (d' - k) = R.coeff k := by
        intro k hk
        rw [hR_coeff (d' - k), if_pos (by omega), hR_coeff k, if_pos hk]
        have h1 := hQpal (k + 1) (by omega)
        have heq : d' + 2 - (k + 1) = d' - k + 1 := by omega
        rwa [heq] at h1
      obtain ⟨γ', hRγ⟩ := ih d' (by omega) R hRdeg hRpal
      let γ : ℕ → ℚ := fun i => match i with | 0 => c | j + 1 => γ' j
      refine ⟨γ, ?_⟩
      have hPeq : P = C c * (1 + X) ^ (d' + 2) + X * R := by
        rw [← hQR]; simp [Q]
      rw [hPeq, hRγ, Finset.mul_sum]
      have hrange : (d' + 2) / 2 + 1 = (d' / 2 + 1) + 1 := by omega
      conv_rhs => rw [hrange, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        have hexp : d' + 2 - 2 * (j + 1) = d' - 2 * j := by omega
        rw [hexp]
        change X * (C (γ' j) * X ^ j * (1 + X) ^ (d' - 2 * j)) =
          C (γ' j) * X ^ (j + 1) * (1 + X) ^ (d' - 2 * j)
        rw [pow_succ]; ring
      · simp [γ]

private lemma gamma_coeff_zero {d : ℕ} (γ : ℕ → ℚ) :
    (∑ i ∈ Finset.range (d / 2 + 1), C (γ i) * X ^ i * (1 + X) ^ (d - 2 * i)).coeff 0 = γ 0 := by
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · simp [coeff_one_add_X_pow]
  · intro i _ hi0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [show C (γ (j + 1)) * X ^ (j + 1) * (1 + X) ^ (d - 2 * (j + 1)) =
        X * (C (γ (j + 1)) * X ^ j * (1 + X) ^ (d - 2 * (j + 1))) by rw [pow_succ]; ring]
    simp
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

private lemma gamma_coeff_one {d : ℕ} (hd : 2 ≤ d) (γ : ℕ → ℚ) :
    (∑ i ∈ Finset.range (d / 2 + 1), C (γ i) * X ^ i * (1 + X) ^ (d - 2 * i)).coeff 1 =
      γ 1 + (d : ℚ) * γ 0 := by
  rw [Polynomial.finsetSum_coeff]
  have h01 : (∑ i ∈ Finset.range (d / 2 + 1),
      (C (γ i) * X ^ i * (1 + X) ^ (d - 2 * i)).coeff 1) =
      (C (γ 0) * X ^ 0 * (1 + X) ^ d).coeff 1 +
      (C (γ 1) * X ^ 1 * (1 + X) ^ (d - 2)).coeff 1 := by
    have hsplit : ∀ k : ℕ, 2 ≤ k →
        ∑ i ∈ Finset.range k, (C (γ i) * X ^ i * (1 + X) ^ (d - 2 * i)).coeff 1 =
        (C (γ 0) * X ^ 0 * (1 + X) ^ d).coeff 1 +
        (C (γ 1) * X ^ 1 * (1 + X) ^ (d - 2)).coeff 1 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk2 : k = 1
        · subst hk2
          rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
          simp
        · rw [Finset.sum_range_succ, ih (by omega)]
          have hk_ge2 : 2 ≤ k := by omega
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk_ge2
          have h0 : (C (γ (2 + j)) * X ^ (2 + j) * (1 + X) ^ (d - 2 * (2 + j))).coeff 1 = 0 := by
            rw [show C (γ (2 + j)) * X ^ (2 + j) * (1 + X) ^ (d - 2 * (2 + j)) =
                X ^ 2 * (C (γ (2 + j)) * X ^ j * (1 + X) ^ (d - 2 * (2 + j))) by rw [pow_add]; ring]
            rw [Polynomial.coeff_X_pow_mul']
            simp
          rw [h0, add_zero]
    exact hsplit (d / 2 + 1) (by omega)
  rw [h01]
  have hc0 : (C (γ 0) * X ^ 0 * (1 + X) ^ d).coeff 1 = (d : ℚ) * γ 0 := by
    simp [coeff_one_add_X_pow, mul_comm]
  have hc1 : (C (γ 1) * X ^ 1 * (1 + X) ^ (d - 2)).coeff 1 = γ 1 := by
    rw [show C (γ 1) * X ^ 1 * (1 + X) ^ (d - 2) = X * (C (γ 1) * (1 + X) ^ (d - 2)) by ring]
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_one_add_X_pow]
    simp
  rw [hc0, hc1, add_comm]

private lemma coeff_one_sub_X_pow_zero (m : ℕ) :
    ((1 - X : ℚ[X]) ^ m).coeff 0 = 1 := by
  induction m with
  | zero => simp
  | succ k ihk =>
    rw [pow_succ, Polynomial.mul_coeff_zero, ihk]
    simp

private lemma hPoly_coeff_zero {n d : ℕ} {K : Finset (Finset (Fin n))} (hK : IsComplex K) :
    (hPoly K d).coeff 0 = 1 := by
  unfold hPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · have hfilt : (K.filter fun σ => σ.card = 0) = {∅} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hK.1, h⟩⟩
    rw [hfilt, Finset.card_singleton]
    simp [coeff_one_sub_X_pow_zero]
  · intro i _ hi0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [show C ((K.filter fun σ => σ.card = j + 1).card : ℚ) * X ^ (j + 1) * (1 - X) ^ (d - (j + 1)) =
        X * (C ((K.filter fun σ => σ.card = j + 1).card : ℚ) * X ^ j * (1 - X) ^ (d - (j + 1))) by
      rw [pow_succ]; ring]
    simp
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

private lemma coeff_one_sub_X_pow_one (m : ℕ) :
    ((1 - X : ℚ[X]) ^ m).coeff 1 = -(m : ℚ) := by
  induction m with
  | zero => simp [Polynomial.coeff_one]
  | succ m ih =>
    rw [pow_succ, show ((1 - X : ℚ[X]) ^ m * (1 - X)) = (1 - X) ^ m - X * (1 - X) ^ m by ring]
    rw [Polynomial.coeff_sub, ih, Polynomial.coeff_X_mul, coeff_one_sub_X_pow_zero]
    push_cast; ring

private lemma hPoly_coeff_one {n d : ℕ} (hd : 1 ≤ d) {K : Finset (Finset (Fin n))} (hK : IsComplex K) :
    (hPoly K d).coeff 1 = ((K.filter fun σ => σ.card = 1).card : ℚ) - (d : ℚ) := by
  unfold hPoly
  rw [Polynomial.finsetSum_coeff]
  let fk : ℕ → ℚ := fun i => ((K.filter fun σ : Finset (Fin n) => σ.card = i).card : ℚ)
  change (∑ i ∈ Finset.range (d + 1), (C (fk i) * X ^ i * (1 - X) ^ (d - i)).coeff 1) = fk 1 - (d : ℚ)
  have hsplit : ∀ k : ℕ, 2 ≤ k →
      ∑ i ∈ Finset.range k, (C (fk i) * X ^ i * (1 - X) ^ (d - i)).coeff 1 =
      (C (fk 0) * X ^ 0 * (1 - X) ^ d).coeff 1 +
      (C (fk 1) * X ^ 1 * (1 - X) ^ (d - 1)).coeff 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1
        rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        simp
      · rw [Finset.sum_range_succ, ih (by omega)]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
        have h0 : (C (fk (2 + j)) * X ^ (2 + j) * (1 - X) ^ (d - (2 + j))).coeff 1 = 0 := by
          rw [show C (fk (2 + j)) * X ^ (2 + j) * (1 - X) ^ (d - (2 + j)) =
              X ^ 2 * (C (fk (2 + j)) * X ^ j * (1 - X) ^ (d - (2 + j))) by rw [pow_add]; ring]
          rw [Polynomial.coeff_X_pow_mul']
          simp
        rw [h0, add_zero]
  rw [hsplit (d + 1) (by omega)]
  have hfk0 : fk 0 = 1 := by
    have hfilt0 : (K.filter fun σ => σ.card = 0) = {∅} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hK.1, h⟩⟩
    show ((K.filter fun σ => σ.card = 0).card : ℚ) = 1
    rw [hfilt0]; simp
  rw [hfk0]
  have hc0 : (C (1 : ℚ) * X ^ 0 * (1 - X) ^ d).coeff 1 = -(d : ℚ) := by
    simp [coeff_one_sub_X_pow_one]
  have hc1 : (C (fk 1) * X ^ 1 * (1 - X) ^ (d - 1)).coeff 1 = fk 1 := by
    rw [show C (fk 1) * X ^ 1 * (1 - X) ^ (d - 1) = X * (C (fk 1) * (1 - X) ^ (d - 1)) by ring]
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_one_sub_X_pow_zero, mul_one]
  rw [hc0, hc1]
  ring

private lemma gamma2_eq_for_d4 {n : ℕ} {K : Finset (Finset (Fin n))} (hK : IsComplex K)
    (γ : ℕ → ℚ)
    (hγ : hPoly K 4 = ∑ i ∈ Finset.range (4 / 2 + 1), C (γ i) * X ^ i * (1 + X) ^ (4 - 2 * i)) :
    γ 2 = ((K.filter fun σ => σ.card = 2).card : ℚ) -
      5 * ((K.filter fun σ => σ.card = 1).card : ℚ) + 16 := by
  let fk : ℕ → ℚ := fun i => ((K.filter fun σ : Finset (Fin n) => σ.card = i).card : ℚ)
  have hγ0 : γ 0 = 1 := by
    have := congrArg (fun P => P.coeff 0) hγ
    rw [hPoly_coeff_zero hK, gamma_coeff_zero] at this
    exact this.symm
  have hγ1 : γ 1 = fk 1 - 8 := by
    have := congrArg (fun P => P.coeff 1) hγ
    rw [hPoly_coeff_one (by omega) hK, gamma_coeff_one (by omega), hγ0] at this
    change fk 1 - (4 : ℚ) = γ 1 + (4 : ℚ) * 1 at this
    linarith
  have hc2 := congrArg (fun P => P.coeff 2) hγ
  have hlhs : (hPoly K 4).coeff 2 = fk 2 - 3 * fk 1 + 6 := by
    unfold hPoly
    change (∑ i ∈ Finset.range 5, C (fk i) * X ^ i * (1 - X) ^ (4 - i)).coeff 2 = fk 2 - 3 * fk 1 + 6
    have hfk0 : fk 0 = 1 := by
      have hfilt0 : (K.filter fun σ => σ.card = 0) = {∅} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hK.1, h⟩⟩
      show ((K.filter fun σ => σ.card = 0).card : ℚ) = 1
      rw [hfilt0]; simp
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, hfk0]
    simp only [Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, mul_one, map_one, one_mul]
    have hP0 : ((1 - X : ℚ[X]) ^ 4).coeff 2 = 6 := by
      rw [show (1 - X : ℚ[X]) ^ 4 = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4 by ring]
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have hP1 : (C (fk 1) * X * (1 - X) ^ 3).coeff 2 = -3 * fk 1 := by
      rw [show C (fk 1) * X * (1 - X) ^ 3 =
          C (fk 1) * (X - 3 * X ^ 2 + 3 * X ^ 3 - X ^ 4) by ring]
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; ring
    have hP2 : (C (fk 2) * X ^ 2 * (1 - X) ^ 2).coeff 2 = fk 2 := by
      rw [show C (fk 2) * X ^ 2 * (1 - X) ^ 2 =
          C (fk 2) * (X ^ 2 - 2 * X ^ 3 + X ^ 4) by ring]
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hP3 : (C (fk 3) * X ^ 3 * (1 - X)).coeff 2 = 0 := by
      rw [show C (fk 3) * X ^ 3 * (1 - X) = X ^ 3 * (C (fk 3) * (1 - X)) by ring]
      rw [Polynomial.coeff_X_pow_mul']
      simp
    have hP4 : (C (fk 4) * X ^ 4).coeff 2 = 0 := by
      simp
    simp only [Polynomial.coeff_add, hP0, hP1, hP2, hP3, hP4]
    ring
  have hrhs : (∑ i ∈ Finset.range (4 / 2 + 1), C (γ i) * X ^ i * (1 + X) ^ (4 - 2 * i)).coeff 2 =
      6 * γ 0 + 2 * γ 1 + γ 2 := by
    have h3 : 4 / 2 + 1 = 3 := by decide
    rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.reduceMul, Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, mul_one]
    have hQ0 : (C (γ 0) * (1 + X) ^ 4).coeff 2 = 6 * γ 0 := by
      rw [Polynomial.coeff_C_mul, coeff_one_add_X_pow]
      have h42 : (4 : ℕ).choose 2 = 6 := by decide
      rw [h42]; norm_num; ring
    have hQ1 : (C (γ 1) * X * (1 + X) ^ 2).coeff 2 = 2 * γ 1 := by
      rw [show C (γ 1) * X * (1 + X) ^ 2 = C (γ 1) * (X + 2 * X ^ 2 + X ^ 3) by ring]
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; ring
    have hQ2 : (C (γ 2) * X ^ 2).coeff 2 = γ 2 := by simp
    simp only [Polynomial.coeff_add, hQ0, hQ1, hQ2]
  rw [hlhs, hrhs, hγ0, hγ1] at hc2
  change γ 2 = fk 2 - 5 * fk 1 + 16
  linarith

private lemma card_filter_lt_insert {n : ℕ} (τ : Finset (Fin n)) (v w : Fin n) (hw : w ∉ τ) :
    ((insert w τ).filter fun u => u < v).card =
      (τ.filter fun u => u < v).card + if w < v then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [hw]
  · simp

private lemma card_filter_lt_erase {n : ℕ} (τ : Finset (Fin n)) (v w : Fin n) (hv : v ∈ τ) :
    (τ.filter fun u => u < w).card =
      ((τ.erase v).filter fun u => u < w).card + if v < w then 1 else 0 := by
  have h := card_filter_lt_insert (τ.erase v) w v (Finset.notMem_erase v τ)
  rwa [Finset.insert_erase hv] at h

private lemma cone_not_sphere_homology {n d : ℕ} {K : Finset (Finset (Fin n))}
    (_hd : 1 ≤ d) (v : Fin n) (hv : ∀ σ ∈ K, insert v σ ∈ K) :
    ¬ HasSphereHomology K d := by
  intro hsph
  let s : (Finset (Fin n) → ℚ) →ₗ[ℚ] (Finset (Fin n) → ℚ) :=
    { toFun := fun c σ =>
        if v ∈ σ then (-1 : ℚ) ^ (σ.filter fun u => u < v).card * c (σ.erase v) else 0
      map_add' := fun a b => by
        funext σ
        by_cases h : v ∈ σ <;> simp [h, mul_add]
      map_smul' := fun r a => by
        funext σ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        by_cases h : v ∈ σ
        · simp [h]; ring
        · simp [h] }
  have hs_mem : ∀ c ∈ chains K d, s c ∈ chains K (d + 1) := by
    intro c hc σ hσ
    change (if v ∈ σ then (-1 : ℚ) ^ (σ.filter fun u => u < v).card * c (σ.erase v) else 0) = 0
    split_ifs with hvσ
    · have hnot : ¬ (σ.erase v ∈ K ∧ (σ.erase v).card = d) := by
        rintro ⟨heK, hecard⟩
        apply hσ
        refine ⟨?_, ?_⟩
        · have hins := hv (σ.erase v) heK
          rwa [Finset.insert_erase hvσ] at hins
        · have := Finset.card_erase_add_one hvσ
          omega
      rw [hc (σ.erase v) hnot, mul_zero]
    · rfl
  have hhom : ∀ (c : Finset (Fin n) → ℚ) (τ : Finset (Fin n)),
      boundary n (s c) τ + s (boundary n c) τ = c τ := by
    intro c τ
    by_cases hvτ : v ∈ τ
    · have hbd : boundary n (s c) τ =
          ∑ w ∈ τᶜ, (-1 : ℚ) ^ ((τ.filter fun u => u < w).card +
              ((insert w τ).filter fun u => u < v).card) * c (insert w (τ.erase v)) := by
        change ∑ w ∈ τᶜ, (-1 : ℚ) ^ (τ.filter fun u => u < w).card * s c (insert w τ) = _
        refine Finset.sum_congr rfl (fun w hw => ?_)
        have hwv : w ≠ v := fun h => (Finset.mem_compl.mp hw) (h ▸ hvτ)
        have hvin : v ∈ insert w τ := Finset.mem_insert_of_mem hvτ
        simp only [s, LinearMap.coe_mk, AddHom.coe_mk, if_pos hvin]
        have hei : (insert w τ).erase v = insert w (τ.erase v) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun h => by rcases h.2 with rfl | hx; exact Or.inl rfl; exact Or.inr ⟨h.1, hx⟩,
            fun h => by rcases h with rfl | ⟨h1, h2⟩; exact ⟨hwv, Or.inl rfl⟩; exact ⟨h1, Or.inr h2⟩⟩
        rw [hei, ← mul_assoc, ← pow_add]
      have hsbd : s (boundary n c) τ =
          c τ + ∑ w ∈ τᶜ, (-1 : ℚ) ^ ((τ.filter fun u => u < v).card +
              ((τ.erase v).filter fun u => u < w).card) * c (insert w (τ.erase v)) := by
        change (if v ∈ τ then (-1 : ℚ) ^ (τ.filter fun u => u < v).card *
          (∑ w ∈ (τ.erase v)ᶜ, (-1 : ℚ) ^ ((τ.erase v).filter fun u => u < w).card *
            c (insert w (τ.erase v))) else 0) = _
        rw [if_pos hvτ, Finset.mul_sum]
        have hcompl : (τ.erase v)ᶜ = insert v τᶜ := by
          ext w
          simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, not_and_or, not_not]
        rw [hcompl, Finset.sum_insert (by simp [hvτ])]
        congr 1
        · rw [Finset.insert_erase hvτ, ← mul_assoc, ← pow_add]
          have hfeq : ((τ.erase v).filter fun u => u < v) = (τ.filter fun u => u < v) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨ne_of_lt h.2, h.1⟩, h.2⟩⟩
          rw [hfeq, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        · refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [← mul_assoc, ← pow_add]
      rw [hbd, hsbd, add_left_comm, ← Finset.sum_add_distrib]
      have hzero : (∑ w ∈ τᶜ,
          ((-1 : ℚ) ^ ((τ.filter fun u => u < w).card + ((insert w τ).filter fun u => u < v).card) *
              c (insert w (τ.erase v)) +
           (-1 : ℚ) ^ ((τ.filter fun u => u < v).card + ((τ.erase v).filter fun u => u < w).card) *
              c (insert w (τ.erase v)))) = 0 := by
        refine Finset.sum_eq_zero (fun w hw => ?_)
        have hwnot : w ∉ τ := Finset.mem_compl.mp hw
        have hwv : w ≠ v := fun h => hwnot (h ▸ hvτ)
        rw [card_filter_lt_insert τ v w hwnot, card_filter_lt_erase τ v w hvτ]
        rcases lt_or_gt_of_ne hwv with hlt | hgt
        · have hnlt : ¬ v < w := not_lt.mpr (le_of_lt hlt)
          rw [if_pos hlt, if_neg hnlt, add_zero]
          have hexp : ((τ.erase v).filter fun u => u < w).card + ((τ.filter fun u => u < v).card + 1) =
              ((τ.filter fun u => u < v).card + ((τ.erase v).filter fun u => u < w).card) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        · have hnlt : ¬ w < v := not_lt.mpr (le_of_lt hgt)
          rw [if_neg hnlt, if_pos hgt, add_zero]
          have hexp : (((τ.erase v).filter fun u => u < w).card + 1) + (τ.filter fun u => u < v).card =
              ((τ.filter fun u => u < v).card + ((τ.erase v).filter fun u => u < w).card) + 1 := by omega
          rw [hexp, pow_succ]
          ring
      rw [hzero, add_zero]
    · have hs0 : s (boundary n c) τ = 0 := by
        change (if v ∈ τ then _ else 0) = 0
        rw [if_neg hvτ]
      rw [hs0, add_zero]
      change ∑ w ∈ τᶜ, (-1 : ℚ) ^ (τ.filter fun u => u < w).card * s c (insert w τ) = c τ
      rw [Finset.sum_eq_single v]
      · simp only [s, LinearMap.coe_mk, AddHom.coe_mk, if_pos (Finset.mem_insert_self v τ)]
        rw [Finset.erase_insert hvτ, ← mul_assoc, ← pow_add]
        have hfeq : ((insert v τ).filter fun u => u < v) = (τ.filter fun u => u < v) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun h => ⟨h.1.resolve_left (ne_of_lt h.2), h.2⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩
        rw [hfeq, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      · intro w _ hwv
        have hvn : v ∉ insert w τ := by
          simp [Finset.mem_insert, Ne.symm hwv, hvτ]
        simp [s, hvn]
      · intro hnot
        exact absurd (Finset.mem_compl.mpr hvτ) hnot
  have hle : chains K d ⊓ LinearMap.ker (boundary n) ≤ (chains K (d + 1)).map (boundary n) := by
    rintro c ⟨hcK, hc_ker⟩
    refine ⟨s c, hs_mem c hcK, ?_⟩
    funext τ
    have h := hhom c τ
    have hker : boundary n c = 0 := hc_ker
    rw [hker, map_zero, Pi.zero_apply, add_zero] at h
    exact h
  have hfr_le : Module.finrank ℚ ↥(chains K d ⊓ LinearMap.ker (boundary n)) ≤
      Module.finrank ℚ ↥((chains K (d + 1)).map (boundary n)) :=
    Submodule.finrank_mono hle
  have heq := hsph d
  rw [if_pos rfl] at heq
  omega

private lemma link_isComplex {n : ℕ} {K : Finset (Finset (Fin n))} (hK : IsComplex K)
    {σ : Finset (Fin n)} (hσ : σ ∈ K) : IsComplex (link K σ) := by
  refine ⟨?_, ?_⟩
  · simp [link, hK.1, hσ]
  · intro τ hτ ρ hρτ
    obtain ⟨hτK, hdisj, hunion⟩ := Finset.mem_filter.mp hτ
    refine Finset.mem_filter.mpr ⟨hK.2 τ hτK ρ hρτ, Disjoint.mono_left hρτ hdisj, ?_⟩
    exact hK.2 (τ ∪ σ) hunion (ρ ∪ σ) (Finset.union_subset_union_left hρτ)

private lemma link_link_eq {n : ℕ} {K : Finset (Finset (Fin n))} (hK : IsComplex K)
    {σ τ : Finset (Fin n)} (hτ : τ ∈ link K σ) :
    link (link K σ) τ = link K (τ ∪ σ) := by
  obtain ⟨_, hdisj_τσ, hunion_τσ⟩ := Finset.mem_filter.mp hτ
  ext ρ
  simp only [link, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hρK, hdisj_ρσ, _⟩, hdisj_ρτ, hρτ_in⟩
    refine ⟨hρK, Finset.disjoint_union_right.mpr ⟨hdisj_ρτ, hdisj_ρσ⟩, ?_⟩
    have := hρτ_in.2.2
    rwa [Finset.union_assoc] at this
  · rintro ⟨hρK, hdisj_all, hunion_all⟩
    obtain ⟨hdisj_ρτ, hdisj_ρσ⟩ := Finset.disjoint_union_right.mp hdisj_all
    refine ⟨⟨hρK, hdisj_ρσ, hK.2 _ hunion_all _ (Finset.union_subset_union_right Finset.subset_union_right)⟩,
      hdisj_ρτ, ?_⟩
    refine ⟨hK.2 _ hunion_all _ (Finset.union_subset_union_right Finset.subset_union_left),
      Finset.disjoint_union_left.mpr ⟨hdisj_ρσ, hdisj_τσ⟩, ?_⟩
    rwa [Finset.union_assoc]

private lemma link_isFlag {n : ℕ} {K : Finset (Finset (Fin n))} (hK : IsComplex K)
    (hflag : IsFlag K) {σ : Finset (Fin n)} (hσ : σ ∈ K) : IsFlag (link K σ) := by
  intro s hs1 hs2
  have hsK : s ∈ K := by
    apply hflag s
    · intro v hv; exact (Finset.mem_filter.mp (hs1 v hv)).1
    · intro u hu v hv huv; exact (Finset.mem_filter.mp (hs2 u hu v hv huv)).1
  have hdisj : Disjoint s σ := by
    rw [Finset.disjoint_left]
    intro v hvs hvσ
    have := (Finset.mem_filter.mp (hs1 v hvs)).2.1
    exact Finset.disjoint_left.mp this (Finset.mem_singleton_self v) hvσ
  have hunion : s ∪ σ ∈ K := by
    apply hflag (s ∪ σ)
    · intro v hv
      rcases Finset.mem_union.mp hv with hvs | hvσ
      · exact hK.2 s hsK {v} (Finset.singleton_subset_iff.mpr hvs)
      · exact hK.2 σ hσ {v} (Finset.singleton_subset_iff.mpr hvσ)
    · intro u hu v hv huv
      rcases Finset.mem_union.mp hu with hus | huσ <;> rcases Finset.mem_union.mp hv with hvs | hvσ
      · exact (Finset.mem_filter.mp (hs2 u hus v hvs huv)).1
      · have hu_lk := (Finset.mem_filter.mp (hs1 u hus)).2.2
        apply hK.2 ({u} ∪ σ) hu_lk {u, v}
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_union_right _ hvσ
      · have hv_lk := (Finset.mem_filter.mp (hs1 v hvs)).2.2
        apply hK.2 ({v} ∪ σ) hv_lk {u, v}
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_union_right _ huσ
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · apply hK.2 σ hσ {u, v}
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact huσ
        · rwa [Finset.mem_singleton.mp hx']
  exact Finset.mem_filter.mpr ⟨hsK, hdisj, hunion⟩

private lemma link_isHomologySphere {n d : ℕ} {K : Finset (Finset (Fin n))}
    (hsph : IsHomologySphere K d) {v : Fin n} (hv : {v} ∈ K) (hd : 2 ≤ d) :
    IsHomologySphere (link K {v}) (d - 1) := by
  obtain ⟨hK, hdim, hlink⟩ := hsph
  have hcomp := link_isComplex hK hv
  have hdim_le : ∀ τ ∈ link K {v}, τ.card ≤ d - 1 := by
    simpa using link_dim_le hdim.1 {v}
  have hex_top : ∃ τ ∈ link K {v}, τ.card = d - 1 := by
    by_contra hno
    push Not at hno
    have hlt : ∀ τ ∈ link K {v}, τ.card ≤ d - 2 := fun τ hτ => by
      have := hdim_le τ hτ; have := hno τ hτ; omega
    have hbot : chains (link K {v}) (d - 1) = ⊥ := chains_eq_bot_of_gt hlt (by omega)
    have hbot2 : chains (link K {v}) (d - 1 + 1) = ⊥ := chains_eq_bot_of_gt hlt (by omega)
    have hlk := hlink {v} hv
    simp only [Finset.card_singleton] at hlk
    have h := hlk (d - 1)
    rw [if_pos rfl, hbot, hbot2, bot_inf_eq, Submodule.map_bot, finrank_bot] at h
    omega
  refine ⟨hcomp, ⟨hdim_le, hex_top⟩, ?_⟩
  intro τ hτ
  rw [link_link_eq hK hτ]
  obtain ⟨_, hdisj, hunion⟩ := Finset.mem_filter.mp hτ
  have hcard : (τ ∪ {v}).card = τ.card + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hsub : d - (τ ∪ {v}).card = d - 1 - τ.card := by omega
  rw [← hsub]
  exact hlink (τ ∪ {v}) hunion

private lemma flag_sphere_vertices_ge_two_mul_dim :
    ∀ d : ℕ, 1 ≤ d → ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
      IsHomologySphere K d → IsFlag K →
      2 * d ≤ (K.filter fun σ => σ.card = 1).card := by
  intro d
  induction d with
  | zero => intro h0; omega
  | succ d ih =>
    intro _ n K hsph hflag
    obtain ⟨hK, hdim, hlink⟩ := hsph
    by_cases hd0 : d = 0
    · subst hd0
      have hlink0 := hlink ∅ hK.1
      have hlk_eq : link K ∅ = K := by
        ext τ; simp [link]
      rw [hlk_eq, Finset.card_empty, Nat.sub_zero] at hlink0
      have heul := euler_char_of_sphere_homology hdim.1 hlink0
      rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at heul
      have hfilt0 : (K.filter fun σ => σ.card = 0) = {∅} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hK.1, h⟩⟩
      rw [hfilt0, Finset.card_singleton] at heul
      simp at heul
      omega
    · have hd1 : 1 ≤ d := by omega
      obtain ⟨σ_top, hσ_top, hσ_card⟩ := hdim.2
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp (by omega : 0 < σ_top.card)
      have hv_sing : {v} ∈ K := hK.2 σ_top hσ_top {v} (Finset.singleton_subset_iff.mpr hv_mem)
      have hlk_sph : IsHomologySphere (link K {v}) d := by
        simpa using link_isHomologySphere ⟨hK, hdim, hlink⟩ hv_sing (by omega)
      have hlk_flag : IsFlag (link K {v}) := link_isFlag hK hflag hv_sing
      have hlk_verts := ih hd1 n (link K {v}) hlk_sph hlk_flag
      have hcone_false : ∃ u : Fin n, {u} ∈ K ∧ u ≠ v ∧ {u, v} ∉ K := by
        by_contra hall
        push Not at hall
        have hcone : ∀ σ ∈ K, insert v σ ∈ K := by
          intro σ hσ
          apply hflag (insert v σ)
          · intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hwσ
            · exact hv_sing
            · exact hK.2 σ hσ {w} (Finset.singleton_subset_iff.mpr hwσ)
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxσ <;>
              rcases Finset.mem_insert.mp hy with rfl | hyσ
            · exact absurd rfl hxy
            · have hy_sing : {y} ∈ K := hK.2 σ hσ {y} (Finset.singleton_subset_iff.mpr hyσ)
              have hpair := hall y hy_sing (Ne.symm hxy)
              rwa [Finset.pair_comm] at hpair
            · have hx_sing : {x} ∈ K := hK.2 σ hσ {x} (Finset.singleton_subset_iff.mpr hxσ)
              exact hall x hx_sing hxy
            · apply hK.2 σ hσ {x, y}
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hxσ
              · rwa [Finset.mem_singleton.mp hz']
        have hlink0 := hlink ∅ hK.1
        have hlk_eq : link K ∅ = K := by ext τ; simp [link]
        rw [hlk_eq, Finset.card_empty, Nat.sub_zero] at hlink0
        exact cone_not_sphere_homology (by omega) v hcone hlink0
      obtain ⟨u, hu_sing, huv, huv_not⟩ := hcone_false
      let V_lk := (link K {v}).filter fun σ => σ.card = 1
      let V_K := K.filter fun σ => σ.card = 1
      have hsub : insert {v} (insert {u} V_lk) ⊆ V_K := by
        intro σ hσ
        rcases Finset.mem_insert.mp hσ with rfl | hσ'
        · exact Finset.mem_filter.mpr ⟨hv_sing, Finset.card_singleton v⟩
        · rcases Finset.mem_insert.mp hσ' with rfl | hσ''
          · exact Finset.mem_filter.mpr ⟨hu_sing, Finset.card_singleton u⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hσ''
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
      have hv_not_lk : {v} ∉ V_lk := by
        intro hm
        have hdisj := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1
        exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self v) (Finset.mem_singleton_self v)
      have hu_not_lk : {u} ∉ V_lk := by
        intro hm
        have hun := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2
        have hpair : ({u} ∪ {v} : Finset (Fin n)) = {u, v} := by ext x; simp
        rw [hpair] at hun
        exact huv_not hun
      have hvu_ne : ({v} : Finset (Fin n)) ≠ {u} := fun h =>
        huv (Finset.singleton_injective h).symm
      have hcard_ins : (insert {v} (insert {u} V_lk)).card = V_lk.card + 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hu_not_lk]
        simp [hvu_ne, hv_not_lk]
      have hle := Finset.card_le_card hsub
      rw [hcard_ins] at hle
      change 2 * d ≤ V_lk.card at hlk_verts
      change 2 * (d + 1) ≤ V_K.card
      omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_gal_gamma_positivity_flag_homology_spheres.main := by
  intro h1 h2 n d K hd hsph hflag
  obtain ⟨γ, hγ⟩ := exists_gamma_of_palindromic d (hPoly K d)
    (fun k hk => hPoly_coeff_eq_zero_of_gt K hk) (hPoly_palindromic hsph)
  refine ⟨γ, ?_, hγ⟩
  have hγ0 : γ 0 = 1 := by
    have := congrArg (fun P => P.coeff 0) hγ
    rw [hPoly_coeff_zero hsph.1, gamma_coeff_zero] at this
    exact this.symm
  have hverts : 2 * d ≤ (K.filter fun σ => σ.card = 1).card :=
    flag_sphere_vertices_ge_two_mul_dim d hd n K hsph hflag
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; rw [hγ0]; norm_num
  · by_cases hi1 : i = 1
    · subst hi1
      have hd2 : 2 ≤ d := by omega
      have hγ1 : γ 1 = ((K.filter fun σ => σ.card = 1).card : ℚ) - 2 * (d : ℚ) := by
        have := congrArg (fun P => P.coeff 1) hγ
        rw [hPoly_coeff_one hd hsph.1, gamma_coeff_one hd2, hγ0] at this
        linarith
      rw [hγ1]
      have hq : (2 * d : ℚ) ≤ ((K.filter fun σ => σ.card = 1).card : ℚ) := by exact_mod_cast hverts
      linarith
    · have hi2 : 2 ≤ i := by omega
      have hd4 : 4 ≤ d := by omega
      by_cases hdeq4 : d = 4
      · subst hdeq4
        have hi_eq2 : i = 2 := by omega
        subst hi_eq2
        rw [gamma2_eq_for_d4 hsph.1 γ hγ]
        have hcd := h1 n K hsph hflag
        have hq : (5 * (K.filter fun σ => σ.card = 1).card : ℚ) ≤
            ((K.filter fun σ => σ.card = 2).card : ℚ) + 16 := by exact_mod_cast hcd
        linarith
      · exact h2 n d K (by omega) hsph hflag γ hγ i hi2 hi

end OMA.R_gal_gamma_positivity_flag_homology_spheres_R1
