import OMAReductions.R_isospectral_spherical_space_forms_smallest_dimension_R1

-- Proof of isospectral-spherical-space-forms-smallest-dimension.R1.H1
-- Fischer inner product + O(8)-equivariance of lap and multiplication by r^2:
--   1) For k <= 1, lap vanishes on homogeneousSubmodule (Fin 8) R k.
--   2) For every k, multiplication by r^2 maps I_k into I_{k+2}, lap maps I_{k+2} into I_k,
--      and lap o mul_{r^2} : I_k -> I_k is injective via the Fischer adjoint identity
--      <X_i * p, q>_F = <p, pderiv i q>_F, hence surjective on finite-dimensional I_k;
--      rank-nullity yields finrank I_{k+2} = finrank (invHarm 8 (k+2) G) + finrank I_k.

open OMA.S_isospectral_spherical_space_forms_smallest_dimension MvPolynomial
open scoped Matrix

private noncomputable def r2 : MvPolynomial (Fin 8) ℝ :=
  ∑ i : Fin 8, (X i : MvPolynomial (Fin 8) ℝ) ^ 2

private lemma r2_isHomogeneous : r2.IsHomogeneous 2 := by
  unfold r2
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa [sq] using (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ i)

private lemma r2_ne_zero : r2 ≠ 0 := by
  intro h
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 8) 2)) h
  simp only [r2, map_sum, MvPolynomial.coeff_zero] at hc
  have hterm : ∀ i : Fin 8,
      MvPolynomial.coeff (Finsupp.single (0 : Fin 8) 2) ((X i : MvPolynomial (Fin 8) ℝ) ^ 2) =
      if i = 0 then (1 : ℝ) else 0 := by
    intro i
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases hi : i = 0
    · subst hi; simp
    · have hne : Finsupp.single i 2 ≠ Finsupp.single (0 : Fin 8) 2 := by
        intro heq
        have := congrArg (fun f : Fin 8 →₀ ℕ => f i) heq
        simp [hi] at this
      simp [hi, hne]
  have hsum : (∑ i : Fin 8, MvPolynomial.coeff (Finsupp.single (0 : Fin 8) 2) ((X i : MvPolynomial (Fin 8) ℝ) ^ 2)) = 0 := hc
  simp_rw [hterm] at hsum
  simp at hsum

private lemma sub_r2_eq (g : Matrix.orthogonalGroup (Fin 8) ℝ) :
    sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ) r2 = r2 := by
  have hgt : (g.1 : Matrix (Fin 8) (Fin 8) ℝ) * (g.1 : Matrix (Fin 8) (Fin 8) ℝ)ᵀ = 1 := by
    have hg := Matrix.mem_unitaryGroup_iff.mp g.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hg
  unfold r2 sub
  rw [map_sum]
  have hsq : ∀ j : Fin 8,
      (aeval (fun l : Fin 8 => ∑ i : Fin 8, C ((g.1 : Matrix (Fin 8) (Fin 8) ℝ) i l) * X i))
        ((X j : MvPolynomial (Fin 8) ℝ) ^ 2) =
      ∑ a : Fin 8, ∑ b : Fin 8,
        C ((g.1 : Matrix (Fin 8) (Fin 8) ℝ) a j * (g.1 : Matrix (Fin 8) (Fin 8) ℝ) b j) *
          (X a * X b) := by
    intro j
    rw [map_pow, aeval_X, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : ∀ a : Fin 8,
      ∑ j : Fin 8, ∑ b : Fin 8,
        C ((g.1 : Matrix (Fin 8) (Fin 8) ℝ) a j * (g.1 : Matrix (Fin 8) (Fin 8) ℝ) b j) *
          (X a * X b) =
      ∑ b : Fin 8,
        C (∑ j : Fin 8, (g.1 : Matrix (Fin 8) (Fin 8) ℝ) a j * (g.1 : Matrix (Fin 8) (Fin 8) ℝ) b j) *
          (X a * X b) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
  simp_rw [hswap]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hentry : ∀ b : Fin 8,
      (∑ j : Fin 8, (g.1 : Matrix (Fin 8) (Fin 8) ℝ) a j * (g.1 : Matrix (Fin 8) (Fin 8) ℝ) b j) =
      if a = b then 1 else 0 := by
    intro b
    have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M a b) hgt
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  simp_rw [hentry]
  simp [sq]

private lemma pderiv_sub (A : Matrix (Fin 8) (Fin 8) ℝ) (a : Fin 8) (p : MvPolynomial (Fin 8) ℝ) :
    pderiv a (sub 8 A p) = ∑ b : Fin 8, C (A a b) * sub 8 A (pderiv b p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [sub]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, Derivation.leibniz, pderiv_X, smul_eq_mul, hp]
    have hsubX : pderiv a (sub 8 A (X j)) = C (A a j) := by
      simp only [sub, aeval_X, map_sum, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
        mul_zero, add_zero, mul_ite, mul_one]
      simp [Pi.single_apply, Finset.sum_ite_eq']
    rw [hsubX]
    have hrhs : (∑ b : Fin 8, C (A a b) * sub 8 A (p * Pi.single (M := fun _ : Fin 8 => MvPolynomial (Fin 8) ℝ) b 1 j + X j * pderiv b p)) =
        C (A a j) * sub 8 A p + ∑ b : Fin 8, C (A a b) * (sub 8 A (X j) * sub 8 A (pderiv b p)) := by
      have hterm : ∀ b : Fin 8,
          C (A a b) * sub 8 A (p * Pi.single (M := fun _ : Fin 8 => MvPolynomial (Fin 8) ℝ) b 1 j + X j * pderiv b p) =
          (if j = b then C (A a b) * sub 8 A p else 0) +
            C (A a b) * (sub 8 A (X j) * sub 8 A (pderiv b p)) := by
        intro b
        rw [map_add, map_mul, map_mul, mul_add]
        congr 1
        by_cases hjb : j = b
        · subst hjb; simp
        · simp [Pi.single_apply, hjb]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    rw [hrhs, Finset.mul_sum]
    have hcomm :
        (∑ b : Fin 8, sub 8 A (X j) * (C (A a b) * sub 8 A (pderiv b p))) =
        (∑ b : Fin 8, C (A a b) * (sub 8 A (X j) * sub 8 A (pderiv b p))) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hcomm]
    ring

private lemma lap_sub (g : Matrix.orthogonalGroup (Fin 8) ℝ) (p : MvPolynomial (Fin 8) ℝ) :
    lap 8 (sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ) p) =
      sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ) (lap 8 p) := by
  have htg : (g.1 : Matrix (Fin 8) (Fin 8) ℝ)ᵀ * (g.1 : Matrix (Fin 8) (Fin 8) ℝ) = 1 := by
    have hg := Matrix.mem_unitaryGroup_iff'.mp g.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hg
  simp only [lap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe, map_sum]
  have hstep : ∀ a : Fin 8,
      pderiv a (pderiv a (sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ) p)) =
      ∑ b : Fin 8, ∑ c : Fin 8,
        C ((g.1 : Matrix (Fin 8) (Fin 8) ℝ) a b * (g.1 : Matrix (Fin 8) (Fin 8) ℝ) a c) *
          sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ) (pderiv c (pderiv b p)) := by
    intro a
    rw [pderiv_sub, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul]
    ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ c : Fin 8,
      (∑ a : Fin 8,
        C ((g.1 : Matrix (Fin 8) (Fin 8) ℝ) a b * (g.1 : Matrix (Fin 8) (Fin 8) ℝ) a c) *
          sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ) (pderiv c (pderiv b p))) =
      if b = c then sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ) (pderiv c (pderiv b p)) else 0 := by
    intro c
    rw [← Finset.sum_mul, ← map_sum]
    have hentry :
        (∑ a : Fin 8, (g.1 : Matrix (Fin 8) (Fin 8) ℝ) a b * (g.1 : Matrix (Fin 8) (Fin 8) ℝ) a c) =
        if b = c then 1 else 0 := by
      have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M b c) htg
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    rw [hentry]
    split_ifs <;> simp
  simp_rw [hinner]
  simp

private lemma isHomogeneous_pderiv {k : ℕ} {p : MvPolynomial (Fin 8) ℝ}
    (hp : p.IsHomogeneous (k + 1)) (i : Fin 8) :
    (pderiv i p).IsHomogeneous k := by
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have hne : MvPolynomial.coeff (d + Finsupp.single i 1) p ≠ 0 := by
    intro h0
    apply hd
    rw [h0, zero_mul]
  have hdeg : Finsupp.weight (1 : Fin 8 → ℕ) (d + Finsupp.single i 1) = k + 1 := hp hne
  have hadd : Finsupp.weight (1 : Fin 8 → ℕ) (d + Finsupp.single i 1) = Finsupp.weight (1 : Fin 8 → ℕ) d + 1 := by
    rw [map_add]
    have hs : Finsupp.weight (1 : Fin 8 → ℕ) (Finsupp.single i 1) = 1 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp
    rw [hs]
  change Finsupp.weight (1 : Fin 8 → ℕ) d = k
  omega

private lemma isHomogeneous_lap {k : ℕ} {p : MvPolynomial (Fin 8) ℝ}
    (hp : p.IsHomogeneous (k + 2)) :
    (lap 8 p).IsHomogeneous k := by
  simp only [lap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  exact isHomogeneous_pderiv (isHomogeneous_pderiv hp i) i

private lemma lap_eq_zero_of_deg_le_one {k : ℕ} (hk : k ≤ 1) {p : MvPolynomial (Fin 8) ℝ}
    (hp : p.IsHomogeneous k) :
    lap 8 p = 0 := by
  ext d
  simp only [lap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    MvPolynomial.coeff_zero]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun (i : Fin 8) _ => ?_
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  by_cases h0 : MvPolynomial.coeff (d + Finsupp.single i 1 + Finsupp.single i 1) p = 0
  · simp [h0]
  · exfalso
    have hdeg : Finsupp.weight (1 : Fin 8 → ℕ) (d + Finsupp.single i 1 + Finsupp.single i 1) = k := hp h0
    have hge : Finsupp.weight (1 : Fin 8 → ℕ) (d + Finsupp.single i 1 + Finsupp.single i 1) =
        Finsupp.weight (1 : Fin 8 → ℕ) d + 2 := by
      rw [map_add, map_add]
      have hs : Finsupp.weight (1 : Fin 8 → ℕ) (Finsupp.single i 1) = 1 := by
        rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
        simp
      rw [hs]
    omega

private noncomputable def monoWeight (d : Fin 8 →₀ ℕ) : ℝ :=
  ∏ i : Fin 8, ((d i).factorial : ℝ)

private lemma monoWeight_pos (d : Fin 8 →₀ ℕ) : 0 < monoWeight d := by
  unfold monoWeight
  exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (d i))

private lemma monoWeight_add_single (d : Fin 8 →₀ ℕ) (i : Fin 8) :
    monoWeight (d + Finsupp.single i 1) = ((d i : ℝ) + 1) * monoWeight d := by
  unfold monoWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h1 : ((((d + Finsupp.single i 1 : Fin 8 →₀ ℕ) i).factorial) : ℝ) =
      ((d i : ℝ) + 1) * ((d i).factorial : ℝ) := by
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
  have h2 : ∏ j ∈ Finset.univ.erase i, ((((d + Finsupp.single i 1 : Fin 8 →₀ ℕ) j).factorial) : ℝ) =
      ∏ j ∈ Finset.univ.erase i, ((d j).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Finsupp.single_eq_of_ne hji]
  rw [h1, h2]
  ring

private noncomputable def fischer (p q : MvPolynomial (Fin 8) ℝ) : ℝ :=
  ∑ d ∈ p.support, monoWeight d * p.coeff d * q.coeff d

private lemma fischer_eq_sum_of_subset {p q : MvPolynomial (Fin 8) ℝ} {s : Finset (Fin 8 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    fischer p q = ∑ d ∈ s, monoWeight d * p.coeff d * q.coeff d := by
  unfold fischer
  refine Finset.sum_subset hs fun d _ hd => ?_
  have h0 : p.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
  simp [h0]

private lemma fischer_add_left (p1 p2 q : MvPolynomial (Fin 8) ℝ) :
    fischer (p1 + p2) q = fischer p1 q + fischer p2 q := by
  let s := (p1 + p2).support ∪ p1.support ∪ p2.support
  rw [fischer_eq_sum_of_subset (s := s) (by intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
    fischer_eq_sum_of_subset (s := s) (by intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)),
    fischer_eq_sum_of_subset (s := s) (by intro x hx; exact Finset.mem_union_right _ hx),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_add]
  ring

private lemma fischer_sum_left {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial (Fin 8) ℝ)
    (q : MvPolynomial (Fin 8) ℝ) :
    fischer (∑ i ∈ t, f i) q = ∑ i ∈ t, fischer (f i) q := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [fischer]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fischer_add_left, ih]

private lemma fischer_add_right (p q1 q2 : MvPolynomial (Fin 8) ℝ) :
    fischer p (q1 + q2) = fischer p q1 + fischer p q2 := by
  unfold fischer
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_add]
  ring

private lemma fischer_sum_right {ι : Type*} (t : Finset ι) (p : MvPolynomial (Fin 8) ℝ)
    (f : ι → MvPolynomial (Fin 8) ℝ) :
    fischer p (∑ i ∈ t, f i) = ∑ i ∈ t, fischer p (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [fischer]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fischer_add_right, ih]

private lemma fischer_mul_X_left (i : Fin 8) (p q : MvPolynomial (Fin 8) ℝ) :
    fischer (X i * p) q = fischer p (pderiv i q) := by
  have hsub : (X i * p).support ⊆ p.support.image (fun d => d + Finsupp.single i 1) := by
    intro e he
    rw [MvPolynomial.mem_support_iff] at he
    have hcoeff : MvPolynomial.coeff e (X i * p) =
        if Finsupp.single i 1 ≤ e then p.coeff (e - Finsupp.single i 1) else 0 := by
      rw [mul_comm, MvPolynomial.coeff_mul_X']
      by_cases hle : Finsupp.single i 1 ≤ e
      · have h1 : 1 ≤ e i := by
          have := hle i
          simpa using this
        have hsub_eq : e - Finsupp.single i 1 = Finsupp.update e i (e i - 1) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Finsupp.single_eq_of_ne (Ne.symm hj), hj]
        have hpos : e i ≠ 0 := by omega
        simp [hle, hpos, hsub_eq]
      · have h0 : e i = 0 := by
          by_contra hne
          apply hle
          intro j
          by_cases hj : j = i
          · subst hj; simp; omega
          · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
        simp [hle, h0]
    rw [hcoeff] at he
    split_ifs at he with hle
    · refine Finset.mem_image.mpr ⟨e - Finsupp.single i 1, MvPolynomial.mem_support_iff.mpr he, ?_⟩
      exact tsub_add_cancel_of_le hle
    · exact absurd rfl he
  rw [fischer_eq_sum_of_subset hsub]
  rw [Finset.sum_image (fun d1 _ d2 _ h => add_right_cancel h)]
  unfold fischer
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcX : MvPolynomial.coeff (d + Finsupp.single i 1) (X i * p) = p.coeff d := by
    rw [mul_comm, MvPolynomial.coeff_mul_X]
  rw [hcX, MvPolynomial.coeff_pderiv, monoWeight_add_single]
  ring

private lemma fischer_r2_mul (p q : MvPolynomial (Fin 8) ℝ) :
    fischer (r2 * p) q = fischer p (lap 8 q) := by
  have h1 : r2 * p = ∑ i : Fin 8, X i * (X i * p) := by
    unfold r2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, fischer_sum_left]
  simp only [lap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  rw [fischer_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fischer_mul_X_left, fischer_mul_X_left]

private lemma fischer_self_eq_zero_iff (p : MvPolynomial (Fin 8) ℝ) :
    fischer p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    unfold fischer at h
    have hnonneg : ∀ d ∈ p.support, 0 ≤ monoWeight d * p.coeff d * p.coeff d := fun d _ => by
      have : monoWeight d * p.coeff d * p.coeff d = monoWeight d * (p.coeff d) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (monoWeight_pos d).le (sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
    ext d
    by_cases hd : d ∈ p.support
    · have h0 := hall d hd
      have hsq : monoWeight d * (p.coeff d) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hsq with hw | hc
      · exact absurd hw (ne_of_gt (monoWeight_pos d))
      · exact sq_eq_zero_iff.mp hc
    · exact MvPolynomial.notMem_support_iff.mp hd
  · rintro rfl
    simp [fischer]

private lemma lap_mul_r2_injective (p : MvPolynomial (Fin 8) ℝ) (h : lap 8 (r2 * p) = 0) :
    p = 0 := by
  have hf : fischer (r2 * p) (r2 * p) = 0 := by
    rw [fischer_r2_mul, h]
    simp [fischer]
  have hrp : r2 * p = 0 := (fischer_self_eq_zero_iff (r2 * p)).mp hf
  rcases mul_eq_zero.mp hrp with hr | hp
  · exact absurd hr r2_ne_zero
  · exact hp

private lemma finiteDimensional_homogeneousSubmodule (k : ℕ) :
    FiniteDimensional ℝ (homogeneousSubmodule (Fin 8) ℝ k) := by
  classical
  let S : Finset (Fin 8 →₀ ℕ) :=
    (Finset.univ : Finset (Fin 8 → Fin (k + 1))).image
      (fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ)))
  let B : Set (MvPolynomial (Fin 8) ℝ) := (fun d => MvPolynomial.monomial d (1 : ℝ)) '' (S : Set (Fin 8 →₀ ℕ))
  have hfin : B.Finite := (S.finite_toSet).image _
  have hle : homogeneousSubmodule (Fin 8) ℝ k ≤ Submodule.span ℝ B := by
    intro p hp
    have hdeg : p.IsHomogeneous k := hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdk : Finsupp.weight (1 : Fin 8 → ℕ) d = k := hdeg (MvPolynomial.mem_support_iff.mp hd)
    have hd_mem : d ∈ S := by
      refine Finset.mem_image.mpr ?_
      have hle_i : ∀ i : Fin 8, d i < k + 1 := fun i => by
        have hle1 : d i ≤ Finsupp.weight (1 : Fin 8 → ℕ) d := by
          by_cases hdi : d i = 0
          · omega
          · rw [Finsupp.weight_apply]
            have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hdi
            have := Finset.single_le_sum (f := fun j => d j * 1) (fun _ _ => Nat.zero_le _) hmem
            simpa [Finsupp.sum] using this
        omega
      refine ⟨fun i => ⟨d i, hle_i i⟩, Finset.mem_univ _, ?_⟩
      ext i
      simp
    have hmon : MvPolynomial.monomial d (p.coeff d) =
        p.coeff d • MvPolynomial.monomial d (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hd_mem, rfl⟩)
  haveI : FiniteDimensional ℝ (Submodule.span ℝ B) := FiniteDimensional.span_of_finite ℝ hfin
  exact Submodule.finiteDimensional_of_le hle

theorem OMA.solution : OMA.R_isospectral_spherical_space_forms_smallest_dimension_R1.H1 := by
  intro G _
  let invSet : Submodule ℝ (MvPolynomial (Fin 8) ℝ) :=
    ⨅ g : G, LinearMap.ker ((sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ)).toLinearMap - LinearMap.id)
  have hmem_inv : ∀ p, p ∈ invSet ↔ ∀ g : G, sub 8 (g.1 : Matrix (Fin 8) (Fin 8) ℝ) p = p := by
    intro p
    simp only [invSet, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      AlgHom.toLinearMap_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro k hk
    have heq : invHarm 8 k G = homogeneousSubmodule (Fin 8) ℝ k ⊓ invSet := by
      unfold invHarm
      ext p
      simp only [Submodule.mem_inf, LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨hp, _⟩, hinv⟩
        exact ⟨hp, hinv⟩
      · rintro ⟨hp, hinv⟩
        exact ⟨⟨hp, lap_eq_zero_of_deg_le_one hk hp⟩, hinv⟩
    rw [heq]
  · intro k
    let Ik : Submodule ℝ (MvPolynomial (Fin 8) ℝ) := homogeneousSubmodule (Fin 8) ℝ k ⊓ invSet
    let Ik2 : Submodule ℝ (MvPolynomial (Fin 8) ℝ) := homogeneousSubmodule (Fin 8) ℝ (k + 2) ⊓ invSet
    haveI : FiniteDimensional ℝ (homogeneousSubmodule (Fin 8) ℝ k) :=
      finiteDimensional_homogeneousSubmodule k
    haveI : FiniteDimensional ℝ (homogeneousSubmodule (Fin 8) ℝ (k + 2)) :=
      finiteDimensional_homogeneousSubmodule (k + 2)
    haveI : FiniteDimensional ℝ Ik := Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional ℝ Ik2 := Submodule.finiteDimensional_of_le inf_le_left
    let M : Ik →ₗ[ℝ] Ik2 :=
      { toFun := fun p => ⟨r2 * p.1, by
          refine ⟨?_, (hmem_inv _).mpr fun g => ?_⟩
          · have h2 : r2.IsHomogeneous 2 := r2_isHomogeneous
            have hk' : p.1.IsHomogeneous k := p.2.1
            simpa [Nat.add_comm] using h2.mul hk'
          · rw [map_mul, sub_r2_eq g.1, (hmem_inv p.1).mp p.2.2 g]⟩
        map_add' := fun p q => by ext; simp [mul_add]
        map_smul' := fun c p => by ext; simp [mul_smul_comm] }
    let L : Ik2 →ₗ[ℝ] Ik :=
      { toFun := fun q => ⟨lap 8 q.1, by
          refine ⟨isHomogeneous_lap q.2.1, (hmem_inv _).mpr fun g => ?_⟩
          rw [← lap_sub g.1, (hmem_inv q.1).mp q.2.2 g]⟩
        map_add' := fun p q => by ext; simp
        map_smul' := fun c p => by ext; simp }
    have hcomp_inj : Function.Injective (L.comp M) := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      have h0 : lap 8 (r2 * p.1) = 0 := congrArg Subtype.val hp
      exact Subtype.ext (lap_mul_r2_injective p.1 h0)
    have hcomp_surj : Function.Surjective (L.comp M) :=
      LinearMap.surjective_of_injective hcomp_inj
    have hL_surj : Function.Surjective L := fun y => by
      rcases hcomp_surj y with ⟨x, hx⟩
      exact ⟨M x, hx⟩
    have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hL_surj
    have hker_equiv : LinearMap.ker L ≃ₗ[ℝ] invHarm 8 (k + 2) G :=
      { toFun := fun q => ⟨q.1.1, by
          unfold invHarm
          exact ⟨⟨q.1.2.1, congrArg Subtype.val q.2⟩, q.1.2.2⟩⟩
        invFun := fun q => ⟨⟨q.1, ⟨q.2.1.1, q.2.2⟩⟩, Subtype.ext q.2.1.2⟩
        left_inv := fun q => Subtype.ext (Subtype.ext rfl)
        right_inv := fun q => Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange, finrank_top, hker_equiv.finrank_eq] at hrn
    change Module.finrank ℝ Ik2 = Module.finrank ℝ (invHarm 8 (k + 2) G) + Module.finrank ℝ Ik
    omega
