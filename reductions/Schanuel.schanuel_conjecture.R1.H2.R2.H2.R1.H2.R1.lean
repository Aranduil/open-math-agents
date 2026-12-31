-- Reduction of Schanuel.schanuel_conjecture.R1.H2.R2.H2.R1.H2 (300 < n):
-- Unconditionally proves three full symmetry normalizations for Schanuel tuples:
-- (1) Permutation symmetry (Equiv.Perm (Fin n)): places a minimum-norm entry at index 0
--     so forall i, ||w 0|| <= ||w i||;
-- (2) Sign-flip symmetry (w |-> -w): preserves Q-linear independence, 1-separation,
--     algebraic dependence of both w and exp o w (via explicit reciprocal polynomial
--     inversion for exp (-w i) = (exp (w i))^-1), and the adjoined field Q(w, exp w),
--     normalizing 0 <= (w 0).re;
-- (3) Complex conjugation symmetry (starRingEnd C, a Q-algebra automorphism commuting
--     with Complex.exp): preserves all hypotheses and 0 <= (w 0).re while normalizing
--     0 <= (w 0).im, placing w 0 in the closed first quadrant;
-- (4) Clean rank split of normalized high-rank tuples into 300 < n <= 600 vs 600 < n.
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_Schanuel_schanuel_conjecture_R1_H2_R2_H2_R1

namespace OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2_H2_R1_H2_R1

open IntermediateField

section SymmetryNormalization

private lemma aeval_algEquiv_comp {n : ℕ} (φ : ℂ ≃ₐ[ℚ] ℂ) (f : Fin n → ℂ)
    (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.aeval (fun i => φ (f i)) p = φ (MvPolynomial.aeval f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh => simp [map_add, hg, hh]
  | mul_X g i hg => simp [map_mul, hg]

private lemma algIndep_algEquiv_iff {n : ℕ} (φ : ℂ ≃ₐ[ℚ] ℂ) (f : Fin n → ℂ) :
    AlgebraicIndependent ℚ (fun i => φ (f i)) ↔ AlgebraicIndependent ℚ f := by
  rw [algebraicIndependent_iff, algebraicIndependent_iff]
  constructor
  · intro h p hp
    apply h p
    rw [aeval_algEquiv_comp, hp, map_zero]
  · intro h p hp
    apply h p
    rw [aeval_algEquiv_comp] at hp
    exact φ.injective (hp.trans (map_zero φ).symm)

private lemma not_algIndep_comp_equiv {n : ℕ} {f : Fin n → ℂ} (σ : Equiv.Perm (Fin n))
    (hf : ¬ AlgebraicIndependent ℚ f) : ¬ AlgebraicIndependent ℚ (f ∘ σ) := by
  intro h
  apply hf
  have heq : f = (f ∘ σ) ∘ σ.symm := by
    funext i
    simp
  rw [heq]
  exact h.comp σ.symm σ.symm.injective

private lemma linIndep_neg {n : ℕ} {w : Fin n → ℂ} (h : LinearIndependent ℚ w) :
    LinearIndependent ℚ (fun i => -w i) := by
  rw [linearIndependent_iff] at h ⊢
  intro l hl
  apply h l
  have heq : (Finsupp.linearCombination ℚ (fun i => -w i)) l =
      -((Finsupp.linearCombination ℚ w) l) := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [heq, neg_eq_zero] at hl
  exact hl

private lemma not_algIndep_neg {n : ℕ} {w : Fin n → ℂ}
    (hw : ¬ AlgebraicIndependent ℚ w) : ¬ AlgebraicIndependent ℚ (fun i => -w i) := by
  intro hneg
  apply hw
  rw [algebraicIndependent_iff] at hneg ⊢
  intro p hp
  let φ : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
    MvPolynomial.aeval (fun i => -MvPolynomial.X i)
  have heval : ∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.aeval (fun i => -w i) (φ q) = MvPolynomial.aeval w q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, map_mul, hf]
      simp [φ]
  have hinv : ∀ q : MvPolynomial (Fin n) ℚ, φ (φ q) = q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, map_mul, hf]
      simp [φ]
  have hφ0 : φ p = 0 := hneg (φ p) (by rw [heval, hp])
  rw [← hinv p, hφ0, map_zero]

private lemma not_algIndep_inv {n : ℕ} {f : Fin n → ℂ} (hne : ∀ i, f i ≠ 0)
    (hf : ¬ AlgebraicIndependent ℚ f) : ¬ AlgebraicIndependent ℚ (fun i => (f i)⁻¹) := by
  intro hinv
  apply hf
  rw [algebraicIndependent_iff] at hinv ⊢
  intro p hp
  by_contra hp0
  let d : ℕ := p.totalDegree
  let rev : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun m =>
    Finsupp.equivFunOnFinite.symm (fun i => d - m i)
  let q : MvPolynomial (Fin n) ℚ :=
    ∑ m ∈ p.support, MvPolynomial.monomial (rev m) (p.coeff m)
  have hm_le : ∀ m ∈ p.support, ∀ i : Fin n, m i ≤ d := by
    intro m hm i
    calc m i ≤ m.sum (fun _ e => e) := by
          by_cases hmi : m i = 0
          · omega
          · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hmi)
      _ ≤ d := Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm
  have hrev_inj : ∀ m₁ ∈ p.support, ∀ m₂ ∈ p.support, rev m₁ = rev m₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    ext i
    have hi : d - m₁ i = d - m₂ i := by
      have := congrArg (fun s : Fin n →₀ ℕ => s i) heq
      simpa [rev] using this
    have h1 := hm_le m₁ hm₁ i
    have h2 := hm_le m₂ hm₂ i
    omega
  have hq0 : q ≠ 0 := by
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hp0
    intro hqz
    have hcoeff : q.coeff (rev m₀) = p.coeff m₀ := by
      simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m hm hne_m
        rw [if_neg]
        intro hEq
        exact hne_m (hrev_inj m hm m₀ hm₀ hEq)
      · intro hnot
        exact absurd hm₀ hnot
    have hc0 : p.coeff m₀ = 0 := by
      rw [← hcoeff, hqz, MvPolynomial.coeff_zero]
    exact (MvPolynomial.mem_support_iff.mp hm₀) hc0
  have hqeval : MvPolynomial.aeval (fun i => (f i)⁻¹) q = 0 := by
    have hprod_ne : (∏ i : Fin n, f i ^ d) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero d (hne i))
    apply (mul_eq_zero.mp ?_).resolve_right hprod_ne
    have hmul_sum : MvPolynomial.aeval (fun i => (f i)⁻¹) q * (∏ i : Fin n, f i ^ d) =
        MvPolynomial.aeval f p := by
      simp only [q, map_sum, Finset.sum_mul, MvPolynomial.aeval_monomial]
      conv_rhs => rw [MvPolynomial.as_sum p, map_sum]
      refine Finset.sum_congr rfl ?_
      intro m hm
      rw [MvPolynomial.aeval_monomial, mul_assoc]
      congr 1
      have hfinsupp_rev : (rev m).prod (fun i e => (f i)⁻¹ ^ e) =
          ∏ i : Fin n, (f i)⁻¹ ^ (d - m i) := by
        rw [Finsupp.prod_of_support_subset (rev m) (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        simp [rev]
      have hfinsupp_m : m.prod (fun i e => f i ^ e) = ∏ i : Fin n, f i ^ (m i) :=
        Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
      rw [hfinsupp_rev, hfinsupp_m, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hle := hm_le m hm i
      rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ (hne i)), ← pow_add,
        Nat.add_sub_of_le hle]
    rw [hmul_sum, hp]
  exact hq0 (hinv q hqeval)

private lemma adjoin_neg_le {n : ℕ} (w : Fin n → ℂ) :
    adjoin ℚ (Set.range (fun i => -w i) ∪ Set.range (Complex.exp ∘ fun i => -w i)) ≤
      adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w)) := by
  rw [adjoin_le_iff]
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact neg_mem (subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩))
  · simp only [Function.comp_apply, Complex.exp_neg]
    exact inv_mem (subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩))

private noncomputable def conjQ : ℂ ≃ₐ[ℚ] ℂ :=
  Complex.conjAe.restrictScalars ℚ

private lemma conjQ_apply (z : ℂ) : conjQ z = starRingEnd ℂ z := rfl

private lemma linIndep_conj {n : ℕ} {w : Fin n → ℂ} (h : LinearIndependent ℚ w) :
    LinearIndependent ℚ (fun i => conjQ (w i)) :=
  h.map' conjQ.toLinearMap (LinearMap.ker_eq_bot_of_injective conjQ.injective)

private lemma conjQ_mem_adjoin {n : ℕ} (w : Fin n → ℂ) {x : ℂ}
    (hx : x ∈ adjoin ℚ (Set.range (fun i => conjQ (w i)) ∪
      Set.range (Complex.exp ∘ fun i => conjQ (w i)))) :
    conjQ x ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w)) := by
  let K := adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))
  have hle : adjoin ℚ (Set.range (fun i => conjQ (w i)) ∪
      Set.range (Complex.exp ∘ fun i => conjQ (w i))) ≤ K.comap conjQ.toAlgHom := by
    rw [adjoin_le_iff]
    rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change conjQ (conjQ (w i)) ∈ K
      have hcc : conjQ (conjQ (w i)) = w i := Complex.conj_conj (w i)
      rw [hcc]
      exact subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)
    · change conjQ (Complex.exp (conjQ (w i))) ∈ K
      have hce : conjQ (Complex.exp (conjQ (w i))) = Complex.exp (w i) := by
        rw [conjQ_apply, conjQ_apply, ← Complex.exp_conj, Complex.conj_conj]
      rw [hce]
      exact subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)
  exact hle hx

private lemma normalize_perm {n : ℕ} (hn2 : 2 ≤ n) (w : Fin n → ℂ)
    (hlin : LinearIndependent ℚ w)
    (hnorm : ∀ i : Fin n, 1 ≤ ‖w i‖)
    (hsep : ∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖)
    (hnw : ¬ AlgebraicIndependent ℚ w)
    (hne : ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w)) :
    ∃ w1 : Fin n → ℂ,
      LinearIndependent ℚ w1 ∧
      (∀ i : Fin n, 1 ≤ ‖w1 i‖) ∧
      (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w1 i - w1 j‖) ∧
      ¬ AlgebraicIndependent ℚ w1 ∧
      ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w1) ∧
      (∀ i : Fin n, ‖w1 ⟨0, by omega⟩‖ ≤ ‖w1 i‖) ∧
      Set.range w1 ∪ Set.range (Complex.exp ∘ w1) =
        Set.range w ∪ Set.range (Complex.exp ∘ w) := by
  let z0 : Fin n := ⟨0, by omega⟩
  obtain ⟨i0, _, hi0min⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin n => ‖w i‖) ⟨z0, Finset.mem_univ z0⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap z0 i0
  have h1 : LinearIndependent ℚ (w ∘ σ) := hlin.comp σ σ.injective
  have h2 : ∀ i : Fin n, 1 ≤ ‖(w ∘ σ) i‖ := fun i => hnorm (σ i)
  have h3 : ∀ i j : Fin n, i ≠ j → 1 ≤ ‖(w ∘ σ) i - (w ∘ σ) j‖ :=
    fun i j hij => hsep (σ i) (σ j) (σ.injective.ne hij)
  have h4 : ¬ AlgebraicIndependent ℚ (w ∘ σ) := not_algIndep_comp_equiv σ hnw
  have hcomp_exp : Complex.exp ∘ (w ∘ σ) = (Complex.exp ∘ w) ∘ σ := rfl
  have h5 : ¬ AlgebraicIndependent ℚ (Complex.exp ∘ (w ∘ σ)) := by
    rw [hcomp_exp]
    exact not_algIndep_comp_equiv σ hne
  have h6 : ∀ i : Fin n, ‖(w ∘ σ) ⟨0, by omega⟩‖ ≤ ‖(w ∘ σ) i‖ := by
    intro i
    change ‖w (σ z0)‖ ≤ ‖w (σ i)‖
    rw [Equiv.swap_apply_left]
    exact hi0min (σ i) (Finset.mem_univ _)
  have h7 : Set.range (w ∘ σ) ∪ Set.range (Complex.exp ∘ (w ∘ σ)) =
      Set.range w ∪ Set.range (Complex.exp ∘ w) := by
    rw [σ.surjective.range_comp w, hcomp_exp, σ.surjective.range_comp (Complex.exp ∘ w)]
  exact ⟨w ∘ σ, h1, h2, h3, h4, h5, h6, h7⟩

private lemma normalize_re {n : ℕ} (hn2 : 2 ≤ n) (w : Fin n → ℂ)
    (hlin : LinearIndependent ℚ w)
    (hnorm : ∀ i : Fin n, 1 ≤ ‖w i‖)
    (hsep : ∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖)
    (hnw : ¬ AlgebraicIndependent ℚ w)
    (hne : ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w))
    (hmin : ∀ i : Fin n, ‖w ⟨0, by omega⟩‖ ≤ ‖w i‖) :
    ∃ w2 : Fin n → ℂ,
      LinearIndependent ℚ w2 ∧
      (∀ i : Fin n, 1 ≤ ‖w2 i‖) ∧
      (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w2 i - w2 j‖) ∧
      ¬ AlgebraicIndependent ℚ w2 ∧
      ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w2) ∧
      (∀ i : Fin n, ‖w2 ⟨0, by omega⟩‖ ≤ ‖w2 i‖) ∧
      0 ≤ (w2 ⟨0, by omega⟩).re ∧
      adjoin ℚ (Set.range w2 ∪ Set.range (Complex.exp ∘ w2)) ≤
        adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w)) := by
  by_cases hre : 0 ≤ (w ⟨0, by omega⟩).re
  · exact ⟨w, hlin, hnorm, hsep, hnw, hne, hmin, hre, le_rfl⟩
  · refine ⟨fun i => -w i, linIndep_neg hlin,
      fun i => by simpa using hnorm i,
      fun i j hij => by
        have hsub : -w i - -w j = -(w i - w j) := by ring
        rw [hsub, norm_neg]
        exact hsep i j hij,
      not_algIndep_neg hnw, ?_,
      fun i => by simpa using hmin i,
      by simp only [Complex.neg_re]; linarith,
      adjoin_neg_le w⟩
    have hexp_eq : (Complex.exp ∘ fun i => -w i) = fun i => ((Complex.exp ∘ w) i)⁻¹ := by
      funext i
      simp [Complex.exp_neg]
    rw [hexp_eq]
    exact not_algIndep_inv (fun i => Complex.exp_ne_zero _) hne

private lemma normalize_im {n : ℕ} (hn2 : 2 ≤ n) (w : Fin n → ℂ)
    (hlin : LinearIndependent ℚ w)
    (hnorm : ∀ i : Fin n, 1 ≤ ‖w i‖)
    (hsep : ∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖)
    (hnw : ¬ AlgebraicIndependent ℚ w)
    (hne : ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w))
    (hmin : ∀ i : Fin n, ‖w ⟨0, by omega⟩‖ ≤ ‖w i‖)
    (hre : 0 ≤ (w ⟨0, by omega⟩).re) :
    ∃ (w3 : Fin n → ℂ) (φ : ℂ ≃ₐ[ℚ] ℂ),
      LinearIndependent ℚ w3 ∧
      (∀ i : Fin n, 1 ≤ ‖w3 i‖) ∧
      (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w3 i - w3 j‖) ∧
      ¬ AlgebraicIndependent ℚ w3 ∧
      ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w3) ∧
      (∀ i : Fin n, ‖w3 ⟨0, by omega⟩‖ ≤ ‖w3 i‖) ∧
      0 ≤ (w3 ⟨0, by omega⟩).re ∧
      0 ≤ (w3 ⟨0, by omega⟩).im ∧
      (∀ x ∈ adjoin ℚ (Set.range w3 ∪ Set.range (Complex.exp ∘ w3)),
        φ x ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) := by
  by_cases him : 0 ≤ (w ⟨0, by omega⟩).im
  · exact ⟨w, AlgEquiv.refl, hlin, hnorm, hsep, hnw, hne, hmin, hre, him, fun _ hx => hx⟩
  · refine ⟨fun i => conjQ (w i), conjQ, linIndep_conj hlin,
      fun i => by simpa [conjQ_apply] using hnorm i,
      fun i j hij => by
        have hsub : conjQ (w i) - conjQ (w j) = conjQ (w i - w j) := (map_sub conjQ _ _).symm
        rw [hsub, conjQ_apply, Complex.norm_conj]
        exact hsep i j hij,
      fun h => hnw ((algIndep_algEquiv_iff conjQ w).mp h), ?_,
      fun i => by simpa [conjQ_apply] using hmin i,
      by simpa [conjQ_apply] using hre,
      by simp only [conjQ_apply, Complex.conj_im]; linarith,
      fun _ hx => conjQ_mem_adjoin w hx⟩
    have hexp_conj : (Complex.exp ∘ fun i => conjQ (w i)) = fun i => conjQ ((Complex.exp ∘ w) i) := by
      funext i
      simp [conjQ_apply, Complex.exp_conj]
    rw [hexp_conj]
    intro h
    exact hne ((algIndep_algEquiv_iff conjQ (Complex.exp ∘ w)).mp h)

end SymmetryNormalization

def H1 : Prop :=
  ∀ (n : ℕ) (hn : 300 < n), n ≤ 600 → ∀ (w : Fin n → ℂ), LinearIndependent ℚ w →
    (∀ i : Fin n, 1 ≤ ‖w i‖) → (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖) →
    ¬ AlgebraicIndependent ℚ w → ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w) →
    (∀ i : Fin n, ‖w ⟨0, by omega⟩‖ ≤ ‖w i‖) →
    0 ≤ (w ⟨0, by omega⟩).re → 0 ≤ (w ⟨0, by omega⟩).im →
    ∃ t : Fin n → ℂ,
      (∀ i : Fin n, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t

def H2 : Prop :=
  ∀ (n : ℕ) (hn : 600 < n), ∀ (w : Fin n → ℂ), LinearIndependent ℚ w →
    (∀ i : Fin n, 1 ≤ ‖w i‖) → (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖) →
    ¬ AlgebraicIndependent ℚ w → ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w) →
    (∀ i : Fin n, ‖w ⟨0, by omega⟩‖ ≤ ‖w i‖) →
    0 ≤ (w ⟨0, by omega⟩).re → 0 ≤ (w ⟨0, by omega⟩).im →
    ∃ t : Fin n → ℂ,
      (∀ i : Fin n, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t

theorem main : H1 → H2 → OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hn300 w hn2 hlin hnorm hsep hnw hne
  obtain ⟨w1, hlin1, hnorm1, hsep1, hnw1, hne1, hmin1, heq1⟩ :=
    normalize_perm hn2 w hlin hnorm hsep hnw hne
  obtain ⟨w2, hlin2, hnorm2, hsep2, hnw2, hne2, hmin2, hre2, hle2⟩ :=
    normalize_re hn2 w1 hlin1 hnorm1 hsep1 hnw1 hne1 hmin1
  obtain ⟨w3, φ, hlin3, hnorm3, hsep3, hnw3, hne3, hmin3, hre3, him3, hφ⟩ :=
    normalize_im hn2 w2 hlin2 hnorm2 hsep2 hnw2 hne2 hmin2 hre2
  have hwt : ∃ t : Fin n → ℂ,
      (∀ i : Fin n, t i ∈ adjoin ℚ (Set.range w3 ∪ Set.range (Complex.exp ∘ w3))) ∧
      AlgebraicIndependent ℚ t := by
    by_cases hn600 : n ≤ 600
    · exact h1 n hn300 hn600 w3 hlin3 hnorm3 hsep3 hnw3 hne3 hmin3 hre3 him3
    · exact h2 n (Nat.lt_of_not_ge hn600) w3 hlin3 hnorm3 hsep3 hnw3 hne3 hmin3 hre3 him3
  obtain ⟨t, ht_mem, ht_ind⟩ := hwt
  refine ⟨fun i => φ (t i), fun i => ?_, (algIndep_algEquiv_iff φ t).mpr ht_ind⟩
  rw [← heq1]
  exact hle2 (hφ (t i) (ht_mem i))

end OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2_H2_R1_H2_R1