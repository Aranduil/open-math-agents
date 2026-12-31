import OMAReductions.R_ppt_squared_dim4_R1
import Mathlib

/-!
Proof of `OMA.R_ppt_squared_dim4_R1.H1`:
for any two PPT linear maps `Φ, Ψ : M₄(ℂ) →ₗ[ℂ] M₄(ℂ)`, if either `Φ` or `Ψ` is
entanglement breaking (has separable Choi matrix), then `Ψ ∘ Φ` is entanglement
breaking.

Proof outline:
1. Any completely positive map (`(choi Θ).PosSemidef`) maps positive semidefinite
   `4 × 4` matrices to positive semidefinite `4 × 4` matrices, via the Cholesky /
   square-root factorization `X = Rᴴ * R` and evaluating `choi Θ` on rank-one
   vector products `z_m (a, j) = R m a * y j`.
2. Symmetrically, contracting the second tensor factor of `choi Φ` against a
   positive semidefinite matrix `C = Rᴴ * R` yields a positive semidefinite `4 × 4`
   matrix `A' i k = ∑ a b, choi Φ (i, a) (k, b) * C a b`.
3. Substituting a separable decomposition of `choi Φ` or `choi Ψ` into the Choi
   composition identity `choi_comp_apply` gives a separable decomposition of
   `choi (Ψ ∘ Φ)`.
-/


open OMA.S_ppt_squared_dim4
open OMA.R_ppt_squared_dim4_R1
open scoped ComplexOrder Matrix

private lemma posSemidef_exists_conjTranspose_mul_self {X : M4} (hX : X.PosSemidef) :
    ∃ R : M4, X = Rᴴ * R := by
  let hH := hX.isHermitian
  let U : M4 := (hH.eigenvectorUnitary : M4)
  let D : M4 := Matrix.diagonal fun i : Fin 4 => (Real.sqrt (hH.eigenvalues i) : ℂ)
  refine ⟨D * Uᴴ, ?_⟩
  have hD : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji]
  have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) = hH.eigenvalues i :=
        Real.mul_self_sqrt (hX.eigenvalues_nonneg i)
      exact_mod_cast hsq
    · simp [hij]
  calc
    X = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
          simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    _ = U * (D * D) * Uᴴ := by rw [hDD]; rfl
    _ = (U * Dᴴ) * (D * Uᴴ) := by rw [hD]; simp only [Matrix.mul_assoc]
    _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma cp_apply_posSemidef {Θ : M4 →ₗ[ℂ] M4} (hΘ : (choi Θ).PosSemidef)
    {X : M4} (hX : X.PosSemidef) : (Θ X).PosSemidef := by
  have hΘX : ∀ j l : Fin 4, Θ X j l = ∑ a : Fin 4, ∑ b : Fin 4, X a b * choi Θ (a, j) (b, l) := by
    intro j l
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choi]
  have hHerm : (Θ X).IsHermitian := by
    ext j l
    simp only [Matrix.conjTranspose_apply, hΘX]
    simp only [star_sum, star_mul', mul_comm (star (choi Θ _ _))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hXab : star (X b a) = X a b := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.1 a) b
    have hCab : star (choi Θ (b, l) (a, j)) = choi Θ (a, j) (b, l) := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hΘ.1 (a, j)) (b, l)
    rw [hXab, hCab]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm ?_
  intro y
  obtain ⟨R, hR⟩ := posSemidef_exists_conjTranspose_mul_self hX
  have hXentry : ∀ a b : Fin 4, X a b = ∑ m : Fin 4, star (R m a) * R m b := by
    intro a b
    rw [hR]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hquad : star y ⬝ᵥ (Θ X).mulVec y =
      ∑ m : Fin 4,
        let z : Fin 4 × Fin 4 → ℂ := fun p => R m p.1 * y p.2
        star z ⬝ᵥ (choi Θ).mulVec z := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hΘX, hXentry]
    calc
      ∑ j : Fin 4, star (y j) * ∑ l : Fin 4,
          (∑ a : Fin 4, ∑ b : Fin 4, (∑ m : Fin 4, star (R m a) * R m b) * choi Θ (a, j) (b, l)) * y l
          = ∑ m : Fin 4, ∑ a : Fin 4, ∑ j : Fin 4, ∑ b : Fin 4, ∑ l : Fin 4,
              star (R m a * y j) * (choi Θ (a, j) (b, l) * (R m b * y l)) := by
            trans (∑ j : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ m : Fin 4,
              star (R m a * y j) * (choi Θ (a, j) (b, l) * (R m b * y l)))
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
              rw [star_mul']; ring
            · have sw1 : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ,
                (∑ j, ∑ l, ∑ a, ∑ b, ∑ m, f j l a b m) = ∑ m, ∑ a, ∑ j, ∑ b, ∑ l, f j l a b m := by
                intro f
                calc (∑ j, ∑ l, ∑ a, ∑ b, ∑ m, f j l a b m)
                  _ = ∑ j, ∑ l, ∑ a, ∑ m, ∑ b, f j l a b m := by refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ j, ∑ l, ∑ m, ∑ a, ∑ b, f j l a b m := by refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ j, ∑ m, ∑ l, ∑ a, ∑ b, f j l a b m := by refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ m, ∑ j, ∑ l, ∑ a, ∑ b, f j l a b m := Finset.sum_comm
                  _ = ∑ m, ∑ j, ∑ a, ∑ l, ∑ b, f j l a b m := by refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ m, ∑ a, ∑ j, ∑ l, ∑ b, f j l a b m := by refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ m, ∑ a, ∑ j, ∑ b, ∑ l, f j l a b m := by refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              exact sw1 _
      _ = ∑ m : Fin 4,
            let z : Fin 4 × Fin 4 → ℂ := fun p => R m p.1 * y p.2
            ∑ p : Fin 4 × Fin 4, star (z p) * ∑ q : Fin 4 × Fin 4, choi Θ p q * z q := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [hquad]
  exact Finset.sum_nonneg fun m _ => hΘ.dotProduct_mulVec_nonneg (fun p => R m p.1 * y p.2)

private lemma cp_contract_posSemidef {Φ : M4 →ₗ[ℂ] M4} (hΦ : (choi Φ).PosSemidef)
    {C : M4} (hC : C.PosSemidef) :
    (Matrix.of fun i k : Fin 4 => ∑ a : Fin 4, ∑ b : Fin 4, choi Φ (i, a) (k, b) * C a b).PosSemidef := by
  let M : M4 := Matrix.of fun i k : Fin 4 =>
    ∑ a : Fin 4, ∑ b : Fin 4, choi Φ (i, a) (k, b) * C a b
  have hHerm : M.IsHermitian := by
    ext i k
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply]
    simp only [star_sum, star_mul', mul_comm (star (C _ _))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hCab : star (C b a) = C a b := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hC.1 a) b
    have hPab : star (choi Φ (k, b) (i, a)) = choi Φ (i, a) (k, b) := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hΦ.1 (i, a)) (k, b)
    rw [hCab, hPab]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm ?_
  intro y
  obtain ⟨R, hR⟩ := posSemidef_exists_conjTranspose_mul_self hC
  have hCentry : ∀ a b : Fin 4, C a b = ∑ m : Fin 4, star (R m a) * R m b := by
    intro a b
    rw [hR]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hquad : star y ⬝ᵥ M.mulVec y =
      ∑ m : Fin 4,
        let z : Fin 4 × Fin 4 → ℂ := fun p => y p.1 * R m p.2
        star z ⬝ᵥ (choi Φ).mulVec z := by
    simp only [M, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, hCentry]
    calc
      ∑ i : Fin 4, star (y i) * ∑ k : Fin 4,
          (∑ a : Fin 4, ∑ b : Fin 4, choi Φ (i, a) (k, b) * ∑ m : Fin 4, star (R m a) * R m b) * y k
          = ∑ m : Fin 4, ∑ i : Fin 4, ∑ a : Fin 4, ∑ k : Fin 4, ∑ b : Fin 4,
              star (y i * R m a) * (choi Φ (i, a) (k, b) * (y k * R m b)) := by
            trans (∑ i : Fin 4, ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ m : Fin 4,
              star (y i * R m a) * (choi Φ (i, a) (k, b) * (y k * R m b)))
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
              rw [star_mul']; ring
            · have sw2 : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ,
                (∑ i, ∑ k, ∑ a, ∑ b, ∑ m, f i k a b m) = ∑ m, ∑ i, ∑ a, ∑ k, ∑ b, f i k a b m := by
                intro f
                calc (∑ i, ∑ k, ∑ a, ∑ b, ∑ m, f i k a b m)
                  _ = ∑ i, ∑ k, ∑ a, ∑ m, ∑ b, f i k a b m := by refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ i, ∑ k, ∑ m, ∑ a, ∑ b, f i k a b m := by refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ i, ∑ m, ∑ k, ∑ a, ∑ b, f i k a b m := by refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ m, ∑ i, ∑ k, ∑ a, ∑ b, f i k a b m := Finset.sum_comm
                  _ = ∑ m, ∑ i, ∑ a, ∑ k, ∑ b, f i k a b m := by refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              exact sw2 _
      _ = ∑ m : Fin 4,
            let z : Fin 4 × Fin 4 → ℂ := fun p => y p.1 * R m p.2
            ∑ p : Fin 4 × Fin 4, star (z p) * ∑ q : Fin 4 × Fin 4, choi Φ p q * z q := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [hquad]
  exact Finset.sum_nonneg fun m _ => hΦ.dotProduct_mulVec_nonneg (fun p => y p.1 * R m p.2)

theorem OMA.solution : OMA.R_ppt_squared_dim4_R1.H1 := by
  intro Φ Ψ hΦ hΨ heb
  rcases heb with ⟨r, A, B, hAB, hsep⟩ | ⟨r, C, D, hCD, hsep⟩
  · refine ⟨r, A, fun t => Ψ (B t), fun t => ⟨(hAB t).1, cp_apply_posSemidef hΨ.1 (hAB t).2⟩, ?_⟩
    intro i j k l
    rw [choi_comp_apply]
    simp_rw [hsep, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hΨB : Ψ (B t) j l = ∑ a : Fin 4, ∑ b : Fin 4, B t a b * choi Ψ (a, j) (b, l) := by
      conv_lhs => rw [matrix_eq_sum_single (B t)]
      simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choi]
    rw [hΨB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  · refine ⟨r,
      fun t => Matrix.of fun i k => ∑ a : Fin 4, ∑ b : Fin 4, choi Φ (i, a) (k, b) * C t a b,
      D,
      fun t => ⟨cp_contract_posSemidef hΦ.1 (hCD t).1, (hCD t).2⟩, ?_⟩
    intro i j k l
    rw [choi_comp_apply]
    simp_rw [hsep, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => by ring


