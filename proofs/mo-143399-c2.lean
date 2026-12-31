import OMAStatements.S_mo_143399_c2
import Mathlib

namespace OMA.QA
open OMA.S_mo_143399_c2


variable {K : Type} [Field K] (a b : K)


lemma q_ext {x y : (QuaternionAlgebra K a 0 b)} (h1 : x.re = y.re) (h2 : x.imI = y.imI) (h3 : x.imJ = y.imJ) (h4 : x.imK = y.imK) : x = y :=
  QuaternionAlgebra.ext h1 h2 h3 h4

lemma sigma_eq (ha : a ≠ 0) (x : (QuaternionAlgebra K a 0 b)) : sigma a b x = ⟨x.re, -x.imI, x.imJ, x.imK⟩ := by
  refine q_ext a b ?_ ?_ ?_ ?_ <;>
    simp [sigma, qi, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    field_simp <;> ring

lemma star_eq (x : (QuaternionAlgebra K a 0 b)) : star x = ⟨x.re, -x.imI, -x.imJ, -x.imK⟩ := by
  refine q_ext a b ?_ ?_ ?_ ?_ <;> simp

lemma qi_mul_qi : qi a b * qi a b = (⟨a, 0, 0, 0⟩ : (QuaternionAlgebra K a 0 b)) := by
  refine q_ext a b ?_ ?_ ?_ ?_ <;> simp [qi]

lemma sigma_qi_mul (ha : a ≠ 0) (c : (QuaternionAlgebra K a 0 b)) : sigma a b c * qi a b = qi a b * star c := by
  rw [sigma_eq a b ha, star_eq]
  refine q_ext a b ?_ ?_ ?_ ?_ <;> simp [qi] <;> ring

lemma sigma_qi_mul' (ha : a ≠ 0) (c : (QuaternionAlgebra K a 0 b)) : sigma a b (qi a b * c) = - (qi a b * star c) := by
  rw [sigma_eq a b ha, star_eq]
  refine q_ext a b ?_ ?_ ?_ ?_ <;> simp [qi] <;> ring

lemma qi_cancel (ha : a ≠ 0) {c d : (QuaternionAlgebra K a 0 b)} (h : qi a b * c = qi a b * d) : c = d := by
  have := congrArg (fun z => (⟨a⁻¹, 0, 0, 0⟩ : (QuaternionAlgebra K a 0 b)) * (qi a b * z)) h
  simp only [← mul_assoc] at this
  have e : (⟨a⁻¹, 0, 0, 0⟩ : (QuaternionAlgebra K a 0 b)) * qi a b * qi a b = 1 := by
    rw [mul_assoc, qi_mul_qi]; refine q_ext a b ?_ ?_ ?_ ?_ <;> simp [ha]
  rwa [e, one_mul, one_mul] at this

/-- The matrix of a quaternion. -/
def mat (t α : K) (x : (QuaternionAlgebra K a 0 b)) : Matrix (Fin 2) (Fin 2) K :=
  !![x.re + α * x.imJ + a * t * x.imK, a * x.imI - a * t * x.imJ - a * α * x.imK;
     x.imI + t * x.imJ + α * x.imK, x.re - α * x.imJ - a * t * x.imK]

variable (t α : K)

noncomputable def basisQ (h : α ^ 2 = a * t ^ 2 + b) : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b where
  i := !![0, a; 1, 0]
  j := !![α, -(a * t); t, -α]
  k := !![a * t, -(a * α); α, -(a * t)]
  i_mul_i := by ext i j; fin_cases i <;> fin_cases j <;> simp
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination h
  i_mul_j := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma liftHom_eq (h : α ^ 2 = a * t ^ 2 + b) (x : (QuaternionAlgebra K a 0 b)) : (basisQ a b t α h).liftHom x = mat a b t α x := by
  show (basisQ a b t α h).lift x = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [QuaternionAlgebra.Basis.lift, basisQ, mat, Matrix.one_apply, Algebra.algebraMap_eq_smul_one] <;> ring

lemma mat_inj (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : α ^ 2 = a * t ^ 2 + b) (x : (QuaternionAlgebra K a 0 b)) (hx : mat a b t α x = 0) : x = 0 := by
  have e00 := congrFun (congrFun hx 0) 0
  have e01 := congrFun (congrFun hx 0) 1
  have e10 := congrFun (congrFun hx 1) 0
  have e11 := congrFun (congrFun hx 1) 1
  simp [mat] at e00 e01 e10 e11
  have h0 : x.re = 0 := by
    have : 2 * x.re = 0 := by linear_combination e00 + e11
    exact (mul_eq_zero.mp this).resolve_left h2
  have e01' : x.imI - t * x.imJ - α * x.imK = 0 := by
    have : a * (x.imI - t * x.imJ - α * x.imK) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp this).resolve_left ha
  have h1 : x.imI = 0 := by
    have : 2 * x.imI = 0 := by linear_combination e01' + e10
    exact (mul_eq_zero.mp this).resolve_left h2
  have f1 : α * x.imJ + a * t * x.imK = 0 := by linear_combination e00 - h0
  have f2 : t * x.imJ + α * x.imK = 0 := by linear_combination e10 - h1
  have hJ : b * x.imJ = 0 := by linear_combination α * f1 - a * t * f2 - x.imJ * h
  have hK : b * x.imK = 0 := by linear_combination α * f2 - t * f1 - x.imK * h
  refine q_ext a b ?_ ?_ ?_ ?_
  · simpa using h0
  · simpa using h1
  · simpa using (mul_eq_zero.mp hJ).resolve_left hb
  · simpa using (mul_eq_zero.mp hK).resolve_left hb

noncomputable def phi (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : α ^ 2 = a * t ^ 2 + b) :
    (QuaternionAlgebra K a 0 b) ≃ₐ[K] Matrix (Fin 2) (Fin 2) K := by
  refine AlgEquiv.ofBijective (basisQ a b t α h).liftHom ?_
  have inj : Function.Injective (basisQ a b t α h).liftHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx; rw [liftHom_eq] at hx; exact mat_inj a b t α h2 ha hb h x hx
  refine ⟨inj, ?_⟩
  have := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (basisQ a b t α h).liftHom.toLinearMap)
    (by rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]; simp)
  exact this.mp inj

lemma phi_apply (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : α ^ 2 = a * t ^ 2 + b) (x : (QuaternionAlgebra K a 0 b)) :
    phi a b t α h2 ha hb h x = mat a b t α x := liftHom_eq a b t α h x

theorem part1 (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : α ^ 2 = a * t ^ 2 + b) :
    ∃ φ : (QuaternionAlgebra K a 0 b) ≃ₐ[K] Matrix (Fin 2) (Fin 2) K,
        φ (qi a b) = !![0, a; 1, 0] ∧ φ ⟨0, 0, 1, 0⟩ = !![α, -(a * t); t, -α] ∧
        (∀ x, φ (star x) = (φ x).adjugate) ∧
        ∀ x, φ (sigma a b x) = !![-a, 0; 0, 1] * (φ x).transpose * (!![-a, 0; 0, 1])⁻¹ := by
  have ginv : (!![-a, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K)⁻¹ = !![-a⁻¹, 0; 0, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha]
  refine ⟨phi a b t α h2 ha hb h, ?_, ?_, fun x => ?_, fun x => ?_⟩
  · rw [phi_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp [mat, qi]
  · rw [phi_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp [mat]
  · rw [phi_apply, phi_apply, Matrix.adjugate_fin_two, star_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat] <;> ring
  · rw [phi_apply, phi_apply, ginv, sigma_eq a b ha]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp <;> ring

theorem part1b (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) :
    ¬ ∃ ψ : (QuaternionAlgebra K a 0 b) ≃ₐ[K] Matrix (Fin 2) (Fin 2) K, ∀ x, ψ (sigma a b x) = (ψ x).adjugate := by
  rintro ⟨ψ, hψ⟩
  set j : (QuaternionAlgebra K a 0 b) := ⟨0, 0, 1, 0⟩
  have hs : sigma a b j = j := by
    rw [sigma_eq a b ha]; refine q_ext a b ?_ ?_ ?_ ?_ <;> simp [j]
  have h1 := hψ j
  rw [hs] at h1
  set M := ψ j
  have m01 : M 0 1 = 0 := by
    have := congrFun (congrFun h1 0) 1
    rw [Matrix.adjugate_fin_two] at this
    have : 2 * M 0 1 = 0 := by simp at this; linear_combination this
    exact (mul_eq_zero.mp this).resolve_left h2
  have m10 : M 1 0 = 0 := by
    have := congrFun (congrFun h1 1) 0
    rw [Matrix.adjugate_fin_two] at this
    have : 2 * M 1 0 = 0 := by simp at this; linear_combination this
    exact (mul_eq_zero.mp this).resolve_left h2
  have m11 : M 1 1 = M 0 0 := by
    have := congrFun (congrFun h1 0) 0
    rw [Matrix.adjugate_fin_two] at this
    simpa using this.symm
  have hM : M = algebraMap K _ (M 0 0) := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [m01, m10, m11, Matrix.algebraMap_eq_diagonal, Matrix.diagonal]
  have : j = algebraMap K (QuaternionAlgebra K a 0 b) (M 0 0) := ψ.injective (by rw [AlgEquiv.commutes]; exact hM)
  have := congrArg QuaternionAlgebra.imJ this
  simp [j] at this


theorem part2 (ha : a ≠ 0) (V : Type) [AddCommGroup V] [Module (QuaternionAlgebra K a 0 b)ᵐᵒᵖ V] (h : V → V → (QuaternionAlgebra K a 0 b)) :
    (IsSkewHermitian star h ↔ IsHermitian (sigma a b) (fun x y => qi a b * h x y)) ∧
    (IsHermitian (sigma a b) h → ∃ h', IsSkewHermitian star h' ∧ h = fun x y => qi a b * h' x y) := by
  have key : ∀ h : V → V → (QuaternionAlgebra K a 0 b), IsSkewHermitian star h ↔ IsHermitian (sigma a b) (fun x y => qi a b * h x y) := by
    intro h
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      refine ⟨⟨fun x x' y => ?_, fun x y y' => ?_, fun x y c => ?_, fun x y c => ?_⟩, fun x y => ?_⟩
      · simp only [h1, mul_add]
      · simp only [h2, mul_add]
      · simp only [h3]; rw [← mul_assoc, ← sigma_qi_mul a b ha, mul_assoc]
      · simp only [h4, mul_assoc]
      · show qi a b * h y x = sigma a b (qi a b * h x y)
        rw [h5, mul_neg, sigma_qi_mul' a b ha]
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      beta_reduce at h1 h2 h3 h4 h5
      refine ⟨⟨fun x x' y => qi_cancel a b ha ?_, fun x y y' => qi_cancel a b ha ?_, fun x y c => qi_cancel a b ha ?_,
        fun x y c => qi_cancel a b ha ?_⟩, fun x y => qi_cancel a b ha ?_⟩
      · rw [h1, mul_add]
      · rw [h2, mul_add]
      · rw [h3, ← mul_assoc, sigma_qi_mul a b ha, mul_assoc]
      · rw [h4, mul_assoc]
      · rw [h5, sigma_qi_mul' a b ha, mul_neg]
  refine ⟨key h, fun hh => ⟨fun x y => (⟨a⁻¹, 0, 0, 0⟩ : (QuaternionAlgebra K a 0 b)) * qi a b * h x y, ?_, ?_⟩⟩
  · have e : (fun x y => qi a b * ((⟨a⁻¹, 0, 0, 0⟩ : (QuaternionAlgebra K a 0 b)) * qi a b * h x y)) = h := by
      funext x y
      rw [← mul_assoc, ← mul_assoc]
      have : qi a b * (⟨a⁻¹, 0, 0, 0⟩ : (QuaternionAlgebra K a 0 b)) * qi a b = 1 := by
        refine q_ext a b ?_ ?_ ?_ ?_ <;> simp [qi, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
          QuaternionAlgebra.imK_mul, ha]
      rw [this, one_mul]
    rw [key, e]; exact hh
  · funext x y
    rw [← mul_assoc, ← mul_assoc]
    have : qi a b * (⟨a⁻¹, 0, 0, 0⟩ : (QuaternionAlgebra K a 0 b)) * qi a b = 1 := by
      refine q_ext a b ?_ ?_ ?_ ?_ <;> simp [qi, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul, ha]
    rw [this, one_mul]

theorem part2b (ha : a ≠ 0) :
    IsSkewHermitian star (diagForm star ![qi a b, (⟨0, 0, 1, 0⟩ : (QuaternionAlgebra K a 0 b)), ⟨0, 0, 0, 1⟩]) ∧
      ∀ x y, qi a b * diagForm star ![qi a b, (⟨0, 0, 1, 0⟩ : (QuaternionAlgebra K a 0 b)), ⟨0, 0, 0, 1⟩] x y =
        diagForm (sigma a b) ![⟨a, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, a, 0⟩] x y := by
  set d : Fin 3 → (QuaternionAlgebra K a 0 b) := ![qi a b, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have hd : ∀ m, star (d m) = -d m := by
    intro m; rw [star_eq]; fin_cases m <;> refine q_ext a b ?_ ?_ ?_ ?_ <;> simp [d, qi]
  have hd' : ∀ m, qi a b * d m = (![⟨a, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, a, 0⟩] : Fin 3 → (QuaternionAlgebra K a 0 b)) m := by
    intro m; fin_cases m <;> refine q_ext a b ?_ ?_ ?_ ?_ <;>
      simp [d, qi, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  refine ⟨⟨⟨fun x x' y => ?_, fun x y y' => ?_, fun x y c => ?_, fun x y c => ?_⟩, fun x y => ?_⟩, fun x y => ?_⟩
  · simp only [diagForm, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
  · simp only [diagForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · simp only [diagForm, Pi.smul_apply, op_smul_eq_mul, star_mul, Finset.mul_sum, mul_assoc]
  · simp only [diagForm, Pi.smul_apply, op_smul_eq_mul, Finset.sum_mul, mul_assoc]
  · simp only [diagForm, star_sum, star_mul, star_star, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hd]; noncomm_ring
  · simp only [diagForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hd' m, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← sigma_qi_mul a b ha, mul_assoc (sigma a b (x m))]

theorem all_parts :
    -- question 1, the splitting with both involutions, where (a, b) splits over K
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ a b t α : K, a ≠ 0 → b ≠ 0 → α ^ 2 = a * t ^ 2 + b →
      ∃ φ : QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K,
        φ (qi a b) = !![0, a; 1, 0] ∧ φ ⟨0, 0, 1, 0⟩ = !![α, -(a * t); t, -α] ∧
        (∀ x, φ (star x) = (φ x).adjugate) ∧
        ∀ x, φ (sigma a b x) = !![-a, 0; 0, 1] * (φ x).transpose * (!![-a, 0; 0, 1])⁻¹) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ a b : K, a ≠ 0 → b ≠ 0 →
      -- sigma does not correspond to the canonical involution
      (¬ ∃ ψ : QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K, ∀ x, ψ (sigma a b x) = (ψ x).adjugate) ∧
      -- question 2, skew-hermitian forms for tau and hermitian forms for sigma, over every such field
      (∀ (V : Type) [AddCommGroup V] [Module (QuaternionAlgebra K a 0 b)ᵐᵒᵖ V] (h : V → V → QuaternionAlgebra K a 0 b),
        (IsSkewHermitian star h ↔ IsHermitian (sigma a b) (fun x y => qi a b * h x y)) ∧
        (IsHermitian (sigma a b) h → ∃ h', IsSkewHermitian star h' ∧ h = fun x y => qi a b * h' x y)) ∧
      -- the example of the question
      (IsSkewHermitian star (diagForm star ![qi a b, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]) ∧
        ∀ x y, qi a b * diagForm star ![qi a b, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] x y =
          diagForm (sigma a b) ![⟨a, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, a, 0⟩] x y)) :=
  ⟨fun K _ h2 a b t α ha hb h => part1 a b t α h2 ha hb h,
   fun K _ h2 a b ha _ => ⟨part1b a b h2 ha, fun V _ _ hf => part2 a b ha V hf, part2b a b ha⟩⟩

end OMA.QA


theorem OMA.solution : type_of% @OMA.S_mo_143399_c2.main :=
  OMA.QA.all_parts
