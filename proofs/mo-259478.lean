-- Upstream: statements/mo-259478.lean (declaration main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_259478
import Mathlib

open OMA.S_mo_259478
open scoped Matrix
open Matrix (transpose_transpose mul_apply one_apply trace diag)

open Matrix renaming mul_assoc → mA, fromBlocks → fbM, fromBlocks_multiply → fbP, fromBlocks_transpose → fbT, transpose_mul → trM, fromBlocks_neg → fbN, fromBlocks_diagonal → fbD, diagonal → diM, one_apply → oM
open Fintype renaming sum_sum_type → sT
open Sum renaming inl → sgL, inr → sgR

namespace SB259478

variable {n : ℕ} {K : Type} [CommRing K]

lemma JJ : J n K * J n K = -1 := by
  simp [J, fbP]
  rw [← Matrix.fromBlocks_one, fbN]; simp

lemma JT : (J n K).transpose = -J n K := by
  simp [J, fbT, fbN]

lemma p1 (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (h : IsHamiltonian H) : H.trace = 0 := by
  have e : ∀ i, H (sgR i) (sgR i) + H (sgL i) (sgL i) = 0 := by
    intro i
    have := congrFun (congrFun h (sgL i)) (sgR i)
    simpa [J, mul_apply, sT, oM, add_comm] using this
  simp only [trace, diag, sT]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero λ i _ ↦ by rw [add_comm]; exact e i

lemma symp_inv (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (hR : IsSymplectic R) :
    (-(J n K) * Rᵀ * J n K) * R = 1 := by
  unfold IsSymplectic at hR
  simp only [neg_mul, mA]
  rw [← mA Rᵀ, hR, JJ, neg_neg]

lemma symp_conj (M R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    (-(J n K) * Rᵀ * J n K) * (J n K * M) * R = J n K * (Rᵀ * M * R) := by
  have : (-(J n K) * Rᵀ * J n K) * (J n K * M) * R
      = -(J n K) * Rᵀ * (J n K * J n K) * M * R := by simp only [mA]
  rw [this, JJ]; simp [mA]

end SB259478

open SB259478

theorem OMA.solution : type_of% @OMA.S_mo_259478.main := by
  refine ⟨λ n K _ H h ↦ p1 H h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n K _ M P Pinv hM hPP hPP' hH
    apply hM
    have := p1 _ hH
    rwa [Matrix.trace_mul_cycle, hPP, Matrix.one_mul] at this
  · intro n K _ A B D hA hD
    have hMs : (fbM A B Bᵀ D).transpose = fbM A B Bᵀ D := by
      rw [fbT, hA, hD, transpose_transpose]
    refine ⟨?_, ?_, ?_⟩
    · show J n K * (J n K * _) + (J n K * _).transpose * J n K = 0
      rw [← mA, JJ, trM, JT, hMs, mA, neg_mul (J n K), JJ]
      simp
    · intro R hR
      exact ⟨symp_inv R hR, (symp_conj _ R).symm⟩
    · intro u v lam mu hu hv
      set M := fbM A B Bᵀ D with hMdef
      have hK : (J n K * M).transpose * J n K = M := by
        rw [trM, JT, hMs, mA, neg_mul (J n K), JJ, neg_neg, Matrix.mul_one]
      have h1 : lam * (u ⬝ᵥ (J n K *ᵥ v)) = u ⬝ᵥ (M *ᵥ v) := by
        rw [← smul_eq_mul, ← smul_dotProduct, ← hu, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hK]
      have h2 : mu * (u ⬝ᵥ (J n K *ᵥ v)) = -(u ⬝ᵥ (M *ᵥ v)) := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec,
          ← mA, JJ, neg_mul, Matrix.one_mul, Matrix.neg_mulVec, dotProduct_neg]
      linear_combination h1 + h2
  · intro n K _ M R lam s hR hs hD U
    have hU : IsSymplectic U := by
      unfold IsSymplectic
      simp [U, J, fbT, fbP]
      constructor <;> ext i j <;> simp [oM] <;> split_ifs <;> first | simp | linear_combination hs | linear_combination -hs
    have key : Rᵀ * M * R = fbM 0 (diM lam) (diM lam) 0 := by
      rw [symp_conj] at hD
      have : Rᵀ * M * R = -(J n K * (J n K * (Rᵀ * M * R))) := by
        rw [← mA, JJ]; simp
      rw [this, hD]
      simp [J, fbP, -fbD]
      rw [fbN]; congr 1 <;> ext i j <;> simp [Matrix.diagonal_apply] <;> split_ifs <;> simp
    have e (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
        (R * U).transpose * P * (R * U) = Uᵀ * (Rᵀ * P * R) * U := by
      simp only [trM, mA]
    constructor
    · unfold IsSymplectic at hR hU ⊢
      rw [e, hR, hU]
    · rw [e, key]
      simp [U, fbT, fbP, -fbD]
      refine ⟨?_, ?_⟩ <;> ext i j <;> simp [Matrix.diagonal_apply] <;> split_ifs <;> first | simp | linear_combination (lam i) * hs | linear_combination -(lam i) * hs
  · intro n K _ L Linv Q s sInv hL hL' hQ hs hQJ R
    let T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
      fbM (diM s) 0 0 (diM s)
    have hS : Tᵀ = T := by simp [T, fbT]
    constructor
    · unfold IsSymplectic
      have e : Rᵀ * J n K * R = Tᵀ * (Qᵀ * (Linv.transpose * J n K * Linv) * Q) * T := by
        simp only [R, T, trM, mA]
      rw [e, hQJ, hS]
      simp [T, J, fbP, -fbD]
      constructor
      · funext i; simp; linear_combination (s i * sInv i + 1) * hs i
      · ext i j
        by_cases h : i = j
        · subst h; simp; first | linear_combination (s i * sInv i + 1) * hs i | linear_combination -(s i * sInv i + 1) * hs i
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    · have e : Rᵀ * (Lᵀ * L) * R =
          Tᵀ * (Qᵀ * ((L * Linv).transpose * (L * Linv)) * Q) * T := by
        simp only [R, T, trM, mA]
      rw [e, hL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hQ, Matrix.mul_one, hS]
      simp [T, fbP]
  · intro n K _ A Ainv B D hA hAA hAA' hS
    have hAi : Ainv.transpose = Ainv := by
      calc Ainv.transpose = Ainv.transpose * Aᵀ * Ainv := by
            rw [hA, mA, hAA, Matrix.mul_one]
        _ = Ainv := by rw [← trM, hAA, Matrix.transpose_one, Matrix.one_mul]
    refine ⟨fbM 1 (-(Ainv * B)) 0 1, ?_, A, D - Bᵀ * (Ainv * B), ?_⟩
    · unfold IsSymplectic
      simp [J, fbT, fbP, hS]
    · have hAB : A * (Ainv * B) = B := by rw [← mA, hAA, Matrix.one_mul]
      simp [fbT, fbP, hAi, mA, hAA', hAB, -fbD]
      try abel
  · intro K _ _ _
    have hJM : J 2 K * counterexampleM K = fbM (counterexampleB K).transpose 0 0 (-counterexampleB K) := by
      simp [J, counterexampleM, fbP]
    have hB4 : counterexampleB K ^ 4 = (-4 : K) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pow_succ, counterexampleB, mul_apply, Fin.sum_univ_two, oM] <;> norm_num
    have hBT4 : (counterexampleB K).transpose ^ 4 = (-4 : K) • 1 := by
      rw [← Matrix.transpose_pow, hB4]; simp
    have hJM4 : (J 2 K * counterexampleM K) ^ 4 = (-4 : K) • 1 := by
      rw [hJM, Matrix.fromBlocks_diagonal_pow, hBT4, neg_pow, hB4]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]; simp <;> norm_num
    refine ⟨?_, hJM4, ?_, ?_⟩
    · simp [counterexampleM, fbT]
    · rintro ⟨R, a, d, hR, hRD⟩
      have hRinv := symp_inv R hR
      set Ri := -(J 2 K) * Rᵀ * J 2 K with hRi
      have hRinv' : R * Ri = 1 := mul_eq_one_comm.mp hRinv
      have hc := symp_conj (counterexampleM K) R
      rw [← hRi, hRD] at hc
      have h4 : (Ri * (J 2 K * counterexampleM K) * R) ^ 4 =
          Ri * (J 2 K * counterexampleM K) ^ 4 * R :=
        Units.conj_pow ⟨Ri, R, hRinv, hRinv'⟩ _ 4
      rw [hc, hJM4] at h4
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRinv] at h4
      have e := congrFun (congrFun h4 (sgL 0)) (sgL 0)
      simp [pow_succ, J, fbP, -fbD, oM] at e
      nlinarith [sq_nonneg (a 0 * d 0), sq_nonneg (a 0), sq_nonneg (d 0)]
    · refine ⟨fbM 1 (diM ![-1/2, 1/2]) (diM ![1, -1]) (diM ![1/2, 1/2]), ?_,
        Matrix.of ![![2, -2], ![-2, -2]], Matrix.of ![![-1/2, -1/2], ![-1/2, 1/2]], ?_⟩
      all_goals
        try unfold IsSymplectic
        ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [J, counterexampleM, counterexampleB, mul_apply, sT,
            Fin.sum_univ_two, oM, Matrix.diagonal_apply] <;> norm_num
  · intro K _ _ _ _ M hM
    have L7 : ∀ p q r t : K, p * t - q * r = 1 →
        p * (M (sgL 0) (sgL 0) * q + M (sgL 0) (sgR 0) * t)
          + r * (M (sgL 0) (sgR 0) * q + M (sgR 0) (sgR 0) * t) = 0 → IsSympDiag M := by
      intro p q r t hdet hoff
      have hb : M (sgR 0) (sgL 0) = M (sgL 0) (sgR 0) := by
        have := congrFun (congrFun hM (sgL 0)) (sgR 0)
        simpa using this
      set R : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
        fbM (Matrix.of ![![p]]) (Matrix.of ![![q]]) (Matrix.of ![![r]]) (Matrix.of ![![t]]) with hR
      refine ⟨R, λ _ ↦ (Rᵀ * M * R) (sgL 0) (sgL 0),
        λ _ ↦ (Rᵀ * M * R) (sgR 0) (sgR 0), ?_, ?_⟩
      · unfold IsSymplectic
        ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [R, J, mul_apply, sT] <;> first | ring1 | linear_combination hdet | linear_combination -hdet | linear_combination 2 * hdet | linear_combination -2 * hdet
      · have h12 : (Rᵀ * M * R) (sgL 0) (sgR 0) = 0 := by
          simp [R, mul_apply, sT, hb]
          first | linear_combination hoff | linear_combination -hoff
        have h21 : (Rᵀ * M * R) (sgR 0) (sgL 0) = 0 := by
          simp [R, mul_apply, sT, hb]
          first | linear_combination hoff | linear_combination -hoff
        ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
        · simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]; rfl
        · simpa using h12
        · simpa using h21
        · simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq]; rfl
    by_cases ha : M (sgL 0) (sgL 0) = 0
    · by_cases hd : M (sgR 0) (sgR 0) = 0
      · exact L7 1 (-1/2) 1 (1/2) (by ring) (by rw [ha, hd]; ring)
      · exact L7 1 0 (-(M (sgL 0) (sgR 0)) / M (sgR 0) (sgR 0)) 1 (by ring)
          (by rw [ha]; field_simp; ring)
    · exact L7 1 (-(M (sgL 0) (sgR 0)) / M (sgL 0) (sgL 0)) 0 1 (by ring)
        (by field_simp; ring)
