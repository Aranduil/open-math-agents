import OMAReductions.R_mse_1088563_R3

/-!
改编自 OpenAI, openai/math (Apache-2.0), MixedTate/Four.lean
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MixedTate/Four.lean
这里只需要有理系数的齐次情形，直接对线性组合求值即可。
-/

open MvPolynomial

/-- 在代数无关族的有理线性张成空间上，线性映射保留齐次二次等式。
    将各项写成一次多项式，再把原来的自变量换成它们的像。 -/
private lemma map_rectangle {ι : Type} {v : ι → ℂ} (h : AlgebraicIndependent ℚ v)
    {a b c d : ℂ} (ha : a ∈ Submodule.span ℚ (Set.range v))
    (hb : b ∈ Submodule.span ℚ (Set.range v))
    (hc : c ∈ Submodule.span ℚ (Set.range v))
    (hd : d ∈ Submodule.span ℚ (Set.range v))
    (he : a * d = b * c) (f : ℂ →ₗ[ℚ] ℂ) : f a * f d = f b * f c := by
  have lift {x : ℂ} (hx : x ∈ Submodule.span ℚ (Set.range v)) :
      ∃ P : MvPolynomial ι ℚ, aeval v P = x ∧ aeval (f ∘ v) P = f x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨X i, aeval_X _ _, aeval_X _ _⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P,hP,kP⟩ := hx
      obtain ⟨Q,hQ,kQ⟩ := hy
      exact ⟨P + Q, by rw [map_add, hP, hQ], by rw [map_add, kP, kQ, map_add]⟩
    | smul r x _ hx =>
      obtain ⟨P,hP,kP⟩ := hx
      exact ⟨r • P, by rw [map_smul, hP], by rw [map_smul, kP, map_smul]⟩
  obtain ⟨A,hA,kA⟩ := lift ha
  obtain ⟨B,hB,kB⟩ := lift hb
  obtain ⟨C,hC,kC⟩ := lift hc
  obtain ⟨D,hD,kD⟩ := lift hd
  have e : A * D = B * C := h (by rw [map_mul, map_mul, hA, hB, hC, hD]; exact he)
  rw [← kA, ← kB, ← kC, ← kD, ← map_mul, e, map_mul]

/-- 取代数数的复对数所张成空间的一组基，投影消去矩阵的右下角。
    行列式仍为零，因而两个非对角项之一也在投影的核中。 -/
private theorem four_of_logs (logs : OAIT.Exponential.LogAI.{0}) :
    ∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
      ∃ i j, Transcendental ℚ (Complex.exp (x i * y j)) := by
  intro x y hx hy
  let L := {z : ℂ | Complex.exp z ∈ algebraicClosure ℚ ℂ}
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent ℚ L
  have ai := (logs _ _ (fun i => hb i.2) hi).restrictScalars
    (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  by_contra! hall
  have hz (i j : Fin 2) : x i * y j ∈ Submodule.span ℚ (Set.range ((↑) : b → ℂ)) := by
    rw [Subtype.range_coe_subtype]
    change x i * y j ∈ Submodule.span ℚ b
    rw [hs]
    exact Submodule.subset_span (show x i * y j ∈ L from mem_algebraicClosure_iff.mpr
      (not_not.mp (hall i j)))
  let S := Submodule.span ℚ {x 1 * y 1}
  obtain ⟨T, ht⟩ := S.exists_isCompl
  let f := T.projection S ht.symm
  have hf (z : ℂ) : f z = 0 ↔ z ∈ S := by simp [f]
  have e := map_rectangle ai (hz 1 1) (hz 0 1) (hz 1 0) (hz 0 0) (by ring) f
  rw [(hf _).mpr (Submodule.mem_span_singleton_self _), zero_mul, eq_comm, mul_eq_zero,
    hf, hf] at e
  simp only [S, Submodule.mem_span_singleton] at e
  rcases e with ⟨q,hq⟩ | ⟨q,hq⟩
  · exact (linearIndependent_fin2.mp hx).2 q (mul_right_cancel₀ (hy.ne_zero 1)
      ((smul_mul_assoc q _ _).trans hq))
  · exact (linearIndependent_fin2.mp hy).2 q (mul_left_cancel₀ (hx.ne_zero 1)
      ((mul_smul_comm q _ _).trans hq))

theorem OMA.solution : OMA.R_mse_1088563_R3.H1 := four_of_logs
