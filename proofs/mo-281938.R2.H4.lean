import OMAReductions.R_mo_281938_R2

/-!
The determinant argument is adapted from OpenAI, openai/math, Apache-2.0,
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/MixedTate/Four.lean.
We only need homogeneous forms over the rationals.
-/
namespace SHCThreshold
-- 采用 @LordMike 在 Alaoglu–Erdős 有理素数幂归约中使用的对数线性无关性证明。
def FourExp : Prop :=
  ∀ (x y : Fin 2 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

lemma log_indep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (s t : ℚ)
    (h : (s : ℝ) * Real.log p + (t : ℝ) * Real.log q = 0) : s = 0 ∧ t = 0 := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  by_cases ht : t = 0
  · subst ht
    simp only [Rat.cast_zero, zero_mul, add_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact ⟨by exact_mod_cast h, rfl⟩
    · exact absurd h hlp.ne'
  exfalso
  -- log q = c * log p with c = -s / t a positive rational
  set c : ℚ := -s / t with hc
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hcq : Real.log q = (c : ℝ) * Real.log p := by
    rw [hc]
    push_cast
    field_simp
    linarith
  have hcpos : 0 < c := by
    have : 0 < (c : ℝ) := by
      by_contra hneg
      have : (c : ℝ) * Real.log p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hlp.le
      linarith
    exact_mod_cast this
  have hnum : 0 < c.num := Rat.num_pos.mpr hcpos
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have hm0 : 0 < m := by omega
  have hcm : (c : ℝ) = (m : ℝ) / (c.den : ℝ) := by
    have h1 : (c : ℝ) = ((c.num : ℚ) / (c.den : ℚ) : ℚ) := by rw [Rat.num_div_den]
    rw [h1, hm]
    push_cast
    rfl
  have hden : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  have hlog : Real.log ((q : ℝ) ^ c.den) = Real.log ((p : ℝ) ^ m) := by
    rw [Real.log_pow, Real.log_pow, hcq, hcm]
    field_simp
  have hpow : (q : ℝ) ^ c.den = (p : ℝ) ^ m :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by have := hq.pos; positivity))
      (Set.mem_Ioi.mpr (by have := hp.pos; positivity)) hlog
  have hnat : q ^ c.den = p ^ m := by exact_mod_cast hpow
  have hdvd : q ∣ p ^ m := by
    rw [← hnat]
    exact dvd_pow_self q c.den_pos.ne'
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
  exact hpq this.symm


open MvPolynomial

private theorem specialize {ι : Type} {v : ι → ℂ} (h : AlgebraicIndependent ℚ v)
    {a b c d : ℂ}
    (ha : a ∈ Submodule.span ℚ (Set.range v)) (hb : b ∈ Submodule.span ℚ (Set.range v))
    (hc : c ∈ Submodule.span ℚ (Set.range v)) (hd : d ∈ Submodule.span ℚ (Set.range v))
    (eqn : a * d = b * c) (f : ℂ →ₗ[ℚ] ℂ) :
    f a * f d = f b * f c := by
  have lift {x} (hx : x ∈ Submodule.span ℚ (Set.range v)) :
      ∃ P : MvPolynomial ι ℚ, aeval v P = x ∧ aeval (f ∘ v) P = f x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨X i, aeval_X _ _, aeval_X _ _⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P,hP,kP⟩ := hx
      obtain ⟨Q,hQ,kQ⟩ := hy
      exact ⟨P+Q, by rw [map_add, hP, hQ], by rw [map_add, kP, kQ, map_add]⟩
    | smul r x _ hx =>
      obtain ⟨P,hP,kP⟩ := hx
      exact ⟨r • P, by rw [map_smul, hP], by rw [map_smul, kP, map_smul]⟩
  obtain ⟨A,hA,kA⟩ := lift ha
  obtain ⟨B,hB,kB⟩ := lift hb
  obtain ⟨C,hC,kC⟩ := lift hc
  obtain ⟨D,hD,kD⟩ := lift hd
  have e : A * D = B * C := h (by rw [map_mul, map_mul, hA, hB, hC, hD, eqn])
  rw [← kA, ← kB, ← kC, ← kD, ← map_mul, e, map_mul]

open OAI.NumberTheory.Transcendence in
theorem four_of_logs (logs : Exponential.LogAI.{0}) : FourExp := by
  intro x y hx hy
  by_contra! hall
  let L := {z | Complex.exp z ∈ qbar}
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent ℚ L
  have ai := (logs _ _ (fun i => hb i.2) hi).restrictScalars (algebraMap ℚ qbar).injective
  let z i j := x i * y j
  have hz (i j) : z i j ∈ Submodule.span ℚ (Set.range ((↑) : b → ℂ)) := by
    rw [Subtype.range_coe_subtype]
    change z i j ∈ Submodule.span ℚ b
    rw [hs]
    exact Submodule.subset_span (show z i j ∈ L from mem_algebraicClosure_iff.mpr (not_not.mp (hall i j)))
  let S := Submodule.span ℚ {z 1 1}
  obtain ⟨T, ht⟩ := S.exists_isCompl
  let f := T.projection S ht.symm
  have hf (w) : f w = 0 ↔ w ∈ S := by simp [f]
  have e := specialize ai (hz 1 1) (hz 0 1) (hz 1 0) (hz 0 0) (by unfold z; ring) f
  rw [(hf _).mpr (Submodule.mem_span_singleton_self _), zero_mul, eq_comm, mul_eq_zero,
    hf, hf] at e
  simp only [S, z, Submodule.mem_span_singleton] at e
  rcases e with ⟨q,hq⟩ | ⟨q,hq⟩
  · exact (linearIndependent_fin2.mp hx).2 q (mul_right_cancel₀ (hy.ne_zero 1)
      ((smul_mul_assoc q _ _).trans hq))
  · exact (linearIndependent_fin2.mp hy).2 q (mul_left_cancel₀ (hx.ne_zero 1)
      ((mul_smul_comm q _ _).trans hq))

end SHCThreshold

open SHCThreshold

theorem OMA.solution : OMA.R_mo_281938_R2.H4 := by
  intro logs
  have four := four_of_logs logs
  intro p q a b hp hq hpq ha hb x _ hx hpa hqb
  let r₁ : ℚ := (a + 1 : ℚ) / a
  let r₂ : ℚ := (b + 1 : ℚ) / b
  have h₁ : (p : ℝ) ^ x = (r₁ : ℝ) := by simpa [r₁] using hpa
  have h₂ : (q : ℝ) ^ x = (r₂ : ℝ) := by simpa [r₂] using hqb
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hX : LinearIndependent ℚ ![((Real.log p : ℝ) : ℂ), ((Real.log q : ℝ) : ℂ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    apply log_indep hp hq hpq s t
    have h' : (((s : ℝ) * Real.log p + (t : ℝ) * Real.log q : ℝ) : ℂ) = 0 := by
      rw [← hst]
      simp only [Rat.smul_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast]
    exact Complex.ofReal_eq_zero.mp h'
  have hY : LinearIndependent ℚ ![(1 : ℂ), (x : ℂ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hre : (s : ℝ) + (t : ℝ) * x = 0 := by
      have h' : (((s : ℝ) + (t : ℝ) * x : ℝ) : ℂ) = 0 := by
        rw [← hst]
        simp only [Rat.smul_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast,
          mul_one]
      exact Complex.ofReal_eq_zero.mp h'
    by_cases ht : t = 0
    · subst ht
      simp only [Rat.cast_zero, zero_mul, add_zero] at hre
      exact ⟨by exact_mod_cast hre, rfl⟩
    · exfalso
      have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      apply hx
      refine ⟨-s / t, ?_⟩
      push_cast
      field_simp
      linarith
  obtain ⟨i, j, hij⟩ := four _ _ hX hY
  apply hij
  have key : ∀ r : ℚ, IsAlgebraic ℚ ((r : ℝ) : ℂ) := fun r => by
    have := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) r
    simpa using this
  have e1 : Complex.exp ((Real.log p : ℝ) : ℂ) = (((p : ℚ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp0]
    simp
  have e2 : Complex.exp ((Real.log q : ℝ) : ℂ) = (((q : ℚ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hq0]
    simp
  have e3 : Complex.exp (((Real.log p : ℝ) : ℂ) * (x : ℂ)) = ((r₁ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← h₁, Real.rpow_def_of_pos hp0]
  have e4 : Complex.exp (((Real.log q : ℝ) : ℂ) * (x : ℂ)) = ((r₂ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← h₂, Real.rpow_def_of_pos hq0]
  fin_cases i <;> fin_cases j
  · show IsAlgebraic ℚ (Complex.exp (((Real.log p : ℝ) : ℂ) * 1))
    rw [mul_one, e1]
    exact key p
  · show IsAlgebraic ℚ (Complex.exp (((Real.log p : ℝ) : ℂ) * (x : ℂ)))
    rw [e3]
    exact key r₁
  · show IsAlgebraic ℚ (Complex.exp (((Real.log q : ℝ) : ℂ) * 1))
    rw [mul_one, e2]
    exact key q
  · show IsAlgebraic ℚ (Complex.exp (((Real.log q : ℝ) : ℂ) * (x : ℂ)))
    rw [e4]
    exact key r₂
