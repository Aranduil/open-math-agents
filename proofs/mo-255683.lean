import OMAStatements.S_mo_255683
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Disproof of MathOverflow 255683

We construct a counterexample over the 2-adic field `F = Padic 2` with `G = GL_3`, the abelian
unipotent radical `U = U_{2, 1}` of the `(2, 1)`-parabolic, a nontrivial smooth character `ψ` on
`U(F)` factoring through the `(1, 2)`-entry, its connected stabilizer `M` in `N_G(U)`, and a
depth-zero supercuspidal irreducible smooth representation `(π, V)` compactly induced from an
explicit 3-dimensional cuspidal representation of `GL_3(F_2)`. Every open compact subgroup fixes
only a finite-dimensional subspace of `V`, and `V^∨` has countable dimension over `ℂ`, so
`(V^∨)_{U, ψ^∨}` has at most countable dimension, whereas `(V_{U, ψ})^∨` has at least continuum
dimension and therefore cannot be isomorphic to `(V^∨)_{U, ψ^∨}` as an `M(F)`-representation.
-/

namespace Mo255683Proof

open OMA.S_mo_255683

/-! ### Section 1: The non-archimedean local field `ℚ_[2]` and Tate character `ψ₀` -/

private abbrev F2 : Type := Padic 2
private abbrev Z2 : Type := PadicInt 2
private abbrev GL3 (R : Type) [CommRing R] : Type := Matrix.GeneralLinearGroup (Fin 3) R

private lemma two_ne_zero_F2 : (2 : F2) ≠ 0 := by norm_num

private lemma norm_two_F2 : ‖(2 : F2)‖ = (2 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 2))

private lemma norm_two_zpow (k : ℤ) : ‖(2 : F2) ^ k‖ = (2 : ℝ) ^ (-k) := by
  simpa using (Padic.norm_p_zpow (p := 2) k)

private lemma norm_two_pow (k : ℕ) : ‖(2 : F2) ^ k‖ = (2 : ℝ) ^ (-(k : ℤ)) := by
  simpa using (Padic.norm_p_pow (p := 2) k)

private lemma exists_two_pow_neg_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  refine ⟨k, ?_⟩
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [zpow_neg, zpow_natCast, inv_lt_comm₀ hkpos hε]
  have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self : k < 2 ^ k)
  exact hk.trans hk2

private lemma gl_det_ne_zero {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) : Matrix.det g.1 ≠ 0 := fun h => by
  have hinv : g.1 * (g⁻¹).1 = 1 := g.val_inv
  have h1 : Matrix.det (g.1 * (g⁻¹).1) = 1 := by rw [hinv, Matrix.det_one]
  rw [Matrix.det_mul, h, zero_mul] at h1
  exact zero_ne_one h1

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> rfl

private lemma vec3_two {α : Type} (x y z : α) : (![x, y, z] : Fin 3 → α) 2 = z := rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma isNonArchimedeanLocalField_F2 : IsNonArchimedeanLocalField F2 := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨fun s _ hsconn x hx y hy => ?_⟩
    by_contra hxy
    have hd : 0 < dist x y := dist_pos.mpr hxy
    have hopen : IsOpen (Metric.ball x (dist x y)) := Metric.isOpen_ball
    have hclosed : IsClosed (Metric.ball x (dist x y)) :=
      IsUltrametricDist.isClosed_ball x (dist x y)
    rcases hsconn _ _ hopen hclosed.isOpen_compl (fun z _ => Classical.em _)
      ⟨x, hx, Metric.mem_ball_self hd⟩
      ⟨y, hy, fun hyb => lt_irrefl _ (by rw [Metric.mem_ball, dist_comm] at hyb; exact hyb)⟩ with
      ⟨z, _, hz1, hz2⟩
    exact hz2 hz1
  · intro hdisc
    have h0 : IsOpen ({(0 : F2)} : Set F2) := isOpen_discrete _
    rcases Metric.isOpen_iff.mp h0 0 rfl with ⟨ε, hε, hball⟩
    obtain ⟨k, hk⟩ := exists_two_pow_neg_lt hε
    have hmem : ((2 : F2) ^ k) ∈ Metric.ball (0 : F2) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_two_pow]
      simpa using hk
    exact pow_ne_zero k two_ne_zero_F2 (Set.mem_singleton_iff.mp (hball hmem))

private lemma exists_zpow_unit (x : F2) (hx : x ≠ 0) :
    ∃ (k : ℤ) (u : Z2), ‖u‖ = 1 ∧ x = (2 : F2) ^ k * (u : F2) := by
  have hu : ‖(2 : F2) ^ (-x.valuation) * x‖ = 1 := by
    rw [norm_mul, norm_two_zpow, neg_neg, Padic.norm_eq_zpow_neg_valuation hx]
    simp [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
  exact ⟨x.valuation, ⟨(2 : F2) ^ (-x.valuation) * x, le_of_eq hu⟩, hu,
    by
        change x = (2 : F2) ^ x.valuation * ((2 : F2) ^ (-x.valuation) * x)
        rw [← mul_assoc, ← zpow_add₀ two_ne_zero_F2, add_neg_cancel, zpow_zero, one_mul]⟩

private lemma norm_F2_eq_zero_or_zpow (x : F2) :
    x = 0 ∨ ∃ k : ℤ, ‖x‖ = (2 : ℝ) ^ (-k) := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ⟨x.valuation, by simpa using Padic.norm_eq_zpow_neg_valuation hx⟩

private lemma norm_lt_one_iff_le_half (x : F2) : ‖x‖ < 1 ↔ ‖x‖ ≤ (2 : ℝ)⁻¹ := by
  constructor
  · intro h
    rcases norm_F2_eq_zero_or_zpow x with rfl | ⟨k, hk⟩
    · norm_num
    · rw [hk] at h ⊢
      have hkpos : 0 < k := by
        by_contra hle
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (-k) := one_le_zpow₀ (by norm_num) (by omega)
        linarith
      simpa using (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -k ≤ (-1 : ℤ)))
  · intro h; linarith

private lemma exists_nat_dyadic_approx (x : F2) :
    ∃ (k : ℕ) (a : ℕ), ‖x - (a : F2) / (2 : F2) ^ k‖ ≤ 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖x‖ ≤ (2 : ℝ) ^ (k : ℤ) := by
    rcases norm_F2_eq_zero_or_zpow x with rfl | ⟨m, hm⟩
    · exact ⟨0, by simp⟩
    · exact ⟨(-m).toNat, hm ▸ zpow_le_zpow_right₀ (by norm_num) (by omega)⟩
  have hzk : ‖(2 : F2) ^ k * x‖ ≤ 1 := by
    rw [norm_mul, norm_two_pow]
    calc (2 : ℝ) ^ (-(k : ℤ)) * ‖x‖
        ≤ (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (k : ℤ) := by gcongr
      _ = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  let z : Z2 := ⟨(2 : F2) ^ k * x, hzk⟩
  refine ⟨k, z.appr k, ?_⟩
  have happr : ‖z - (z.appr k : Z2)‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
    ((z - (z.appr k : Z2)).norm_le_pow_iff_mem_span_pow k).mpr (z.appr_spec k)
  have hsub : ‖(2 : F2) ^ k * x - (z.appr k : F2)‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := happr
  have hpow : (2 : F2) ^ k ≠ 0 := pow_ne_zero k two_ne_zero_F2
  have heq : x - (z.appr k : F2) / (2 : F2) ^ k =
      ((2 : F2) ^ k)⁻¹ * ((2 : F2) ^ k * x - (z.appr k : F2)) := by field_simp
  rw [heq, norm_mul, norm_inv, norm_two_pow, ← zpow_neg, neg_neg]
  calc (2 : ℝ) ^ (k : ℤ) * ‖(2 : F2) ^ k * x - (z.appr k : F2)‖
      ≤ (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-(k : ℤ)) := by gcongr
    _ = 1 := by rw [← zpow_add₀ (by norm_num)]; simp

private lemma int_norm_le_pow_iff_dvd (m : ℤ) (k : ℕ) :
    ‖(m : F2)‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) ↔ ((2 : ℤ) ^ k) ∣ m := by
  have hiff : ‖(m : Z2)‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) ↔ (m : Z2) ∈ Ideal.span {(2 : Z2) ^ k} := by
    simpa using PadicInt.norm_le_pow_iff_mem_span_pow (m : Z2) k
  change ‖(m : Z2)‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) ↔ ((2 : ℤ) ^ k) ∣ m
  rw [hiff]
  constructor
  · intro hmem
    have hz : PadicInt.toZModPow k (m : Z2) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact hmem
    have hz' : (m : ZMod (2 ^ k)) = 0 := by simpa [map_intCast] using hz
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd m (2 ^ k)).mp hz'
  · rintro ⟨q, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨(q : Z2), by push_cast; rfl⟩

private noncomputable def dyadicExp (k a : ℕ) : ℂˣ :=
  Units.mk0
    (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (2 : ℂ) ^ k)))
    (Complex.exp_ne_zero _)

private lemma dyadicExp_eq_of_int_diff {k₁ a₁ k₂ a₂ : ℕ}
    (h : ‖((a₁ : F2) / (2 : F2) ^ k₁) - ((a₂ : F2) / (2 : F2) ^ k₂)‖ ≤ 1) :
    dyadicExp k₁ a₁ = dyadicExp k₂ a₂ := by
  apply Units.ext
  change Complex.exp _ = Complex.exp _
  rw [Complex.exp_eq_exp_iff_exists_int]
  let m : ℤ := (a₁ : ℤ) * (2 : ℤ) ^ k₂ - (a₂ : ℤ) * (2 : ℤ) ^ k₁
  have hm_eq : (m : F2) =
      (2 : F2) ^ (k₁ + k₂) *
        (((a₁ : F2) / (2 : F2) ^ k₁) - ((a₂ : F2) / (2 : F2) ^ k₂)) := by
    have h1 : (2 : F2) ^ k₁ ≠ 0 := pow_ne_zero k₁ two_ne_zero_F2
    have h2 : (2 : F2) ^ k₂ ≠ 0 := pow_ne_zero k₂ two_ne_zero_F2
    simp only [m, pow_add]; push_cast; field_simp
  have hm_norm : ‖(m : F2)‖ ≤ (2 : ℝ) ^ (-((k₁ + k₂ : ℕ) : ℤ)) := by
    rw [hm_eq, norm_mul, norm_two_pow]
    exact mul_le_of_le_one_right (by positivity) h
  obtain ⟨q, hq⟩ := (int_norm_le_pow_iff_dvd m (k₁ + k₂)).mp hm_norm
  refine ⟨q, ?_⟩
  have hqZ : (a₁ : ℤ) * (2 : ℤ) ^ k₂ - (a₂ : ℤ) * (2 : ℤ) ^ k₁ =
      (2 : ℤ) ^ (k₁ + k₂) * q := hq
  have hqC : (a₁ : ℂ) * (2 : ℂ) ^ k₂ - (a₂ : ℂ) * (2 : ℂ) ^ k₁ =
      (2 : ℂ) ^ (k₁ + k₂) * (q : ℂ) := by exact_mod_cast hqZ
  have h1C : (2 : ℂ) ^ k₁ ≠ 0 := pow_ne_zero k₁ (by norm_num)
  have h2C : (2 : ℂ) ^ k₂ ≠ 0 := pow_ne_zero k₂ (by norm_num)
  have hdiv : (a₁ : ℂ) / (2 : ℂ) ^ k₁ - (a₂ : ℂ) / (2 : ℂ) ^ k₂ = (q : ℂ) := by
    rw [div_sub_div _ _ h1C h2C, div_eq_iff (mul_ne_zero h1C h2C)]
    linear_combination (norm := (rw [pow_add]; ring)) hqC
  rw [← hdiv]; ring

private noncomputable def psi0Raw (x : F2) : ℂˣ :=
  dyadicExp (exists_nat_dyadic_approx x).choose
    (exists_nat_dyadic_approx x).choose_spec.choose

private lemma psi0Raw_spec (x : F2) {k a : ℕ}
    (h : ‖x - (a : F2) / (2 : F2) ^ k‖ ≤ 1) : psi0Raw x = dyadicExp k a := by
  have h₀ := (exists_nat_dyadic_approx x).choose_spec.choose_spec
  apply dyadicExp_eq_of_int_diff
  set d₀ := ((exists_nat_dyadic_approx x).choose_spec.choose : F2) /
    (2 : F2) ^ (exists_nat_dyadic_approx x).choose
  have heq : d₀ - (a : F2) / (2 : F2) ^ k =
      (x - (a : F2) / (2 : F2) ^ k) + (-(x - d₀)) := by ring
  rw [heq]
  exact (Padic.nonarchimedean _ _).trans (max_le h ((norm_neg _).le.trans h₀))

private lemma psi0Raw_add (x y : F2) : psi0Raw (x + y) = psi0Raw x * psi0Raw y := by
  rcases exists_nat_dyadic_approx x with ⟨k₁, a₁, h₁⟩
  rcases exists_nat_dyadic_approx y with ⟨k₂, a₂, h₂⟩
  rw [psi0Raw_spec x h₁, psi0Raw_spec y h₂]
  have hxy : ‖(x + y) - ((a₁ * 2 ^ k₂ + a₂ * 2 ^ k₁ : ℕ) : F2) / (2 : F2) ^ (k₁ + k₂)‖ ≤ 1 := by
    have h1 : (2 : F2) ^ k₁ ≠ 0 := pow_ne_zero k₁ two_ne_zero_F2
    have h2 : (2 : F2) ^ k₂ ≠ 0 := pow_ne_zero k₂ two_ne_zero_F2
    have heq : (x + y) - ((a₁ * 2 ^ k₂ + a₂ * 2 ^ k₁ : ℕ) : F2) / (2 : F2) ^ (k₁ + k₂) =
        (x - (a₁ : F2) / (2 : F2) ^ k₁) + (y - (a₂ : F2) / (2 : F2) ^ k₂) := by
      rw [pow_add]; push_cast; field_simp; ring
    rw [heq]
    exact (Padic.nonarchimedean _ _).trans (max_le h₁ h₂)
  rw [psi0Raw_spec (x + y) hxy]
  apply Units.ext
  change Complex.exp _ = Complex.exp _ * Complex.exp _
  rw [← Complex.exp_add]; congr 1
  have h1C : (2 : ℂ) ^ k₁ ≠ 0 := pow_ne_zero k₁ (by norm_num)
  have h2C : (2 : ℂ) ^ k₂ ≠ 0 := pow_ne_zero k₂ (by norm_num)
  rw [pow_add]; push_cast; field_simp

private lemma psi0Raw_eq_one_iff (x : F2) : psi0Raw x = 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h1
    rcases exists_nat_dyadic_approx x with ⟨k, a, h⟩
    rw [psi0Raw_spec x h] at h1
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp (congrArg Units.val h1)
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : (a : ℂ) / (2 : ℂ) ^ k = (q : ℂ) :=
      mul_left_cancel₀ hpi (hq.trans (by ring))
    have haC : (a : ℂ) = (q : ℂ) * (2 : ℂ) ^ k := by
      rw [← hdiv, div_mul_cancel₀ _ (pow_ne_zero k (by norm_num))]
    have haZ : (a : ℤ) = q * (2 : ℤ) ^ k := by exact_mod_cast haC
    have haF : (a : F2) / (2 : F2) ^ k = (q : F2) := by
      rw [div_eq_iff (pow_ne_zero k two_ne_zero_F2)]; exact_mod_cast haZ
    have hqnorm : ‖(q : F2)‖ ≤ 1 := PadicInt.norm_le_one (q : Z2)
    have hx : x = (x - (a : F2) / (2 : F2) ^ k) + (q : F2) := by rw [haF]; ring
    rw [hx]
    exact (Padic.nonarchimedean _ _).trans (max_le h hqnorm)
  · intro hx
    rw [psi0Raw_spec x (k := 0) (a := 0) (by simpa using hx)]
    apply Units.ext; simp [dyadicExp]

private noncomputable def psi0 (x : F2) : ℂˣ := psi0Raw (x / 2)

private lemma psi0_add (x y : F2) : psi0 (x + y) = psi0 x * psi0 y := by
  simp only [psi0, add_div, psi0Raw_add]

private lemma psi0_zero : psi0 0 = 1 := by simp [psi0, psi0Raw_eq_one_iff]

private lemma psi0_neg (x : F2) : psi0 (-x) = (psi0 x)⁻¹ :=
  mul_left_cancel (a := psi0 x) (by rw [← psi0_add, add_neg_cancel, psi0_zero, mul_inv_cancel])

private lemma psi0_eq_one_iff (x : F2) : psi0 x = 1 ↔ ‖x‖ ≤ (2 : ℝ)⁻¹ := by
  rw [psi0, psi0Raw_eq_one_iff, norm_div, norm_two_F2, div_inv_eq_mul]
  constructor <;> intro h <;> linarith

private lemma psi0_one_val : ((psi0 1 : ℂˣ) : ℂ) = -1 := by
  have hspec : psi0 1 = dyadicExp 1 1 := psi0Raw_spec (1 / 2) (by simp)
  rw [hspec]
  simp only [dyadicExp, Units.val_mk0]
  rw [show (2 : ℂ) * Real.pi * Complex.I * (((1 : ℕ) : ℂ) / (2 : ℂ) ^ 1) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma psi0_int_val (z : Z2) :
    ((psi0 (z : F2) : ℂˣ) : ℂ) = if PadicInt.toZMod z = 0 then 1 else -1 := by
  by_cases hz : PadicInt.toZMod z = 0
  · rw [if_pos hz]
    have hker : z ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := hz
    rw [PadicInt.ker_toZMod] at hker
    have hlt : ‖(z : F2)‖ < 1 := PadicInt.mem_nonunits.mp hker
    simp [(psi0_eq_one_iff _).mpr ((norm_lt_one_iff_le_half _).mp hlt)]
  · rw [if_neg hz]
    have hz1 : PadicInt.toZMod z = 1 := by
      generalize h : PadicInt.toZMod z = c at hz ⊢
      rcases zmod2_cases c with rfl | rfl
      · exact False.elim (hz rfl)
      · rfl
    have hker : z - 1 ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
      simp [RingHom.mem_ker, hz1]
    rw [PadicInt.ker_toZMod] at hker
    have hlt : ‖(z : F2) - 1‖ < 1 := PadicInt.mem_nonunits.mp hker
    have h1 : psi0 ((z : F2) - 1) = 1 :=
      (psi0_eq_one_iff _).mpr ((norm_lt_one_iff_le_half _).mp hlt)
    have hsplit : psi0 (z : F2) = psi0 ((z : F2) - 1) * psi0 1 := by
      rw [← psi0_add]; congr 1; ring
    rw [hsplit, h1, one_mul, psi0_one_val]

/-! ### Section 2: Algebraic groups `G = GL₃`, `U = U_{2,1}`, `ψ`, and `M = Stab_{N_G(U)}(ψ)` -/

private lemma isDomain_quot_linear_inv {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f : R} (hf : f ≠ 0) :
    IsDomain
      (Polynomial R ⧸ Ideal.span ({Polynomial.C f * Polynomial.X - 1} : Set (Polynomial R))) := by
  rw [Ideal.Quotient.isDomain_iff_prime, Ideal.span_singleton_prime]
  · apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
    set p : Polynomial R := Polynomial.C f * Polynomial.X - 1
    have hdeg : p.natDegree = 1 := by
      have h1 : (Polynomial.C f * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X _ hf
      have h2 : (-1 : Polynomial R).natDegree < (Polynomial.C f * Polynomial.X).natDegree := by
        simp [h1]
      rw [show p = Polynomial.C f * Polynomial.X + (-1) by
          simp [p, sub_eq_add_neg], Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
    have hp0 : p ≠ 0 := fun h => by simp [h] at hdeg
    refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro a b hab
    have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hp0 hab
    have hb0 : b ≠ 0 := by rintro rfl; simp at hab; exact hp0 hab
    have hsum : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have hcoeff0 : a.coeff 0 * b.coeff 0 = -1 := by
      simpa [p, Polynomial.mul_coeff_zero] using (congrArg (fun q => q.coeff 0) hab).symm
    rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with ha | hb
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact IsUnit.map Polynomial.C
        (IsUnit.of_mul_eq_one (-b.coeff 0) (by rw [mul_neg, hcoeff0, neg_neg]))
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      exact IsUnit.map Polynomial.C
        (IsUnit.of_mul_eq_one (-a.coeff 0)
          (by rw [mul_neg, mul_comm, hcoeff0, neg_neg]))
  · intro h
    simpa using congrArg (fun q : Polynomial R => q.coeff 0) h

private lemma gl3_basis_of_linIndep {K : Type} [Field K] (v₀ v₁ v₂ : Fin 3 → K)
    (hli : LinearIndependent K ![v₀, v₁, v₂]) :
    ∃ g : GL3 K, ∀ j : Fin 3, g.1.mulVec (Pi.single j 1) = ![v₀, v₁, v₂] j := by
  let b : Module.Basis (Fin 3) K (Fin 3 → K) :=
    Module.Basis.mk hli (by
      have hsub : Module.finrank K (Submodule.span K (Set.range ![v₀, v₁, v₂])) = 3 := by
        simpa using finrank_span_eq_card hli
      exact (Submodule.eq_top_of_finrank_eq (hsub.trans (by simp))).ge)
  let e : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := (Pi.basisFun K (Fin 3)).equiv b (Equiv.refl _)
  let M : Matrix (Fin 3) (Fin 3) K := LinearMap.toMatrix' e.toLinearMap
  let N : Matrix (Fin 3) (Fin 3) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    rw [← LinearMap.toMatrix'_comp]; simp [LinearMap.toMatrix'_id]
  have hNM : N * M = 1 := by
    rw [← LinearMap.toMatrix'_comp]; simp [LinearMap.toMatrix'_id]
  refine ⟨⟨M, N, hMN, hNM⟩, fun j => ?_⟩
  change (LinearMap.toMatrix' e.toLinearMap).mulVec (Pi.single j 1) = ![v₀, v₁, v₂] j
  change Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap) (Pi.single j 1) = _
  rw [Matrix.toLin'_toMatrix']
  change e (Pi.single j 1) = ![v₀, v₁, v₂] j
  rw [← Pi.basisFun_apply K (Fin 3) j, Module.Basis.equiv_apply]; simp [b]

private lemma gl3_no_normal_unipotent {K : Type} [Field K]
    (H : Subgroup (GL3 K))
    (hnorm : ∀ g : GL3 K, ∀ u ∈ H, g * u * g⁻¹ ∈ H)
    (hunip : ∀ u ∈ H, (u.1 - 1) ^ 3 = 0) :
    H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  by_contra hu1
  let A : Matrix (Fin 3) (Fin 3) K := u.1 - 1
  have hA0 : A ≠ 0 := fun h => hu1 (by
    ext i j; exact sub_eq_zero.mp (congrFun (congrFun h i) j))
  have hA3 : A ^ 3 = 0 := hunip u hu
  have exists_mulVec_ne_zero : ∀ M : Matrix (Fin 3) (Fin 3) K, M ≠ 0 →
      ∃ v : Fin 3 → K, M.mulVec v ≠ 0 := fun M hM => by
    by_contra hall
    apply hM; ext i j
    have hv : M.mulVec (Pi.single j 1) = 0 :=
      Classical.not_not.mp fun h => hall ⟨Pi.single j 1, h⟩
    simpa [Matrix.mulVec_single] using congrFun hv i
  by_cases hA2 : A ^ 2 = 0
  · obtain ⟨v₁, hv₁⟩ := exists_mulVec_ne_zero A hA0
    let v₀ : Fin 3 → K := A.mulVec v₁
    have hAv₀ : A.mulVec v₀ = 0 := by simp [v₀, Matrix.mulVec_mulVec, ← sq, hA2]
    have hli01 : LinearIndependent K ![v₀, v₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
      have happ := congrArg A.mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_smul, hAv₀, smul_zero,
          zero_add] at happ
      have hc1 : c 1 = 0 := (smul_eq_zero.mp happ).resolve_right hv₁
      rw [hc1, zero_smul, add_zero] at hsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₁
      intro i; fin_cases i <;> assumption
    obtain ⟨w, hw⟩ : ∃ w : Fin 3 → K, w ∉ Submodule.span K ({v₀, v₁} : Set (Fin 3 → K)) := by
      by_contra hall
      have htop : Submodule.span K ({v₀, v₁} : Set (Fin 3 → K)) = ⊤ :=
        eq_top_iff.mpr fun x _ => Classical.not_not.mp fun hx => hall ⟨x, hx⟩
      classical
      let fs : Finset (Fin 3 → K) := {v₀, v₁}
      have hfr : Module.finrank K (Fin 3 → K) ≤ 2 := by
        rw [← finrank_top, ← htop]
        have hfs : (fs : Set (Fin 3 → K)) = {v₀, v₁} := by simp [fs]
        rw [← hfs]
        exact (finrank_span_le_card (fs : Set (Fin 3 → K))).trans
          (by simpa [fs] using Finset.card_insert_le v₀ ({v₁} : Finset (Fin 3 → K)))
      simp at hfr
    have hAw_ker : A.mulVec (A.mulVec w) = 0 := by simp [Matrix.mulVec_mulVec, ← sq, hA2]
    have hAw_dep : ∃ α : K, A.mulVec w = α • v₀ := by
      by_contra hnodep
      have hnd : ∀ α : K, A.mulVec w ≠ α • v₀ := fun α h => hnodep ⟨α, h⟩
      have hli3 : LinearIndependent K ![v₀, A.mulVec w, v₁] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : c 0 • v₀ + c 1 • A.mulVec w + c 2 • v₁ = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hc
        have happ := congrArg A.mulVec hsum
        simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_smul, hAv₀, hAw_ker,
            smul_zero, add_zero, zero_add] at happ
        have hc2 : c 2 = 0 := (smul_eq_zero.mp happ).resolve_right hv₁
        rw [hc2, zero_smul, add_zero] at hsum
        have hc1 : c 1 = 0 := by
          by_contra hc1
          apply hnd (-(c 1)⁻¹ * c 0)
          have h1 : c 1 • A.mulVec w = -(c 0 • v₀) := eq_neg_of_add_eq_zero_right hsum
          calc A.mulVec w = (c 1)⁻¹ • (c 1 • A.mulVec w) := by simp [hc1]
            _ = (-(c 1)⁻¹ * c 0) • v₀ := by rw [h1]; simp [smul_smul, neg_mul]
        rw [hc1, zero_smul, add_zero] at hsum
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₁
        intro i; fin_cases i <;> assumption
      let b3 : Module.Basis (Fin 3) K (Fin 3 → K) :=
        Module.Basis.mk hli3 (by
          have hsub : Module.finrank K (Submodule.span K (Set.range ![v₀, A.mulVec w, v₁])) = 3 :=
              by
            simpa using finrank_span_eq_card hli3
          exact (Submodule.eq_top_of_finrank_eq (hsub.trans (by simp))).ge)
      have hw_eq : b3.repr w 0 • v₀ + b3.repr w 1 • A.mulVec w + b3.repr w 2 • v₁ = w := by
        simpa [b3, Fin.sum_univ_three, add_assoc] using b3.sum_repr w
      have happ := congrArg A.mulVec hw_eq
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hAv₀, hAw_ker, smul_zero, add_zero,
        zero_add] at happ
      exact hnd (b3.repr w 2) happ.symm
    rcases hAw_dep with ⟨α, hα⟩
    let v₂ : Fin 3 → K := w - α • v₁
    have hAv₂ : A.mulVec v₂ = 0 := by simp [v₂, Matrix.mulVec_sub, Matrix.mulVec_smul, hα, v₀]
    have hli3 : LinearIndependent K ![v₀, v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hc
      have hc2 : c 2 = 0 := by
        by_contra hc2
        apply hw
        have h1 : c 2 • v₂ = -(c 0 • v₀ + c 1 • v₁) := eq_neg_of_add_eq_zero_right hsum
        have hv2 : v₂ = (-(c 2)⁻¹ * c 0) • v₀ + (-(c 2)⁻¹ * c 1) • v₁ := by
          calc v₂ = (c 2)⁻¹ • (c 2 • v₂) := by simp [hc2]
            _ = _ := by rw [h1]; module
        have hw_eq : w = (-(c 2)⁻¹ * c 0) • v₀ + (-(c 2)⁻¹ * c 1 + α) • v₁ := by
          calc w = v₂ + α • v₁ := by simp [v₂]
            _ = _ := by rw [hv2, add_smul]; module
        rw [hw_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      rw [hc2, zero_smul, add_zero] at hsum
      have h01 := Fintype.linearIndependent_iff.mp hli01 ![c 0, c 1]
        (by simpa [Fin.sum_univ_two] using hsum)
      intro i; fin_cases i
      · exact h01 0
      · exact h01 1
      · exact hc2
    obtain ⟨g, hg⟩ := gl3_basis_of_linIndep v₀ v₁ v₂ hli3
    let u₁ : GL3 K := g⁻¹ * u * g
    have hu₁ : u₁ ∈ H := by simpa [u₁] using hnorm g⁻¹ u hu
    have hu₁_mat : u₁.1 = !![1, 1, 0; 0, 1, 0; 0, 0, 1] := by
      apply Matrix.ext_of_mulVec_single; intro j
      have hcol : g.1.mulVec (u₁.1.mulVec (Pi.single j 1)) =
          u.1.mulVec (g.1.mulVec (Pi.single j 1)) := by
        have hgu : g.1 * u₁.1 = u.1 * g.1 := by
          change (g * u₁).1 = (u * g).1; simp [u₁, ← mul_assoc]
        rw [Matrix.mulVec_mulVec, hgu, ← Matrix.mulVec_mulVec]
      have huA : ∀ x, u.1.mulVec x = A.mulVec x + x := fun x => by simp [A, Matrix.sub_mulVec]
      have htarget : g.1.mulVec ((!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K).mulVec
          (Pi.single j 1)) = u.1.mulVec (g.1.mulVec (Pi.single j 1)) := by
        rcases fin3_cases j with rfl | rfl | rfl
        · have hs : (!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K).mulVec
              (Pi.single 0 1) = Pi.single 0 1 := by
              ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [congrArg g.1.mulVec hs, hg 0, huA]; simp [hAv₀]
        · have hs : (!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K).mulVec
              (Pi.single 1 1) = Pi.single 0 1 + Pi.single 1 1 := by
              ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [congrArg g.1.mulVec hs, Matrix.mulVec_add, hg 0, hg 1, huA]; simp [v₀, add_comm]
        · have hs : (!![1, 1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K).mulVec
              (Pi.single 2 1) = Pi.single 2 1 := by
              ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [congrArg g.1.mulVec hs, hg 2, huA]; simp [hAv₂]
      have hcan : ∀ x y : Fin 3 → K, g.1.mulVec x = g.1.mulVec y → x = y := fun x y hxy => by
        have hinv : (g⁻¹).1 * g.1 = 1 := g.inv_val
        have := congrArg (g⁻¹).1.mulVec hxy
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
          Matrix.one_mulVec] at this
      exact hcan _ _ (hcol.trans htarget.symm)
    let wMat : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
    have hw_sq : wMat * wMat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [wMat, Matrix.mul_apply, Fin.sum_univ_three]
    let wGL : GL3 K := ⟨wMat, wMat, hw_sq, hw_sq⟩
    let prod : GL3 K := u₁ * (wGL * u₁ * wGL⁻¹)
    have hnil := hunip prod (H.mul_mem hu₁ (hnorm wGL u₁ hu₁))
    have hp : prod.1 - 1 = !![1, 1, 0; 1, 0, 0; 0, 0, 0] := by
      have hw_inv : (wGL⁻¹).1 = wMat := rfl
      ext i j
      simp only [prod, Units.val_mul, hu₁_mat, wGL, hw_inv, wMat, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp
    let P : Matrix (Fin 3) (Fin 3) K := !![1, 1, 0; 1, 0, 0; 0, 0, 0]
    have hP0 : P * (P * P) = 0 := by
      calc P * (P * P) = P ^ 3 := by rw [pow_three]
        _ = (prod.1 - 1) ^ 3 := by rw [hp]
        _ = 0 := hnil
    have h11 : (P * (P * P)) 1 1 = 1 := by
      simp [P, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hP0] at h11
    exact zero_ne_one h11
  · obtain ⟨v₂, hv₂⟩ := exists_mulVec_ne_zero (A ^ 2) hA2
    let v₁ : Fin 3 → K := A.mulVec v₂
    let v₀ : Fin 3 → K := A.mulVec v₁
    have hv₀ : v₀ ≠ 0 := by simpa [v₀, v₁, Matrix.mulVec_mulVec, ← sq] using hv₂
    have hAv₀ : A.mulVec v₀ = 0 := by
      have : (A ^ 3).mulVec v₂ = 0 := by simp [hA3]
      simpa [v₀, v₁, Matrix.mulVec_mulVec, pow_succ, sq, ← mul_assoc] using this
    have hA2v₁ : (A ^ 2).mulVec v₁ = 0 := by simpa [v₀, sq, Matrix.mulVec_mulVec] using hAv₀
    have hA2v₀ : (A ^ 2).mulVec v₀ = 0 := by
      rw [sq, ← Matrix.mulVec_mulVec, hAv₀, Matrix.mulVec_zero]
    have hli3 : LinearIndependent K ![v₀, v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hc
      have happ2 := congrArg (A ^ 2).mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_smul, hA2v₀, hA2v₁,
          smul_zero, add_zero, zero_add] at happ2
      have hc2 : c 2 = 0 := (smul_eq_zero.mp happ2).resolve_right hv₂
      rw [hc2, zero_smul, add_zero] at hsum
      have happ1 := congrArg A.mulVec hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_smul, hAv₀, smul_zero,
          zero_add] at happ1
      have hc1 : c 1 = 0 := (smul_eq_zero.mp happ1).resolve_right hv₀
      rw [hc1, zero_smul, add_zero] at hsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₀
      intro i; fin_cases i <;> assumption
    obtain ⟨g, hg⟩ := gl3_basis_of_linIndep v₀ v₁ v₂ hli3
    let u₁ : GL3 K := g⁻¹ * u * g
    have hu₁ : u₁ ∈ H := by simpa [u₁] using hnorm g⁻¹ u hu
    have hu₁_mat : u₁.1 = !![1, 1, 0; 0, 1, 1; 0, 0, 1] := by
      apply Matrix.ext_of_mulVec_single; intro j
      have hcol : g.1.mulVec (u₁.1.mulVec (Pi.single j 1)) =
          u.1.mulVec (g.1.mulVec (Pi.single j 1)) := by
        have hgu : g.1 * u₁.1 = u.1 * g.1 := by
          change (g * u₁).1 = (u * g).1; simp [u₁, ← mul_assoc]
        rw [Matrix.mulVec_mulVec, hgu, ← Matrix.mulVec_mulVec]
      have huA : ∀ x, u.1.mulVec x = A.mulVec x + x := fun x => by simp [A, Matrix.sub_mulVec]
      have htarget : g.1.mulVec ((!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K).mulVec
          (Pi.single j 1)) = u.1.mulVec (g.1.mulVec (Pi.single j 1)) := by
        rcases fin3_cases j with rfl | rfl | rfl
        · have hs : (!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K).mulVec
              (Pi.single 0 1) = Pi.single 0 1 := by
              ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [congrArg g.1.mulVec hs, hg 0, huA]; simp [hAv₀]
        · have hs : (!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K).mulVec
              (Pi.single 1 1) = Pi.single 0 1 + Pi.single 1 1 := by
              ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [congrArg g.1.mulVec hs, Matrix.mulVec_add, hg 0, hg 1, huA]; simp [v₀, add_comm]
        · have hs : (!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K).mulVec
              (Pi.single 2 1) = Pi.single 1 1 + Pi.single 2 1 := by
              ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [congrArg g.1.mulVec hs, Matrix.mulVec_add, hg 1, hg 2, huA]; simp [v₁, add_comm]
      have hcan : ∀ x y : Fin 3 → K, g.1.mulVec x = g.1.mulVec y → x = y := fun x y hxy => by
        have hinv : (g⁻¹).1 * g.1 = 1 := g.inv_val
        have := congrArg (g⁻¹).1.mulVec hxy
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
          Matrix.one_mulVec] at this
      exact hcan _ _ (hcol.trans htarget.symm)
    let wMat : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
    have hw_sq : wMat * wMat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [wMat, Matrix.mul_apply, Fin.sum_univ_three]
    let wGL : GL3 K := ⟨wMat, wMat, hw_sq, hw_sq⟩
    let prod : GL3 K := u₁ * (wGL * u₁ * wGL⁻¹)
    have hnil := hunip prod (H.mul_mem hu₁ (hnorm wGL u₁ hu₁))
    have hp : prod.1 - 1 = !![1, 1, 0; 1, 1, 1; 0, 1, 0] := by
      have hw_inv : (wGL⁻¹).1 = wMat := rfl
      ext i j
      simp only [prod, Units.val_mul, hu₁_mat, wGL, hw_inv, wMat, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp
    let Q : Matrix (Fin 3) (Fin 3) K := !![1, 1, 0; 1, 1, 1; 0, 1, 0]
    have hQ0 : Q * (Q * Q) = 0 := by
      calc Q * (Q * Q) = Q ^ 3 := by rw [pow_three]
        _ = (prod.1 - 1) ^ 3 := by rw [hp]
        _ = 0 := hnil
    have h22 : (Q * (Q * Q)) 2 2 = 1 := by
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hQ0] at h22
    exact zero_ne_one h22

private lemma evalOnGL_det_inv {F : Type} [Field F] {n : ℕ}
    (E : Type) [Field E] [Algebra F E] (g : Matrix.GeneralLinearGroup (Fin n) E) :
    evalOnGL E g (Matrix.det (genericMatrix F n) * MvPolynomial.X (Sum.inr ()) - 1) = 0 := by
  have hdet : evalOnGL E g (Matrix.det (genericMatrix F n)) = Matrix.det g.1 := by
    rw [RingHom.map_det]; congr 1; ext i j; simp [evalOnGL, genericMatrix, RingHom.mapMatrix_apply]
  rw [map_sub, map_mul, hdet, map_one]
  simp [evalOnGL, mul_inv_cancel₀ (gl_det_ne_zero g)]

private noncomputable def detInvPoly (R : Type) [CommRing R] :
    MvPolynomial (MatrixCoordIdx 3) R :=
  Matrix.det (genericMatrix R 3) * MvPolynomial.X (Sum.inr ()) - 1

private lemma evalOnGL_mem_span {E : Type} [Field E] [Algebra F2 E] (g : GL3 E)
    (S : Set (MvPolynomial (MatrixCoordIdx 3) F2)) :
    (∀ p ∈ Ideal.span S, evalOnGL E g p = 0) ↔ ∀ q ∈ S, evalOnGL E g q = 0 :=
  ⟨fun h q hq => h q (Ideal.subset_span hq),
   fun h _ hp => (@Ideal.span_le _ _ S (RingHom.ker (evalOnGL E g))).mpr h hp⟩

private noncomputable def groupG : LinearAlgSubgroup F2 3 where
  ideal := Ideal.span {detInvPoly F2}
  det_inv_mem := Ideal.subset_span rfl
  one_mem E _ _ := (evalOnGL_mem_span (1 : GL3 E) _).mpr fun _ h =>
    (Set.mem_singleton_iff.mp h) ▸ evalOnGL_det_inv (F := F2) E 1
  mul_mem E _ _ g h _ _ := (evalOnGL_mem_span (g * h) _).mpr fun _ hq =>
    (Set.mem_singleton_iff.mp hq) ▸ evalOnGL_det_inv (F := F2) E (g * h)
  inv_mem E _ _ g _ := (evalOnGL_mem_span g⁻¹ _).mpr fun _ hq =>
    (Set.mem_singleton_iff.mp hq) ▸ evalOnGL_det_inv (F := F2) E g⁻¹

private lemma groupG_pts (E : Type) [Field E] [Algebra F2 E] : groupG.pts E = ⊤ :=
  eq_top_iff.mpr fun g _ => (evalOnGL_mem_span g _).mpr fun _ hq =>
    (Set.mem_singleton_iff.mp hq) ▸ evalOnGL_det_inv (F := F2) E g

private lemma map_detInvPoly (K : Type) [Field K] [Algebra F2 K] :
    MvPolynomial.map (algebraMap F2 K) (detInvPoly F2) = detInvPoly K := by
  simp only [detInvPoly, map_sub, map_mul, map_one, MvPolynomial.map_X]
  congr 2
  rw [RingHom.map_det (MvPolynomial.map (algebraMap F2 K))]
  congr 1; ext i j; simp [genericMatrix, RingHom.mapMatrix_apply]

private def ringEquivOfHomInv {A B : Type} [Semiring A] [Semiring B]
    (f : A →+* B) (g : B →+* A) (hfg : f.comp g = RingHom.id B)
    (hgf : g.comp f = RingHom.id A) : A ≃+* B :=
  { f with
    toFun := f
    invFun := g
    left_inv := fun a => RingHom.congr_fun hgf a
    right_inv := fun b => RingHom.congr_fun hfg b }

private lemma groupG_isConnectedReductive : groupG.IsConnectedReductive := by
  refine ⟨?_, ?_⟩
  · intro K _ _ _
    let R9 := MvPolynomial (Fin 3 × Fin 3) K
    let genBase : Matrix (Fin 3) (Fin 3) R9 := fun i j => MvPolynomial.X (i, j)
    let f : R9 := Matrix.det genBase
    have hf : f ≠ 0 := fun h0 => by
      have hev : (MvPolynomial.eval₂Hom (RingHom.id K)
        (fun ij : Fin 3 × Fin 3 => (1 : Matrix (Fin 3) (Fin 3) K) ij.1 ij.2)) f = 0 := by
        rw [h0, map_zero]
      let ev1 : R9 →+* K := MvPolynomial.eval₂Hom (RingHom.id K)
        (fun ij : Fin 3 × Fin 3 => (1 : Matrix (Fin 3) (Fin 3) K) ij.1 ij.2)
      have h1 : ev1 f = 1 := by
        change ev1 (Matrix.det genBase) = 1
        rw [RingHom.map_det ev1]
        have hm : ev1.mapMatrix genBase = (1 : Matrix (Fin 3) (Fin 3) K) := by
          ext i j; change MvPolynomial.eval₂ (RingHom.id K) _ (MvPolynomial.X (i, j)) = _;
              rw [MvPolynomial.eval₂_X]
        rw [hm, Matrix.det_one]
      exact one_ne_zero (h1.symm.trans hev)
    let I : Ideal (MvPolynomial (MatrixCoordIdx 3) K) :=
      Ideal.map (MvPolynomial.map (algebraMap F2 K)) groupG.ideal
    have hI : I = Ideal.span ({detInvPoly K} : Set _) := by
      change Ideal.map _ (Ideal.span _) = _
      rw [Ideal.map_span, Set.image_singleton, map_detInvPoly]
    let J : Ideal (Polynomial R9) := Ideal.span {Polynomial.C f * Polynomial.X - 1}
    have hdom : IsDomain (Polynomial R9 ⧸ J) := isDomain_quot_linear_inv hf
    let varVal : MatrixCoordIdx 3 → Polynomial R9
      | Sum.inl ij => Polynomial.C (MvPolynomial.X ij)
      | Sum.inr () => Polynomial.X
    let toP : MvPolynomial (MatrixCoordIdx 3) K →+* (Polynomial R9 ⧸ J) :=
      (Ideal.Quotient.mk J).comp (MvPolynomial.aeval varVal).toRingHom
    have hle : I ≤ RingHom.ker toP := by
      rw [hI, Ideal.span_le]; rintro _ rfl
      let ev : MvPolynomial (MatrixCoordIdx 3) K →+* Polynomial R9 :=
        (MvPolynomial.aeval varVal).toRingHom
      have hdet : ev (Matrix.det (genericMatrix K 3)) = Polynomial.C f := by
        rw [RingHom.map_det ev]
        rw [RingHom.map_det (Polynomial.C : R9 →+* Polynomial R9)]
        congr 1; apply Matrix.ext; intro i j
        change (MvPolynomial.aeval (R := K) varVal) (MvPolynomial.X (Sum.inl (i, j))) =
          Polynomial.C (MvPolynomial.X (i, j))
        rw [MvPolynomial.aeval_X]
      change Ideal.Quotient.mk J (ev (detInvPoly K)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem,
        show ev (detInvPoly K) = Polynomial.C f * Polynomial.X - 1 by
          rw [detInvPoly, map_sub, map_mul, map_one, hdet]; simp [ev, varVal]]
      exact Ideal.subset_span rfl
    let desc := Ideal.Quotient.lift I toP hle
    let backBase : R9 →+* (MvPolynomial (MatrixCoordIdx 3) K ⧸ I) :=
      (MvPolynomial.aeval (fun ij : Fin 3 × Fin 3 =>
        Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl ij)))).toRingHom
    let backPoly : Polynomial R9 →+* (MvPolynomial (MatrixCoordIdx 3) K ⧸ I) :=
      Polynomial.eval₂RingHom backBase (Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr ())))
    have hJle : J ≤ RingHom.ker backPoly := by
      rw [Ideal.span_le]; rintro _ rfl
      change backPoly (Polynomial.C f * Polynomial.X - 1) = 0
      have hbf : backBase f = Ideal.Quotient.mk I (Matrix.det (genericMatrix K 3)) := by
        change backBase (Matrix.det genBase) = _
        rw [RingHom.map_det backBase, RingHom.map_det (Ideal.Quotient.mk I)]
        congr 1; apply Matrix.ext; intro i j; exact MvPolynomial.aeval_X _ (i, j)
      let hmkI := Ideal.Quotient.mk I
      rw [map_sub, map_mul, map_one,
        show backPoly (Polynomial.C f) = backBase f from Polynomial.eval₂_C _ _,
        show backPoly Polynomial.X = hmkI (MvPolynomial.X (Sum.inr ())) from Polynomial.eval₂_X _ _,
        hbf]
      change hmkI (Matrix.det (genericMatrix K 3)) * hmkI (MvPolynomial.X (Sum.inr ())) - hmkI 1 = 0
      rw [← map_mul hmkI, ← map_sub hmkI, Ideal.Quotient.eq_zero_iff_mem, hI]
      exact Ideal.subset_span (Set.mem_singleton _)
    let back := Ideal.Quotient.lift J backPoly hJle
    have hdb : desc.comp back = RingHom.id _ := by
      have hq : (desc.comp back).comp (Ideal.Quotient.mk J) = Ideal.Quotient.mk J := by
        apply Polynomial.ringHom_ext'
        · apply MvPolynomial.ringHom_ext
          · intro c
            have hbc : backBase (MvPolynomial.C c) = Ideal.Quotient.mk I (MvPolynomial.C c) := by
              change (MvPolynomial.aeval _) (MvPolynomial.C c) = _
              rw [MvPolynomial.aeval_C]; rfl
            have htc : toP (MvPolynomial.C c) =
                Ideal.Quotient.mk J (Polynomial.C (MvPolynomial.C c)) := by
              change Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) (MvPolynomial.C c)) = _
              rw [MvPolynomial.aeval_C]; rfl
            change desc (Polynomial.eval₂ backBase _ (Polynomial.C (MvPolynomial.C c))) = _
            rw [Polynomial.eval₂_C, hbc]; exact htc
          · intro ij
            change desc (Polynomial.eval₂ backBase _ (Polynomial.C (MvPolynomial.X ij))) = _
            rw [Polynomial.eval₂_C]
            have hbx : backBase (MvPolynomial.X ij) =
                Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl ij)) := MvPolynomial.aeval_X _ ij
            rw [hbx]; change Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) _) = _
            rw [MvPolynomial.aeval_X]; rfl
        · change desc (Polynomial.eval₂ backBase _ Polynomial.X) = Ideal.Quotient.mk J Polynomial.X
          rw [Polynomial.eval₂_X]
          change Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) (MvPolynomial.X (Sum.inr ()))) = _
          rw [MvPolynomial.aeval_X]
      apply RingHom.ext; intro x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x;
          exact RingHom.congr_fun hq p
    have hbd : back.comp desc = RingHom.id _ := by
      have hq : (back.comp desc).comp (Ideal.Quotient.mk I) = Ideal.Quotient.mk I := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change back (Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) (MvPolynomial.C c))) = _
          rw [MvPolynomial.aeval_C]
          change Polynomial.eval₂ backBase _ (Polynomial.C (MvPolynomial.C c)) = _
          rw [Polynomial.eval₂_C]
          change (MvPolynomial.aeval _) (MvPolynomial.C c) = _
          rw [MvPolynomial.aeval_C]; rfl
        · rintro (ij | ⟨⟩)
          · change back (Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) _)) = _
            rw [MvPolynomial.aeval_X]
            change Polynomial.eval₂ backBase _ (Polynomial.C (MvPolynomial.X ij)) = _
            rw [Polynomial.eval₂_C]; exact MvPolynomial.aeval_X _ ij
          · change back (Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) _)) = _
            rw [MvPolynomial.aeval_X]
            change Polynomial.eval₂ backBase _ Polynomial.X = _
            rw [Polynomial.eval₂_X]
      apply RingHom.ext; intro x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x;
          exact RingHom.congr_fun hq p
    exact (ringEquivOfHomInv desc back hdb hbd).toMulEquiv.isDomain (Polynomial R9 ⧸ J)
  · intro K _ _ _ N _ hNunip _ hNnorm
    have htop := groupG_pts K
    exact gl3_no_normal_unipotent (N.pts K)
      (fun g u hu => hNnorm g (by simp [htop]) u hu)
      (fun u hu => hNunip K u hu)

private noncomputable def uGenSet (R : Type) [CommRing R] :
    Set (MvPolynomial (MatrixCoordIdx 3) R) :=
  {detInvPoly R,
   MvPolynomial.X (Sum.inl (0, 0)) - 1,
   MvPolynomial.X (Sum.inl (0, 1)),
   MvPolynomial.X (Sum.inl (1, 0)),
   MvPolynomial.X (Sum.inl (1, 1)) - 1,
   MvPolynomial.X (Sum.inl (2, 0)),
   MvPolynomial.X (Sum.inl (2, 1)),
   MvPolynomial.X (Sum.inl (2, 2)) - 1}

private def uMat {R : Type} [CommRing R] (y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, z; 0, 1, y; 0, 0, 1]

private lemma uMat_zero {R : Type} [CommRing R] : uMat (0 : R) 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [uMat]

private lemma uMat_mul {R : Type} [CommRing R] (y₁ z₁ y₂ z₂ : R) :
    uMat y₁ z₁ * uMat y₂ z₂ = uMat (y₁ + y₂) (z₁ + z₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [uMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def uGL {R : Type} [CommRing R] (y z : R) : GL3 R where
  val := uMat y z
  inv := uMat (-y) (-z)
  val_inv := by rw [uMat_mul]; simp [uMat_zero]
  inv_val := by rw [uMat_mul]; simp [uMat_zero]

private lemma uGL_mul {R : Type} [CommRing R] (y₁ z₁ y₂ z₂ : R) :
    uGL y₁ z₁ * uGL y₂ z₂ = uGL (y₁ + y₂) (z₁ + z₂) := by
  ext i j; simp [uGL, uMat_mul]

private lemma uGL_zero {R : Type} [CommRing R] : uGL (0 : R) 0 = 1 := by
  ext i j; simp [uGL, uMat_zero]

private lemma mem_uIdeal_iff {E : Type} [Field E] [Algebra F2 E] (g : GL3 E) :
    (∀ p ∈ Ideal.span (uGenSet F2), evalOnGL E g p = 0) ↔ ∃ y z : E, g = uGL y z := by
  rw [evalOnGL_mem_span]
  constructor
  · intro h
    refine ⟨g.1 1 2, g.1 0 2, ?_⟩
    have h00 : g.1 0 0 = 1 := sub_eq_zero.mp (by
      have hq := h (MvPolynomial.X (Sum.inl (0, 0)) - 1) (by simp [uGenSet])
      simpa [evalOnGL] using (by
          rwa [map_sub, map_one] at hq : evalOnGL E g (MvPolynomial.X (Sum.inl (0, 0))) - 1 = 0))
    have h01 : g.1 0 1 = 0 := by
      simpa [evalOnGL] using h (MvPolynomial.X (Sum.inl (0, 1))) (by simp [uGenSet])
    have h10 : g.1 1 0 = 0 := by
      simpa [evalOnGL] using h (MvPolynomial.X (Sum.inl (1, 0))) (by simp [uGenSet])
    have h11 : g.1 1 1 = 1 := sub_eq_zero.mp (by
      have hq := h (MvPolynomial.X (Sum.inl (1, 1)) - 1) (by simp [uGenSet])
      simpa [evalOnGL] using (by
          rwa [map_sub, map_one] at hq : evalOnGL E g (MvPolynomial.X (Sum.inl (1, 1))) - 1 = 0))
    have h20 : g.1 2 0 = 0 := by
      simpa [evalOnGL] using h (MvPolynomial.X (Sum.inl (2, 0))) (by simp [uGenSet])
    have h21 : g.1 2 1 = 0 := by
      simpa [evalOnGL] using h (MvPolynomial.X (Sum.inl (2, 1))) (by simp [uGenSet])
    have h22 : g.1 2 2 = 1 := sub_eq_zero.mp (by
      have hq := h (MvPolynomial.X (Sum.inl (2, 2)) - 1) (by simp [uGenSet])
      simpa [evalOnGL] using (by
          rwa [map_sub, map_one] at hq : evalOnGL E g (MvPolynomial.X (Sum.inl (2, 2))) - 1 = 0))
    ext i j; fin_cases i <;> fin_cases j <;> simp [uGL, uMat, h00, h01, h10, h11, h20, h21, h22]
  · rintro ⟨y, z, rfl⟩ q hq
    simp only [uGenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact evalOnGL_det_inv E (uGL y z)
    all_goals simp [evalOnGL, uGL, uMat]

private noncomputable def groupU : LinearAlgSubgroup F2 3 where
  ideal := Ideal.span (uGenSet F2)
  det_inv_mem := Ideal.subset_span (by simp [uGenSet, detInvPoly])
  one_mem E _ _ := (mem_uIdeal_iff 1).mpr ⟨0, 0, uGL_zero.symm⟩
  mul_mem E _ _ g h hg hh := by
    rcases (mem_uIdeal_iff g).mp hg with ⟨y₁, z₁, rfl⟩
    rcases (mem_uIdeal_iff h).mp hh with ⟨y₂, z₂, rfl⟩
    exact (mem_uIdeal_iff _).mpr ⟨y₁ + y₂, z₁ + z₂, uGL_mul _ _ _ _⟩
  inv_mem E _ _ g hg := by
    rcases (mem_uIdeal_iff g).mp hg with ⟨y, z, rfl⟩
    exact (mem_uIdeal_iff _).mpr ⟨-y, -z, by ext i j; rfl⟩

private lemma mem_groupU_iff {E : Type} [Field E] [Algebra F2 E] (g : GL3 E) :
    g ∈ groupU.pts E ↔ ∃ y z : E, g = uGL y z := mem_uIdeal_iff g

private lemma groupU_closedSub : groupU.IsClosedSubgroupOf groupG :=
  Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp [uGenSet]))

private lemma groupU_isUnipotent : groupU.IsUnipotent := by
  intro K _ _ _ u hu
  rcases (mem_groupU_iff u).mp hu with ⟨y, z, rfl⟩
  ext i j; rw [pow_succ, sq]
  fin_cases i <;> fin_cases j <;> simp [uGL, uMat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma groupU_isConnected : groupU.IsConnected := by
  intro K _ _ _
  let I : Ideal (MvPolynomial (MatrixCoordIdx 3) K) :=
    Ideal.map (MvPolynomial.map (algebraMap F2 K)) groupU.ideal
  have hI : I = Ideal.span (uGenSet K) := by
    change Ideal.map _ (Ideal.span _) = _; rw [Ideal.map_span]; congr 1; ext q
    simp only [uGenSet, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl (map_detInvPoly K)
      all_goals simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨detInvPoly F2, by simp, map_detInvPoly K⟩
      · exact ⟨MvPolynomial.X (Sum.inl (0, 0)) - 1, by simp, by simp⟩
      · exact ⟨MvPolynomial.X (Sum.inl (0, 1)), by simp, by simp⟩
      · exact ⟨MvPolynomial.X (Sum.inl (1, 0)), by simp, by simp⟩
      · exact ⟨MvPolynomial.X (Sum.inl (1, 1)) - 1, by simp, by simp⟩
      · exact ⟨MvPolynomial.X (Sum.inl (2, 0)), by simp, by simp⟩
      · exact ⟨MvPolynomial.X (Sum.inl (2, 1)), by simp, by simp⟩
      · exact ⟨MvPolynomial.X (Sum.inl (2, 2)) - 1, by simp, by simp⟩
  let varVal : MatrixCoordIdx 3 → MvPolynomial (Fin 2) K
    | Sum.inl (0, 0) => 1
    | Sum.inl (0, 1) => 0
    | Sum.inl (0, 2) => MvPolynomial.X 1
    | Sum.inl (1, 0) => 0
    | Sum.inl (1, 1) => 1
    | Sum.inl (1, 2) => MvPolynomial.X 0
    | Sum.inl (2, 0) => 0
    | Sum.inl (2, 1) => 0
    | Sum.inl (2, 2) => 1
    | Sum.inr () => 1
  let toPoly : MvPolynomial (MatrixCoordIdx 3) K →+* MvPolynomial (Fin 2) K :=
    (MvPolynomial.aeval varVal).toRingHom
  have hdet_to : toPoly (Matrix.det (genericMatrix K 3)) = 1 := by
    rw [RingHom.map_det, Matrix.det_fin_three]
    simp [toPoly, genericMatrix, varVal]
  have hle : I ≤ RingHom.ker toPoly := by
    rw [hI, Ideal.span_le]; intro q hq
    simp only [uGenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change toPoly (detInvPoly K) = 0; rw [detInvPoly, map_sub, map_mul, map_one, hdet_to];
        simp [toPoly, varVal]
    all_goals change toPoly _ = 0; simp [toPoly, varVal]
  let desc := Ideal.Quotient.lift I toPoly hle
  let back : MvPolynomial (Fin 2) K →+* (MvPolynomial (MatrixCoordIdx 3) K ⧸ I) :=
    (MvPolynomial.aeval (fun i : Fin 2 =>
      Ideal.Quotient.mk I
        (MvPolynomial.X (if i = 0 then Sum.inl (1, 2) else Sum.inl (0, 2))))).toRingHom
  have hdb : desc.comp back = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change desc ((MvPolynomial.aeval _) (MvPolynomial.C c)) = MvPolynomial.C c
      rw [MvPolynomial.aeval_C]
      change (MvPolynomial.aeval varVal) (MvPolynomial.C c) = MvPolynomial.C c
      rw [MvPolynomial.aeval_C]; rfl
    · intro i; fin_cases i <;> simp [desc, back, toPoly, varVal]
  have hbd : back.comp desc = RingHom.id _ := by
    have hmk : ∀ q ∈ uGenSet K, Ideal.Quotient.mk I q = 0 := fun q hq =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hI]; exact Ideal.subset_span hq)
    have hx00 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (0, 0))) = 1 :=
      eq_of_sub_eq_zero (by
          rw [← map_one (Ideal.Quotient.mk I), ← map_sub]; exact hmk _ (by simp [uGenSet]))
    have hx01 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (0, 1))) = 0 :=
      hmk _ (by simp [uGenSet])
    have hx10 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (1, 0))) = 0 :=
      hmk _ (by simp [uGenSet])
    have hx11 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (1, 1))) = 1 :=
      eq_of_sub_eq_zero (by
          rw [← map_one (Ideal.Quotient.mk I), ← map_sub]; exact hmk _ (by simp [uGenSet]))
    have hx20 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (2, 0))) = 0 :=
      hmk _ (by simp [uGenSet])
    have hx21 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (2, 1))) = 0 :=
      hmk _ (by simp [uGenSet])
    have hx22 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (2, 2))) = 1 :=
      eq_of_sub_eq_zero (by
          rw [← map_one (Ideal.Quotient.mk I), ← map_sub]; exact hmk _ (by simp [uGenSet]))
    have hdet1 : Ideal.Quotient.mk I (Matrix.det (genericMatrix K 3)) = 1 := by
      rw [RingHom.map_det, Matrix.det_fin_three]
      simp [genericMatrix, hx00, hx01, hx10, hx11, hx20, hx21, hx22]
    have hxt : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr ())) = 1 := by
      have := hmk _ (show detInvPoly K ∈ uGenSet K by simp [uGenSet])
      simp only [detInvPoly, map_sub, map_mul, map_one, hdet1, one_mul] at this
      exact eq_of_sub_eq_zero this
    have hq : (back.comp desc).comp (Ideal.Quotient.mk I) = Ideal.Quotient.mk I := by
      apply MvPolynomial.ringHom_ext
      · intro c
        have h1 : toPoly (MvPolynomial.C c) = MvPolynomial.C c := by
          change (MvPolynomial.aeval varVal) (MvPolynomial.C c) = _; rw [MvPolynomial.aeval_C]; rfl
        change back (toPoly (MvPolynomial.C c)) = _
        rw [h1]; change (MvPolynomial.aeval _) (MvPolynomial.C c) = _
        rw [MvPolynomial.aeval_C]; rfl
      · rintro (⟨i, j⟩ | ⟨⟩)
        · fin_cases i <;> fin_cases j <;>
            simp [desc, back, toPoly, varVal, hx00, hx01, hx10, hx11, hx20, hx21, hx22]
        · simp [desc, back, toPoly, varVal, hxt]
    apply RingHom.ext; intro x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x;
        exact RingHom.congr_fun hq p
  exact (ringEquivOfHomInv desc back hdb hbd).toMulEquiv.isDomain (MvPolynomial (Fin 2) K)

private noncomputable def charPsi : groupU.pts F2 →* ℂˣ where
  toFun u := psi0 (u.1.1 1 2)
  map_one' := by simp [psi0_zero]
  map_mul' u₁ u₂ := by
    rcases (mem_groupU_iff u₁.1).mp u₁.2 with ⟨y₁, z₁, h₁⟩
    rcases (mem_groupU_iff u₂.1).mp u₂.2 with ⟨y₂, z₂, h₂⟩
    change psi0 ((u₁.1 * u₂.1).1 1 2) = psi0 (u₁.1.1 1 2) * psi0 (u₂.1.1 1 2)
    have hmul : u₁.1 * u₂.1 = uGL (y₁ + y₂) (z₁ + z₂) := by rw [h₁, h₂, uGL_mul]
    rw [hmul, h₁, h₂]; exact psi0_add y₁ y₂

private lemma continuous_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) F2 => g.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (Units.continuous_val : Continuous
      (Units.val : Matrix.GeneralLinearGroup (Fin n) F2 → Matrix (Fin n) (Fin n) F2)))

private lemma charPsi_smoothNontrivial : IsSmoothNontrivialChar charPsi := by
  have hker : IsOpen (charPsi.ker : Set (groupU.pts F2)) := by
    have hset : (charPsi.ker : Set (groupU.pts F2)) =
        (fun u : groupU.pts F2 => u.1.1 1 2) ⁻¹' Metric.ball (0 : F2) 1 := by
      ext u
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, charPsi, MonoidHom.coe_mk, OneHom.coe_mk,
        psi0_eq_one_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
        norm_lt_one_iff_le_half]
    rw [hset]
    exact Metric.isOpen_ball.preimage ((continuous_entry 1 2).comp continuous_subtype_val)
  refine ⟨?_, hker, ?_⟩
  · rw [continuous_def]; intro S _
    rw [isOpen_iff_forall_mem_open]; intro u hu
    refine ⟨(fun x => u⁻¹ * x) ⁻¹' (charPsi.ker : Set (groupU.pts F2)), ?_,
      hker.preimage (continuous_const.mul continuous_id), by simp⟩
    intro x hx
    have hk : charPsi (u⁻¹ * x) = 1 := hx
    have hux : charPsi x = charPsi u := by
      calc charPsi x = charPsi (u * (u⁻¹ * x)) := by simp
        _ = charPsi u := by rw [map_mul, hk, mul_one]
    simpa [hux] using hu
  · refine ⟨⟨uGL 1 0, (mem_groupU_iff _).mpr ⟨1, 0, rfl⟩⟩, fun h1 => ?_⟩
    have hv : ((charPsi ⟨uGL 1 0, (mem_groupU_iff _).mpr ⟨1, 0, rfl⟩⟩ : ℂˣ) : ℂ) = 1 :=
      congrArg Units.val h1
    rw [show ((charPsi ⟨uGL 1 0, (mem_groupU_iff _).mpr ⟨1, 0, rfl⟩⟩ : ℂˣ) : ℂ) = -1 from
      psi0_one_val] at hv
    norm_num at hv

private noncomputable def mGenSet (R : Type) [CommRing R] :
    Set (MvPolynomial (MatrixCoordIdx 3) R) :=
  {detInvPoly R,
   MvPolynomial.X (Sum.inl (1, 0)),
   MvPolynomial.X (Sum.inl (2, 0)),
   MvPolynomial.X (Sum.inl (2, 1)),
   MvPolynomial.X (Sum.inl (1, 1)) - MvPolynomial.X (Sum.inl (2, 2))}

private lemma isMShape_iff {E : Type} [Field E] [Algebra F2 E] (g : GL3 E) :
    (∀ p ∈ Ideal.span (mGenSet F2), evalOnGL E g p = 0) ↔
      g.1 1 0 = 0 ∧ g.1 2 0 = 0 ∧ g.1 2 1 = 0 ∧ g.1 1 1 = g.1 2 2 := by
  rw [evalOnGL_mem_span]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, sub_eq_zero.mp ?_⟩
    · simpa [evalOnGL] using h (MvPolynomial.X (Sum.inl (1, 0))) (by simp [mGenSet])
    · simpa [evalOnGL] using h (MvPolynomial.X (Sum.inl (2, 0))) (by simp [mGenSet])
    · simpa [evalOnGL] using h (MvPolynomial.X (Sum.inl (2, 1))) (by simp [mGenSet])
    · have hq : evalOnGL E g
          (MvPolynomial.X (Sum.inl (1, 1)) : MvPolynomial (MatrixCoordIdx 3) F2) -
          evalOnGL E g (MvPolynomial.X (Sum.inl (2, 2)) : MvPolynomial (MatrixCoordIdx 3) F2) =
              0 := by
        rw [← map_sub]; exact h _ (by simp [mGenSet])
      simpa [evalOnGL] using hq
  · rintro ⟨h10, h20, h21, h11⟩ q hq
    simp only [mGenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact evalOnGL_det_inv E g
    all_goals simp [evalOnGL, h10, h20, h21, h11]

private lemma isMShape_mul {E : Type} [Field E] (g h : GL3 E)
    (hg : g.1 1 0 = 0 ∧ g.1 2 0 = 0 ∧ g.1 2 1 = 0 ∧ g.1 1 1 = g.1 2 2)
    (hh : h.1 1 0 = 0 ∧ h.1 2 0 = 0 ∧ h.1 2 1 = 0 ∧ h.1 1 1 = h.1 2 2) :
    (g * h).1 1 0 = 0 ∧ (g * h).1 2 0 = 0 ∧ (g * h).1 2 1 = 0 ∧
      (g * h).1 1 1 = (g * h).1 2 2 := by
  rcases hg with ⟨g10, g20, g21, g11⟩; rcases hh with ⟨h10, h20, h21, h11⟩
  simp [Matrix.mul_apply, Fin.sum_univ_three, g10, g20, g21, g11, h10, h20, h21, h11]

private lemma isMShape_inv {E : Type} [Field E] (g : GL3 E)
    (hg : g.1 1 0 = 0 ∧ g.1 2 0 = 0 ∧ g.1 2 1 = 0 ∧ g.1 1 1 = g.1 2 2) :
    (g⁻¹).1 1 0 = 0 ∧ (g⁻¹).1 2 0 = 0 ∧ (g⁻¹).1 2 1 = 0 ∧
      (g⁻¹).1 1 1 = (g⁻¹).1 2 2 := by
  rcases hg with ⟨g10, g20, g21, g11⟩
  have hdet : g.1 0 0 * g.1 2 2 * g.1 2 2 ≠ 0 := by
    have hd : Matrix.det g.1 = g.1 0 0 * g.1 2 2 * g.1 2 2 := by
      rw [Matrix.det_fin_three]; simp [g10, g20, g21, g11, mul_assoc]
    exact hd ▸ (gl_det_ne_zero g)
  have ha : g.1 0 0 ≠ 0 := fun h => hdet (by simp [h])
  have hd : g.1 2 2 ≠ 0 := fun h => hdet (by simp [h])
  have hmul : (g⁻¹).1 * g.1 = 1 := g.inv_val
  have i20 : (g⁻¹).1 2 0 = 0 := (mul_eq_zero.mp (by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, g10, g20] using
      congrFun (congrFun hmul 2) 0)).resolve_right ha
  have i21 : (g⁻¹).1 2 1 = 0 := (mul_eq_zero.mp (by
    have h := congrFun (congrFun hmul 2) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, i20, g11, g21, zero_mul,
        mul_zero, zero_add, add_zero] at h
    exact h)).resolve_right hd
  have i10 : (g⁻¹).1 1 0 = 0 := (mul_eq_zero.mp (by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, g10, g20] using
      congrFun (congrFun hmul 1) 0)).resolve_right ha
  have e11 : (g⁻¹).1 1 1 * g.1 2 2 = 1 := by
    have h := congrFun (congrFun hmul 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, i10, g11, g21, zero_mul,
        mul_zero, zero_add, add_zero, ↓reduceIte] at h
    exact h
  have e22 : (g⁻¹).1 2 2 * g.1 2 2 = 1 := by
    have h := congrFun (congrFun hmul 2) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, i20, i21, zero_mul,
        zero_add, ↓reduceIte] at h
    exact h
  exact ⟨i10, i20, i21, mul_right_cancel₀ hd (e11.trans e22.symm)⟩

private noncomputable def groupM : LinearAlgSubgroup F2 3 where
  ideal := Ideal.span (mGenSet F2)
  det_inv_mem := Ideal.subset_span (by simp [mGenSet, detInvPoly])
  one_mem E _ _ := (isMShape_iff 1).mpr (by simp)
  mul_mem E _ _ g h hg hh :=
    (isMShape_iff _).mpr (isMShape_mul g h ((isMShape_iff g).mp hg) ((isMShape_iff h).mp hh))
  inv_mem E _ _ g hg :=
    (isMShape_iff _).mpr (isMShape_inv g ((isMShape_iff g).mp hg))

private lemma mem_groupM_iff (g : GL3 F2) :
    g ∈ groupM.pts F2 ↔
      g.1 1 0 = 0 ∧ g.1 2 0 = 0 ∧ g.1 2 1 = 0 ∧ g.1 1 1 = g.1 2 2 := isMShape_iff g

private lemma m_conj_uGL (g : GL3 F2)
    (hg : g.1 1 0 = 0 ∧ g.1 2 0 = 0 ∧ g.1 2 1 = 0 ∧ g.1 1 1 = g.1 2 2) (y z : F2) :
    g * uGL y z * g⁻¹ = uGL y ((g.1 2 2)⁻¹ * (g.1 0 0 * z + g.1 0 1 * y)) := by
  rcases hg with ⟨g10, g20, g21, g11⟩
  have hd : g.1 2 2 ≠ 0 := fun h0 => (gl_det_ne_zero g) (by
    rw [Matrix.det_fin_three]; simp [g20, g21, h0])
  apply mul_right_cancel (b := g)
  rw [inv_mul_cancel_right]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [uGL, uMat, Matrix.mul_apply, Fin.sum_univ_three, g10, g20, g21, g11]
  · field_simp; ring
  · field_simp; ring

private lemma groupM_eq_charStabilizer :
    (groupM.pts F2 : Set (GL3 F2)) =
      charStabilizerSet (groupG.pts F2) (groupU.pts F2) charPsi := by
  ext g; constructor
  · intro hg
    have hshape := (mem_groupM_iff g).mp hg
    have hinv := isMShape_inv g hshape
    refine ⟨⟨by simp [groupG_pts], fun u hu => ?_⟩, fun u hu => ?_⟩
    · rcases (mem_groupU_iff u).mp hu with ⟨y, z, rfl⟩
      exact ⟨(mem_groupU_iff _).mpr ⟨_, _, m_conj_uGL g hshape y z⟩,
        (mem_groupU_iff _).mpr ⟨_, _, by simpa using m_conj_uGL g⁻¹ hinv y z⟩⟩
    · rcases (mem_groupU_iff u.1).mp u.2 with ⟨y, z, hEq⟩
      change psi0 ((g * u.1 * g⁻¹).1 1 2) = psi0 (u.1.1 1 2)
      have hce : g * u.1 * g⁻¹ = uGL y ((g.1 2 2)⁻¹ * (g.1 0 0 * z + g.1 0 1 * y)) := by
        rw [hEq]; exact m_conj_uGL g hshape y z
      rw [hce, hEq]; rfl
  · rintro ⟨⟨_, hnorm⟩, hstab⟩
    change g ∈ groupM.pts F2
    rw [mem_groupM_iff]
    have conj_mem : ∀ y z : F2, ∃ y' z' : F2, g.1 * uMat y z = uMat y' z' * g.1 := fun y z => by
      rcases (mem_groupU_iff _).mp (hnorm (uGL y z) ((mem_groupU_iff _).mpr ⟨y, z, rfl⟩)).1 with
        ⟨y', z', hEq⟩
      have hmul : (g * uGL y z * g⁻¹ * g).1 = (uGL y' z' * g).1 :=
        congrArg (fun x : GL3 F2 => (x * g).1) hEq
      rw [inv_mul_cancel_right] at hmul
      exact ⟨y', z', hmul⟩
    have g20 : g.1 2 0 = 0 := by
      rcases conj_mem 0 1 with ⟨_, _, hEq⟩
      simpa [uMat, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hEq 2) 2
    have g21 : g.1 2 1 = 0 := by
      rcases conj_mem 1 0 with ⟨_, _, hEq⟩
      simpa [uMat, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hEq 2) 2
    have hd : g.1 2 2 ≠ 0 := fun h0 => (gl_det_ne_zero g) (by
      rw [Matrix.det_fin_three]; simp [g20, g21, h0])
    have psi_kill : ∀ c : F2, (∀ t : F2, psi0 (c * t) = 1) → c = 0 := fun c hc => by
      by_contra hc0
      have := (psi0_eq_one_iff (c * c⁻¹)).mp (hc c⁻¹)
      rw [mul_inv_cancel₀ hc0, norm_one] at this; norm_num at this
    have hform : ∀ y z : F2, psi0 ((g.1 2 2)⁻¹ * (g.1 1 0 * z + g.1 1 1 * y) - y) = 1 := by
      intro y z
      have hu : uGL y z ∈ groupU.pts F2 := (mem_groupU_iff _).mpr ⟨y, z, rfl⟩
      have hgu := (hnorm _ hu).1
      rcases (mem_groupU_iff _).mp hgu with ⟨y', z', hEq⟩
      have hmul : g.1 * uMat y z = uMat y' z' * g.1 := by
        simpa [uGL, inv_mul_cancel_right] using congrArg (fun x : GL3 F2 => (x * g).1) hEq
      have h12 := congrFun (congrFun hmul 1) 2
      simp [uMat, Matrix.mul_apply, Fin.sum_univ_three] at h12
      have hy' : y' = (g.1 2 2)⁻¹ * (g.1 1 0 * z + g.1 1 1 * y) :=
        mul_left_cancel₀ hd (by rw [mul_inv_cancel_left₀ hd]; linear_combination -h12)
      have hs : psi0 ((g * uGL y z * g⁻¹).1 1 2) = psi0 y := hstab ⟨uGL y z, hu⟩ hgu
      rw [show (g * uGL y z * g⁻¹).1 1 2 = y' by rw [hEq]; rfl, hy'] at hs
      rw [sub_eq_add_neg, psi0_add, hs, psi0_neg, mul_inv_cancel]
    have g10 : g.1 1 0 = 0 :=
      (mul_eq_zero.mp (psi_kill _ fun z => by simpa [mul_assoc] using hform 0 z)).resolve_left
        (inv_ne_zero hd)
    have g11 : g.1 1 1 = g.1 2 2 := by
      have h1 : (g.1 2 2)⁻¹ * g.1 1 1 = 1 := sub_eq_zero.mp (psi_kill _ fun y => by
        have hf0 := hform y 0
        rwa [show (g.1 2 2)⁻¹ * (g.1 1 0 * 0 + g.1 1 1 * y) - y =
          ((g.1 2 2)⁻¹ * g.1 1 1 - 1) * y by ring] at hf0)
      calc g.1 1 1 = g.1 2 2 * ((g.1 2 2)⁻¹ * g.1 1 1) := (mul_inv_cancel_left₀ hd _).symm
        _ = g.1 2 2 := by rw [h1, mul_one]
    exact ⟨g10, g20, g21, g11⟩

private lemma groupM_isConnected : groupM.IsConnected := by
  intro K _ _ _
  let I : Ideal (MvPolynomial (MatrixCoordIdx 3) K) :=
    Ideal.map (MvPolynomial.map (algebraMap F2 K)) groupM.ideal
  have hI : I = Ideal.span (mGenSet K) := by
    change Ideal.map _ (Ideal.span _) = _; rw [Ideal.map_span]; congr 1; ext q
    simp only [mGenSet, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl (map_detInvPoly K)
      all_goals simp
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨detInvPoly F2, by simp, map_detInvPoly K⟩
      · exact ⟨MvPolynomial.X (Sum.inl (1, 0)), by simp, by simp⟩
      · exact ⟨MvPolynomial.X (Sum.inl (2, 0)), by simp, by simp⟩
      · exact ⟨MvPolynomial.X (Sum.inl (2, 1)), by simp, by simp⟩
      · exact ⟨MvPolynomial.X (Sum.inl (1, 1)) - MvPolynomial.X (Sum.inl (2, 2)),
          by simp, by simp⟩
  let R5 := MvPolynomial (Fin 5) K
  let f : R5 := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 1
  have hf : f ≠ 0 := fun h0 => by
    simpa [f] using congrArg (MvPolynomial.eval (fun _ : Fin 5 => (1 : K))) h0
  let J : Ideal (Polynomial R5) := Ideal.span {Polynomial.C f * Polynomial.X - 1}
  have hdom : IsDomain (Polynomial R5 ⧸ J) := isDomain_quot_linear_inv hf
  let varVal : MatrixCoordIdx 3 → Polynomial R5
    | Sum.inl (0, 0) => Polynomial.C (MvPolynomial.X 0)
    | Sum.inl (0, 1) => Polynomial.C (MvPolynomial.X 2)
    | Sum.inl (0, 2) => Polynomial.C (MvPolynomial.X 3)
    | Sum.inl (1, 0) => 0
    | Sum.inl (1, 1) => Polynomial.C (MvPolynomial.X 1)
    | Sum.inl (1, 2) => Polynomial.C (MvPolynomial.X 4)
    | Sum.inl (2, 0) => 0
    | Sum.inl (2, 1) => 0
    | Sum.inl (2, 2) => Polynomial.C (MvPolynomial.X 1)
    | Sum.inr () => Polynomial.X
  let toP : MvPolynomial (MatrixCoordIdx 3) K →+* (Polynomial R5 ⧸ J) :=
    (Ideal.Quotient.mk J).comp (MvPolynomial.aeval varVal).toRingHom
  have hle : I ≤ RingHom.ker toP := by
    rw [hI, Ideal.span_le]; intro q hq
    simp only [mGenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · have hdet : (MvPolynomial.aeval varVal).toRingHom (Matrix.det (genericMatrix K 3)) =
          Polynomial.C f := by
        rw [RingHom.map_det, Matrix.det_fin_three]
        simp [genericMatrix, varVal, f, ← map_mul, RingHom.mapMatrix_apply]
      change Ideal.Quotient.mk J ((MvPolynomial.aeval varVal).toRingHom (detInvPoly K)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem,
        show (MvPolynomial.aeval varVal).toRingHom (detInvPoly K) =
          Polynomial.C f * Polynomial.X - 1 by
          rw [detInvPoly, map_sub, map_mul, map_one, hdet]; simp [varVal]]
      exact Ideal.subset_span rfl
    all_goals change toP _ = 0; simp [toP, varVal]
  let desc := Ideal.Quotient.lift I toP hle
  let backIdx : Fin 5 → MatrixCoordIdx 3
    | 0 => Sum.inl (0, 0)
    | 1 => Sum.inl (2, 2)
    | 2 => Sum.inl (0, 1)
    | 3 => Sum.inl (0, 2)
    | 4 => Sum.inl (1, 2)
  let backBase : R5 →+* (MvPolynomial (MatrixCoordIdx 3) K ⧸ I) :=
    (MvPolynomial.aeval (fun i : Fin 5 =>
      Ideal.Quotient.mk I (MvPolynomial.X (backIdx i)))).toRingHom
  let backPoly : Polynomial R5 →+* (MvPolynomial (MatrixCoordIdx 3) K ⧸ I) :=
    Polynomial.eval₂RingHom backBase (Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr ())))
  have hmk : ∀ q ∈ mGenSet K, Ideal.Quotient.mk I q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hI]; exact Ideal.subset_span hq)
  have hx10 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (1, 0))) = 0 :=
    hmk _ (by simp [mGenSet])
  have hx20 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (2, 0))) = 0 :=
    hmk _ (by simp [mGenSet])
  have hx21 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (2, 1))) = 0 :=
    hmk _ (by simp [mGenSet])
  have hx11 : Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (1, 1))) =
      Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (2, 2))) :=
    eq_of_sub_eq_zero (by rw [← map_sub]; exact hmk _ (by simp [mGenSet]))
  have hJle : J ≤ RingHom.ker backPoly := by
    rw [Ideal.span_le]; rintro _ rfl
    change backPoly (Polynomial.C f * Polynomial.X - 1) = 0
    have hbf : backBase f = Ideal.Quotient.mk I (Matrix.det (genericMatrix K 3)) := by
      rw [RingHom.map_det (Ideal.Quotient.mk I), Matrix.det_fin_three]
      have b0 : backBase (MvPolynomial.X 0) = Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (0,
          0))) :=
        MvPolynomial.aeval_X _ 0
      have b1 : backBase (MvPolynomial.X 1) = Ideal.Quotient.mk I (MvPolynomial.X (Sum.inl (2,
          2))) :=
        MvPolynomial.aeval_X _ 1
      simp [f, map_mul, b0, b1, genericMatrix, RingHom.mapMatrix_apply, hx10, hx20, hx21, hx11]
    let hmkI := Ideal.Quotient.mk I
    rw [map_sub, map_mul, map_one,
      show backPoly (Polynomial.C f) = backBase f from Polynomial.eval₂_C _ _,
      show backPoly Polynomial.X = hmkI (MvPolynomial.X (Sum.inr ())) from Polynomial.eval₂_X _ _,
      hbf]
    change hmkI (Matrix.det (genericMatrix K 3)) * hmkI (MvPolynomial.X (Sum.inr ())) - hmkI 1 = 0
    rw [← map_mul hmkI, ← map_sub hmkI]
    exact hmk (detInvPoly K) (by simp [mGenSet])
  let back := Ideal.Quotient.lift J backPoly hJle
  have hdb : desc.comp back = RingHom.id _ := by
    have hq : (desc.comp back).comp (Ideal.Quotient.mk J) = Ideal.Quotient.mk J := by
      apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext
        · intro c
          change desc (Polynomial.eval₂ backBase _ (Polynomial.C (MvPolynomial.C c))) = _
          rw [Polynomial.eval₂_C]
          have hbc : backBase (MvPolynomial.C c) = Ideal.Quotient.mk I (MvPolynomial.C c) := by
            change (MvPolynomial.aeval _) (MvPolynomial.C c) = _; rw [MvPolynomial.aeval_C]; rfl
          rw [hbc]; change Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) _) = _
          rw [MvPolynomial.aeval_C]; rfl
        · intro i
          change desc (Polynomial.eval₂ backBase _ (Polynomial.C (MvPolynomial.X i))) = _
          rw [Polynomial.eval₂_C]
          have hbx : backBase (MvPolynomial.X i) =
              Ideal.Quotient.mk I (MvPolynomial.X (backIdx i)) := MvPolynomial.aeval_X _ i
          rw [hbx]; change Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) _) = _
          fin_cases i <;> (rw [MvPolynomial.aeval_X]; rfl)
      · change desc (Polynomial.eval₂ backBase _ Polynomial.X) = Ideal.Quotient.mk J Polynomial.X
        rw [Polynomial.eval₂_X]
        change Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) (MvPolynomial.X (Sum.inr ()))) = _
        rw [MvPolynomial.aeval_X]
    apply RingHom.ext; intro x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x;
        exact RingHom.congr_fun hq p
  have hbd : back.comp desc = RingHom.id _ := by
    have hq : (back.comp desc).comp (Ideal.Quotient.mk I) = Ideal.Quotient.mk I := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change back (Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) (MvPolynomial.C c))) = _
        rw [MvPolynomial.aeval_C]
        change Polynomial.eval₂ backBase _ (Polynomial.C (MvPolynomial.C c)) = _
        rw [Polynomial.eval₂_C]
        change (MvPolynomial.aeval _) (MvPolynomial.C c) = _; rw [MvPolynomial.aeval_C]; rfl
      · rintro (⟨i, j⟩ | ⟨⟩)
        · change back (Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) _)) = _
          rw [MvPolynomial.aeval_X]
          change Polynomial.eval₂ backBase _ (varVal (Sum.inl (i, j))) = _
          have hC : ∀ t : Fin 5, Polynomial.eval₂ backBase
              (Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr ())))
              (Polynomial.C (MvPolynomial.X t)) =
              Ideal.Quotient.mk I (MvPolynomial.X (backIdx t)) := fun t =>
            (Polynomial.eval₂_C _ _).trans (MvPolynomial.aeval_X _ t)
          rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
          · exact hC 0
          · exact hC 2
          · exact hC 3
          · exact (Polynomial.eval₂_zero _ _).trans hx10.symm
          · exact (hC 1).trans hx11.symm
          · exact hC 4
          · exact (Polynomial.eval₂_zero _ _).trans hx20.symm
          · exact (Polynomial.eval₂_zero _ _).trans hx21.symm
          · exact hC 1
        · change back (Ideal.Quotient.mk J ((MvPolynomial.aeval varVal) _)) = _
          rw [MvPolynomial.aeval_X]
          change Polynomial.eval₂ backBase _ Polynomial.X = _; rw [Polynomial.eval₂_X]
    apply RingHom.ext; intro x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x;
        exact RingHom.congr_fun hq p
  exact (ringEquivOfHomInv desc back hdb hbd).toMulEquiv.isDomain (Polynomial R5 ⧸ J)

private lemma groupM_isConnectedCharStabilizer :
    IsConnectedCharStabilizer groupG groupU groupM charPsi := by
  refine ⟨Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp [mGenSet])), groupM_isConnected,
    fun g hg => groupM_eq_charStabilizer ▸ hg, ?_, {1}, ?_, ?_⟩
  · convert isOpen_univ using 1; ext s
    have hs : s.1 ∈ (groupM.pts F2 : Set (GL3 F2)) := groupM_eq_charStabilizer.symm ▸ s.2
    exact ⟨fun _ => trivial, fun _ => hs⟩
  · intro t ht; rw [Finset.mem_singleton.mp ht, ← groupM_eq_charStabilizer]
    exact (groupM.pts F2).one_mem
  · intro s hs; rw [← groupM_eq_charStabilizer] at hs
    exact ⟨1, Finset.mem_singleton_self 1, s, hs, (one_mul s).symm⟩

/-! ### Section 3: The 3-dimensional cuspidal irreducible representation of `GL₃(𝔽₂)` -/

private abbrev Vec3 : Type := Fin 3 → ℂ

private noncomputable def bC : ℂ := (-1 + Complex.I * (Real.sqrt 7 : ℂ)) / 2
private noncomputable def bbC : ℂ := (-1 - Complex.I * (Real.sqrt 7 : ℂ)) / 2

private lemma bC_mul_bbC : bC * bbC = 2 := by
  have h7 : ((Real.sqrt 7 : ℂ) ^ 2) = 7 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  calc bC * bbC = (1 - Complex.I ^ 2 * (Real.sqrt 7 : ℂ) ^ 2) / 4 := by unfold bC bbC; ring
    _ = 2 := by rw [Complex.I_sq, h7]; norm_num

private lemma bC_sq : bC ^ 2 = -bC - 2 := by
  have h7 : ((Real.sqrt 7 : ℂ) ^ 2) = 7 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  calc bC ^ 2
      = (1 - 2 * Complex.I * (Real.sqrt 7 : ℂ) +
          Complex.I ^ 2 * (Real.sqrt 7 : ℂ) ^ 2) / 4 := by unfold bC; ring
    _ = -bC - 2 := by rw [Complex.I_sq, h7]; unfold bC; ring

private lemma bbC_sq : bbC ^ 2 = -bbC - 2 := by
  have h : bbC = -1 - bC := by simp [bC, bbC]; ring
  rw [h]; linear_combination bC_sq

private lemma bbC_eq : bbC = -1 - bC := by simp [bC, bbC]; ring

private def mE12 : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
private def mE02 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
private def mE01 : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 0, 0; 0, 0, 1; 0, 1, 0]
private def mS1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -1, 0; -1, 0, 0; 0, 0, -1]
private noncomputable def mS2 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -bC / 2, -bC / 2; -bbC / 2, -(1 / 2), 1 / 2; -bbC / 2, 1 / 2, -(1 / 2)]

private lemma reduce_bC {x y : ℂ}
    (h : ∃ c : ℂ, x - y = c * (bC ^ 2 + bC + 2)) : x = y := by
  rcases h with ⟨c, hc⟩
  have hz : bC ^ 2 + bC + 2 = 0 := by linear_combination bC_sq
  rw [hz, mul_zero] at hc; exact sub_eq_zero.mp hc

private lemma mS2_sq : mS2 * mS2 = 1 := by
  ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [mS2, bbC_eq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
       Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Fin.isValue,
       show ∀ (α : Type) (x : α) (t : Fin 2 → α), Matrix.vecCons x t (2 : Fin 3) = t 1 from
         fun _ _ _ => rfl, ↓reduceIte,
       show (0 : Fin 3) ≠ 1 by omega, show (0 : Fin 3) ≠ 2 by omega,
       show (1 : Fin 3) ≠ 0 by omega, show (1 : Fin 3) ≠ 2 by omega,
       show (2 : Fin 3) ≠ 0 by omega, show (2 : Fin 3) ≠ 1 by omega]
     apply sub_eq_zero.mp
     (first
       | (ring; done)
       | (ring_nf; rw [bC_sq]; ring)))

private lemma mS2_mE02_mS2 : mS2 * mE02 * mS2 = mE01 := by
  ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [mS2, mE02, mE01, bbC_eq, Matrix.mul_apply, Fin.sum_univ_three,
       Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Fin.isValue,
       show ∀ (α : Type) (x : α) (t : Fin 2 → α), Matrix.vecCons x t (2 : Fin 3) = t 1 from
         fun _ _ _ => rfl]
     apply sub_eq_zero.mp
     (first
       | (ring; done)
       | (ring_nf; rw [bC_sq]; ring)))

private lemma mS2_mE12_mS2 : mS2 * mE12 * mS2 = mE12 * mS2 * mE12 := by
  ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [mS2, mE12, bbC_eq, Matrix.mul_apply, Fin.sum_univ_three,
       Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Fin.isValue,
       show ∀ (α : Type) (x : α) (t : Fin 2 → α), Matrix.vecCons x t (2 : Fin 3) = t 1 from
         fun _ _ _ => rfl]
     apply sub_eq_zero.mp
     (first
       | (ring; done)
       | (ring_nf; rw [bC_sq]; ring)))

private lemma mS1_mS2_braid : mS2 * mS1 * mS2 = mS1 * mS2 * mS1 := by
  ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [mS2, mS1, bbC_eq, Matrix.mul_apply, Fin.sum_univ_three,
       Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Fin.isValue,
       show ∀ (α : Type) (x : α) (t : Fin 2 → α), Matrix.vecCons x t (2 : Fin 3) = t 1 from
         fun _ _ _ => rfl]
     apply sub_eq_zero.mp
     (first
       | (ring; done)
       | (ring_nf; rw [bC_sq]; ring)))

private def sigmaU (y z : ZMod 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  (if y = 0 then 1 else mE12) * (if z = 0 then 1 else mE02)

private lemma sigmaU_add (y₁ z₁ y₂ z₂ : ZMod 2) :
    sigmaU (y₁ + y₂) (z₁ + z₂) = sigmaU y₁ z₁ * sigmaU y₂ z₂ := by
  have p12 : ∀ a b : ZMod 2,
      (if a + b = 0 then (1 : Matrix (Fin 3) (Fin 3) ℂ) else mE12) =
        (if a = 0 then 1 else mE12) * (if b = 0 then 1 else mE12) := fun a b => by
    have hsq : mE12 * mE12 = 1 := by
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl
          | rfl <;> simp [mE12, Matrix.mul_apply, Fin.sum_univ_three]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [show (1 + 1 : ZMod 2) = 0 from rfl, hsq]
  have p02 : ∀ a b : ZMod 2,
      (if a + b = 0 then (1 : Matrix (Fin 3) (Fin 3) ℂ) else mE02) =
        (if a = 0 then 1 else mE02) * (if b = 0 then 1 else mE02) := fun a b => by
    have hsq : mE02 * mE02 = 1 := by
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl
          | rfl <;> simp [mE02, Matrix.mul_apply, Fin.sum_univ_three]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [show (1 + 1 : ZMod 2) = 0 from rfl, hsq]
  have hcm : ∀ a b : ZMod 2,
      (if a = 0 then (1 : Matrix (Fin 3) (Fin 3) ℂ) else mE02) *
        (if b = 0 then 1 else mE12) =
        (if b = 0 then 1 else mE12) * (if a = 0 then 1 else mE02) := fun a b => by
    have hc : mE02 * mE12 = mE12 * mE02 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mE12, mE02, Matrix.mul_apply, Fin.sum_univ_three]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [hc]
  simp only [sigmaU, p12, p02]
  calc ((if y₁ = 0 then 1 else mE12) * (if y₂ = 0 then 1 else mE12)) *
        ((if z₁ = 0 then 1 else mE02) * (if z₂ = 0 then 1 else mE02))
      = (if y₁ = 0 then 1 else mE12) *
          ((if y₂ = 0 then 1 else mE12) * (if z₁ = 0 then 1 else mE02)) *
          (if z₂ = 0 then 1 else mE02) := by simp [mul_assoc]
    _ = _ := by rw [← hcm z₁ y₂]; simp [mul_assoc]

private def sigmaGL2 (a00 a01 a10 a11 : ZMod 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  if a10 = 0 then
    if a01 = 0 then 1 else mE01
  else
    (if a00 = 0 then 1 else mE01) * mS1 * (if a11 = 0 then 1 else mE01)

private lemma gl2_f2_cases {a00 a01 a10 a11 : ZMod 2} (h : a00 * a11 + a01 * a10 = 1) :
    (a00 = 1 ∧ a01 = 0 ∧ a10 = 0 ∧ a11 = 1) ∨
    (a00 = 1 ∧ a01 = 1 ∧ a10 = 0 ∧ a11 = 1) ∨
    (a00 = 0 ∧ a01 = 1 ∧ a10 = 1 ∧ a11 = 0) ∨
    (a00 = 1 ∧ a01 = 1 ∧ a10 = 1 ∧ a11 = 0) ∨
    (a00 = 0 ∧ a01 = 1 ∧ a10 = 1 ∧ a11 = 1) ∨
    (a00 = 1 ∧ a01 = 0 ∧ a10 = 1 ∧ a11 = 1) := by
  rcases zmod2_cases a00 with rfl | rfl <;> rcases zmod2_cases a01 with rfl | rfl <;>
    rcases zmod2_cases a10 with rfl | rfl <;> rcases zmod2_cases a11 with rfl | rfl <;>
    simp_all

private lemma sigmaGL2_mul (a00 a01 a10 a11 b00 b01 b10 b11 : ZMod 2)
    (ha : a00 * a11 + a01 * a10 = 1) (hb : b00 * b11 + b01 * b10 = 1) :
    sigmaGL2 (a00 * b00 + a01 * b10) (a00 * b01 + a01 * b11)
      (a10 * b00 + a11 * b10) (a10 * b01 + a11 * b11) =
      sigmaGL2 a00 a01 a10 a11 * sigmaGL2 b00 b01 b10 b11 := by
  have e_sq : mE01 * mE01 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl
        | rfl <;> simp [mE01, Matrix.mul_apply, Fin.sum_univ_three]
  have s_sq : mS1 * mS1 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl
        | rfl <;> simp [mS1, Matrix.mul_apply, Fin.sum_univ_three]
  have br : mS1 * mE01 * mS1 = mE01 * mS1 * mE01 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mE01, mS1, Matrix.mul_apply, Fin.sum_univ_three]
  have br1 : mS1 * (mE01 * mS1) = mE01 * (mS1 * mE01) := by simpa [mul_assoc] using br
  have br2 : mE01 * (mS1 * (mE01 * mS1)) = mS1 * mE01 := by
    rw [br1, ← mul_assoc mE01 mE01, e_sq, one_mul]
  have br3 : mS1 * (mE01 * (mS1 * mE01)) = mE01 * mS1 := by
    calc mS1 * (mE01 * (mS1 * mE01)) = mS1 * (mS1 * (mE01 * mS1)) := by rw [← br1]
      _ = (mS1 * mS1) * (mE01 * mS1) := by rw [mul_assoc]
      _ = mE01 * mS1 := by rw [s_sq, one_mul]
  have e_can : ∀ X : Matrix (Fin 3) (Fin 3) ℂ, mE01 * (mE01 * X) = X := fun X => by
    rw [← mul_assoc, e_sq, one_mul]
  have s_can : ∀ X : Matrix (Fin 3) (Fin 3) ℂ, mS1 * (mS1 * X) = X := fun X => by
    rw [← mul_assoc, s_sq, one_mul]
  have br4 : ∀ X : Matrix (Fin 3) (Fin 3) ℂ, mS1 * (mE01 * (mS1 * X)) =
      mE01 * (mS1 * (mE01 * X)) := fun X => by
    calc mS1 * (mE01 * (mS1 * X)) = (mS1 * mE01 * mS1) * X := by simp [mul_assoc]
      _ = mE01 * (mS1 * (mE01 * X)) := by rw [br]; simp [mul_assoc]
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases gl2_f2_cases ha with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  (rcases gl2_f2_cases hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    (dsimp only [sigmaGL2]; simp only [h11, one_ne_zero, ↓reduceIte, mul_one, one_mul, mul_zero,
        add_zero, zero_add, mul_assoc, e_sq, s_sq, e_can, s_can, br1, br3]))

private def sigmaP (p : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) ℂ :=
  sigmaGL2 (p 0 0) (p 0 1) (p 1 0) (p 1 1) *
    sigmaU (p 0 0 * p 1 2 + p 1 0 * p 0 2) (p 1 1 * p 0 2 + p 0 1 * p 1 2)

private lemma isP21_det {p : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hp : p 2 0 = 0 ∧ p 2 1 = 0 ∧ p 2 2 = 1) (hd : Matrix.det p = 1) :
    p 0 0 * p 1 1 + p 0 1 * p 1 0 = 1 := by
  rcases hp with ⟨h20, h21, h22⟩
  rw [Matrix.det_fin_three] at hd
  simp only [h20, h21, h22, mul_one, mul_zero, add_zero, sub_zero] at hd
  calc p 0 0 * p 1 1 + p 0 1 * p 1 0
      = p 0 0 * p 1 1 - p 0 1 * p 1 0 + 2 * (p 0 1 * p 1 0) := by ring
    _ = 1 := by rw [hd, show (2 : ZMod 2) = 0 from rfl]; ring

private lemma zmod2_det_unit (g : GL3 (ZMod 2)) : Matrix.det g.1 = 1 := by
  have h := (gl_det_ne_zero g)
  generalize hd : Matrix.det g.1 = d at h
  fin_cases d
  · exact False.elim (h rfl)
  · rfl

private lemma zmod2_poly_check (a00 a01 a10 a11 b00 b01 b10 b11 a02 a12 b02 b12 : ZMod 2)
    (ha : a00 * a11 + a01 * a10 = 1) :
    (b10 * (a11 * a02 + a01 * a12) + b00 * (a00 * a12 + a10 * a02) +
        (b00 * b12 + b10 * b02) =
      (a00 * b00 + a01 * b10) * (a10 * b02 + a11 * b12 + a12) +
        (a10 * b00 + a11 * b10) * (a00 * b02 + a01 * b12 + a02)) ∧
    (b11 * (a11 * a02 + a01 * a12) + b01 * (a00 * a12 + a10 * a02) +
        (b11 * b02 + b01 * b12) =
      (a10 * b01 + a11 * b11) * (a00 * b02 + a01 * b12 + a02) +
        (a00 * b01 + a01 * b11) * (a10 * b02 + a11 * b12 + a12)) := by
  have h1 : ∀ lhs rhs : ZMod 2, lhs = rhs ↔ lhs - rhs = 0 := fun _ _ => sub_eq_zero.symm
  rcases gl2_f2_cases ha with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    (constructor <;> (rw [h1]; (first | (ring; done) |
       (ring_nf; simp only [show (2 : ZMod 2) = 0 from rfl]; ring))))

private lemma sigmaP_mul {p q : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hp : p 2 0 = 0 ∧ p 2 1 = 0 ∧ p 2 2 = 1) (hdp : Matrix.det p = 1)
    (hq : q 2 0 = 0 ∧ q 2 1 = 0 ∧ q 2 2 = 1) (hdq : Matrix.det q = 1) :
    sigmaP (p * q) = sigmaP p * sigmaP q := by
  have hp2 := isP21_det hp hdp
  have hq2 := isP21_det hq hdq
  have ⟨hyp, hzp⟩ := zmod2_poly_check (p 0 0) (p 0 1) (p 1 0) (p 1 1)
    (q 0 0) (q 0 1) (q 1 0) (q 1 1) (p 0 2) (p 1 2) (q 0 2) (q 1 2) hp2
  rcases hp with ⟨p20, p21, p22⟩; rcases hq with ⟨q20, q21, q22⟩
  let yp : ZMod 2 := p 0 0 * p 1 2 + p 1 0 * p 0 2
  let zp : ZMod 2 := p 1 1 * p 0 2 + p 0 1 * p 1 2
  have hgl : sigmaGL2 ((p * q) 0 0) ((p * q) 0 1) ((p * q) 1 0) ((p * q) 1 1) =
      sigmaGL2 (p 0 0) (p 0 1) (p 1 0) (p 1 1) *
        sigmaGL2 (q 0 0) (q 0 1) (q 1 0) (q 1 1) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, p20, p21, q20, q21] using
      sigmaGL2_mul _ _ _ _ _ _ _ _ hp2 hq2
  have hcomm : ∀ (b00 b01 b10 b11 u v : ZMod 2), b00 * b11 + b01 * b10 = 1 →
      sigmaGL2 b00 b01 b10 b11 * sigmaU (b10 * v + b00 * u) (b11 * v + b01 * u) =
        sigmaU u v * sigmaGL2 b00 b01 b10 b11 := by
    have c1 : mE01 * mE12 = mE12 * (mE02 * mE01) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mE01, mE12, mE02, Matrix.mul_apply, Fin.sum_univ_three]
    have c2 : mE01 * mE02 = mE02 * mE01 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mE01, mE02, Matrix.mul_apply, Fin.sum_univ_three]
    have c3 : mS1 * mE12 = mE02 * mS1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mS1, mE12, mE02, Matrix.mul_apply, Fin.sum_univ_three]
    have c4 : mS1 * mE02 = mE12 * mS1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mS1, mE12, mE02, Matrix.mul_apply, Fin.sum_univ_three]
    have c5 : mE12 * mE02 = mE02 * mE12 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mE12, mE02, Matrix.mul_apply, Fin.sum_univ_three]
    have s02 : mE02 * mE02 = 1 := by
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl
          | rfl <;> simp [mE02, Matrix.mul_apply, Fin.sum_univ_three]
    have cE : ∀ u v : ZMod 2, mE01 * sigmaU u (v + u) = sigmaU u v * mE01 := fun u v => by
      rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
      · simp [sigmaU]
      · simp [sigmaU, c2]
      · simp only [sigmaU, one_ne_zero, ↓reduceIte, mul_one, zero_add]
        ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;>
          simp [mE01, mE12, mE02, Matrix.mul_apply, Fin.sum_univ_three]
      · simp only [sigmaU, one_ne_zero, ↓reduceIte, mul_one, show (1 + 1 : ZMod 2) = 0 from rfl]
        rw [c1, mul_assoc]
    have cS : ∀ u v : ZMod 2, mS1 * sigmaU v u = sigmaU u v * mS1 := fun u v => by
      rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
      · simp [sigmaU]
      · simp [sigmaU, c3]
      · simp [sigmaU, c4]
      · simp only [sigmaU, one_ne_zero, ↓reduceIte]
        rw [← mul_assoc, c3, mul_assoc, c4, ← mul_assoc, ← c5, mul_assoc]
    intro b00 b01 b10 b11 u v hb
    rcases gl2_f2_cases hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · simp [sigmaGL2]
    · simpa [sigmaGL2] using cE u v
    · simpa [sigmaGL2] using cS u v
    · simp only [sigmaGL2, one_ne_zero, ↓reduceIte, mul_one, one_mul, zero_mul, zero_add]
      rw [mul_assoc, cS u (v + u), ← mul_assoc, cE u v, mul_assoc]
    · simp only [sigmaGL2, one_ne_zero, ↓reduceIte, one_mul, zero_mul, add_zero]
      rw [mul_assoc, add_comm v u, cE v u, ← mul_assoc, cS u v, mul_assoc]
    · simp only [sigmaGL2, one_ne_zero, ↓reduceIte, one_mul, zero_mul, add_zero]
      have hv : sigmaU (v + u) v = sigmaU (v + u) (u + (v + u)) := by
        congr 1; rw [add_comm v u, ← add_assoc, zmod2_add_self, zero_add]
      calc (mE01 * mS1 * mE01) * sigmaU (v + u) v
          = (mE01 * mS1) * (mE01 * sigmaU (v + u) (u + (v + u))) := by rw [hv, mul_assoc]
        _ = mE01 * (mS1 * sigmaU (v + u) u) * mE01 := by rw [cE (v + u) u]; simp only [mul_assoc]
        _ = (mE01 * sigmaU u (v + u)) * (mS1 * mE01) := by rw [cS u (v + u)]; simp only [mul_assoc]
        _ = sigmaU u v * (mE01 * mS1 * mE01) := by rw [cE u v]; simp only [mul_assoc]
  have hy' : (p * q) 0 0 * (p * q) 1 2 + (p * q) 1 0 * (p * q) 0 2 =
      (q 1 0 * zp + q 0 0 * yp) + (q 0 0 * q 1 2 + q 1 0 * q 0 2) := by
    simpa [yp, zp, Matrix.mul_apply, Fin.sum_univ_three, p20, p21, p22, q20, q21, q22] using
      hyp.symm
  have hz' : (p * q) 1 1 * (p * q) 0 2 + (p * q) 0 1 * (p * q) 1 2 =
      (q 1 1 * zp + q 0 1 * yp) + (q 1 1 * q 0 2 + q 0 1 * q 1 2) := by
    simpa [yp, zp, Matrix.mul_apply, Fin.sum_univ_three, p20, p21, p22, q20, q21, q22] using
      hzp.symm
  unfold sigmaP
  rw [hgl, hy', hz', sigmaU_add]
  set A := sigmaGL2 (p 0 0) (p 0 1) (p 1 0) (p 1 1)
  set B := sigmaGL2 (q 0 0) (q 0 1) (q 1 0) (q 1 1)
  set U1 := sigmaU (q 1 0 * zp + q 0 0 * yp) (q 1 1 * zp + q 0 1 * yp)
  set U2 := sigmaU (q 0 0 * q 1 2 + q 1 0 * q 0 2) (q 1 1 * q 0 2 + q 0 1 * q 1 2)
  have hBU : B * U1 = sigmaU yp zp * B := hcomm (q 0 0) (q 0 1) (q 1 0) (q 1 1) yp zp hq2
  calc (A * B) * (U1 * U2) = A * (B * U1) * U2 := by simp only [mul_assoc]
    _ = (A * sigmaU yp zp) * (B * U2) := by rw [hBU]; simp only [mul_assoc]

private def f2S1 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
private def f2S2 : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
private def f2E01 (c : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, c, 0; 0, 1, 0; 0, 0, 1]
private def f2E02 (c : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, c; 0, 1, 0; 0, 0, 1]
private def f2E12 (c : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 1, c; 0, 0, 1]

private noncomputable def sigmaMat (g : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  if g 2 0 = 0 then
    if g 2 1 = 0 then
      sigmaP g
    else
      sigmaP (g * f2E12 (g 2 2) * f2S2) * mS2 * (if g 2 2 = 0 then 1 else mE12)
  else
    sigmaP (g * f2E02 (g 2 2) * f2E01 (g 2 1) * f2S1 * f2S2) *
      mS2 * mS1 * (if g 2 1 = 0 then 1 else mE01) * (if g 2 2 = 0 then 1 else mE02)

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl

private lemma sigmaMat_left_P {p g : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hp : p 2 0 = 0 ∧ p 2 1 = 0 ∧ p 2 2 = 1) (hdp : Matrix.det p = 1)
    (hdg : Matrix.det g = 1) :
    sigmaMat (p * g) = sigmaP p * sigmaMat g := by
  have row2 : ∀ j : Fin 3, (p * g) 2 j = g 2 j := fun j => by
    simp [Matrix.mul_apply, Fin.sum_univ_three, hp.1, hp.2.1, hp.2.2]
  have zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := fun x => by
    rcases zmod2_cases x with rfl | rfl <;> rfl
  unfold sigmaMat
  simp only [row2]
  by_cases h20 : g 2 0 = 0
  · rw [if_pos h20, if_pos h20]
    by_cases h21 : g 2 1 = 0
    · rw [if_pos h21, if_pos h21]
      have h22 : g 2 2 = 1 := zmod2_eq_one_of_ne_zero fun h0 =>
        one_ne_zero (hdg.symm.trans (by rw [Matrix.det_fin_three]; simp [h20, h21, h0]))
      exact sigmaP_mul hp hdp ⟨h20, h21, h22⟩ hdg
    · rw [if_neg h21, if_neg h21]
      have g21 : g 2 1 = 1 := zmod2_eq_one_of_ne_zero h21
      let q : Matrix (Fin 3) (Fin 3) (ZMod 2) := g * f2E12 (g 2 2) * f2S2
      have hq : q 2 0 = 0 ∧ q 2 1 = 0 ∧ q 2 2 = 1 := by
        have hq' : ∀ c : ZMod 2, (g * f2E12 c * f2S2) 2 0 = g 2 0 ∧
            (g * f2E12 c * f2S2) 2 1 = g 2 1 * c + g 2 2 ∧
            (g * f2E12 c * f2S2) 2 2 = g 2 1 := fun c => by
          refine ⟨?_, ?_, ?_⟩ <;> simp [f2E12, f2S2, Matrix.mul_apply, Fin.sum_univ_three]
        rcases hq' (g 2 2) with ⟨e0, e1, e2⟩
        exact ⟨e0.trans h20, e1.trans (by rw [g21, one_mul, zmod2_add_self]), e2.trans g21⟩
      have d1 : ∀ c, Matrix.det (f2E12 c) = 1 := fun c => by
        rcases zmod2_cases c with rfl | rfl <;> simp [f2E12, Matrix.det_fin_three]
      have hdq : Matrix.det q = 1 := by
        simp [q, Matrix.det_mul, hdg, d1, f2S2, Matrix.det_fin_three]
      have hassoc : p * g * f2E12 (g 2 2) * f2S2 = p * q := by
        dsimp only [q]; simp only [mul_assoc]
      rw [hassoc, sigmaP_mul hp hdp hq hdq]; simp only [q, mul_assoc]
  · rw [if_neg h20, if_neg h20]
    have g20 : g 2 0 = 1 := zmod2_eq_one_of_ne_zero h20
    let q : Matrix (Fin 3) (Fin 3) (ZMod 2) := g * f2E02 (g 2 2) * f2E01 (g 2 1) * f2S1 * f2S2
    have hq : q 2 0 = 0 ∧ q 2 1 = 0 ∧ q 2 2 = 1 := by
      have hq' : ∀ c1 c2 : ZMod 2,
          (g * f2E02 c2 * f2E01 c1 * f2S1 * f2S2) 2 0 = g 2 0 * c1 + g 2 1 ∧
          (g * f2E02 c2 * f2E01 c1 * f2S1 * f2S2) 2 1 = g 2 0 * c2 + g 2 2 ∧
          (g * f2E02 c2 * f2E01 c1 * f2S1 * f2S2) 2 2 = g 2 0 := fun c1 c2 => by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [f2E02, f2E01, f2S1, f2S2, Matrix.mul_apply, Fin.sum_univ_three]
      rcases hq' (g 2 1) (g 2 2) with ⟨e0, e1, e2⟩
      exact ⟨e0.trans (by rw [g20, one_mul, zmod2_add_self]),
             e1.trans (by rw [g20, one_mul, zmod2_add_self]), e2.trans g20⟩
    have d02 : ∀ c, Matrix.det (f2E02 c) = 1 := fun c => by
      rcases zmod2_cases c with rfl | rfl <;> simp [f2E02, Matrix.det_fin_three]
    have d01 : ∀ c, Matrix.det (f2E01 c) = 1 := fun c => by
      rcases zmod2_cases c with rfl | rfl <;> simp [f2E01, Matrix.det_fin_three]
    have hdq : Matrix.det q = 1 := by
      simp [q, Matrix.det_mul, hdg, d02, d01, f2S1, f2S2, Matrix.det_fin_three]
    have hassoc : p * g * f2E02 (g 2 2) * f2E01 (g 2 1) * f2S1 * f2S2 = p * q := by
      dsimp only [q]; simp only [mul_assoc]
    rw [hassoc, sigmaP_mul hp hdp hq hdq]; simp only [q, mul_assoc]

private lemma sigmaMat_one : sigmaMat 1 = 1 := by simp [sigmaMat, sigmaP, sigmaGL2, sigmaU]

private lemma sigmaMat_of_P {p : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hp : p 2 0 = 0 ∧ p 2 1 = 0 ∧ p 2 2 = 1) : sigmaMat p = sigmaP p := by
  simp [sigmaMat, hp.1, hp.2.1]

private lemma sigmaMat_decomp (g : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hdg : Matrix.det g = 1) :
    (∃ p, (p 2 0 = 0 ∧ p 2 1 = 0 ∧ p 2 2 = 1) ∧ Matrix.det p = 1 ∧ g = p) ∨
    (∃ (p : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c : ZMod 2), (p 2 0 = 0 ∧ p 2 1 = 0 ∧ p 2 2 = 1) ∧
        Matrix.det p = 1 ∧
      g = p * (f2S2 * f2E12 c)) ∨
    (∃ (p : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c₁ c₂ : ZMod 2), (p 2 0 = 0 ∧ p 2 1 = 0 ∧ p 2 2 =
        1) ∧ Matrix.det p = 1 ∧
      g = p * (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂)) := by
  have zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
  by_cases h20 : g 2 0 = 0
  · by_cases h21 : g 2 1 = 0
    · left
      exact ⟨g, ⟨h20, h21, zmod2_eq_one_of_ne_zero fun h0 => one_ne_zero (hdg.symm.trans (by
          rw [Matrix.det_fin_three]; simp [h20, h21, h0]))⟩, hdg, rfl⟩
    · right; left
      have g21 := zmod2_eq_one_of_ne_zero h21
      have d1 : ∀ c, Matrix.det (f2E12 c) = 1 := fun c => by
        rcases zmod2_cases c with rfl | rfl <;> simp [f2E12, Matrix.det_fin_three]
      have hinv : ∀ c, f2E12 c * (f2S2 * (f2S2 * f2E12 c)) = 1 := fun c => by
        rcases zmod2_cases c with rfl | rfl <;> (ext i j; fin_cases i <;> fin_cases j <;>
          simp [f2E12, f2S2, Matrix.mul_apply, Fin.sum_univ_three, zmod2_add_self])
      refine ⟨g * f2E12 (g 2 2) * f2S2, g 2 2, ?_, ?_, by simp [mul_assoc, hinv]⟩
      · rcases zmod2_cases (g 2 2) with h22 | h22 <;> simp [f2E12, f2S2, Matrix.mul_apply,
          Fin.sum_univ_three, h20, g21, h22, zmod2_add_self]
      · simp [Matrix.det_mul, hdg, d1, f2S2, Matrix.det_fin_three]
  · right; right
    have g20 := zmod2_eq_one_of_ne_zero h20
    have d02 : ∀ c, Matrix.det (f2E02 c) = 1 := fun c => by
      rcases zmod2_cases c with rfl | rfl <;> simp [f2E02, Matrix.det_fin_three]
    have d01 : ∀ c, Matrix.det (f2E01 c) = 1 := fun c => by
      rcases zmod2_cases c with rfl | rfl <;> simp [f2E01, Matrix.det_fin_three]
    have hinv : ∀ c₁ c₂, f2E02 c₂ * (f2E01 c₁ * (f2S1 * (f2S2 *
        (f2S2 * (f2S1 * (f2E01 c₁ * f2E02 c₂)))))) = 1 := fun c₁ c₂ => by
      rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [f2E02, f2E01, f2S1, f2S2, Matrix.mul_apply, Fin.sum_univ_three, zmod2_add_self])
    refine ⟨g * f2E02 (g 2 2) * f2E01 (g 2 1) * f2S1 * f2S2, g 2 1, g 2 2, ?_, ?_,
      by simp [mul_assoc, hinv]⟩
    · rcases zmod2_cases (g 2 1) with h21 | h21 <;> rcases zmod2_cases (g 2 2) with h22 | h22 <;>
        simp [f2E02, f2E01, f2S1, f2S2, Matrix.mul_apply, Fin.sum_univ_three, g20, h21, h22,
        zmod2_add_self]
    · simp [Matrix.det_mul, hdg, d02, d01, f2S1, f2S2, Matrix.det_fin_three]

private lemma sigmaMat_coset1 (c : ZMod 2) :
    sigmaMat (f2S2 * f2E12 c) = mS2 * (if c = 0 then 1 else mE12) := by
  have h0 : (f2S2 * f2E12 c) 2 0 = 0 := by
    simp [f2S2, f2E12, Matrix.mul_apply, Fin.sum_univ_three]
  have h1 : (f2S2 * f2E12 c) 2 1 = 1 := by
    simp [f2S2, f2E12, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : (f2S2 * f2E12 c) 2 2 = c := by
    simp [f2S2, f2E12, Matrix.mul_apply, Fin.sum_univ_three]
  have hp : f2S2 * f2E12 c * f2E12 c * f2S2 = 1 := by
    rcases zmod2_cases c with rfl | rfl <;>
      (ext i j
       rcases fin3_cases i with rfl | rfl | rfl <;>
         rcases fin3_cases j with rfl | rfl | rfl <;>
           (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
            simp only [Matrix.mul_apply, Fin.sum_univ_three]
            dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
            rfl))
  simp [sigmaMat, h0, h1, h2, hp, sigmaP, sigmaGL2, sigmaU]

private lemma sigmaMat_coset2 (c₁ c₂ : ZMod 2) :
    sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂) =
      mS2 * mS1 * (if c₁ = 0 then 1 else mE01) * (if c₂ = 0 then 1 else mE02) := by
  set r := f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂
  have h0 : r 2 0 = 1 := by
    rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl <;> rfl
  have h1 : r 2 1 = c₁ := by
    rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl <;> rfl
  have h2 : r 2 2 = c₂ := by
    rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl <;> rfl
  have hp : r * f2E02 c₂ * f2E01 c₁ * f2S1 * f2S2 = 1 := by
    rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
      simp [r, f2S2, f2S1, f2E01, f2E02, Matrix.mul_apply, Fin.sum_univ_three, zmod2_add_self])
  simp [sigmaMat, h0, h1, h2, hp, sigmaP, sigmaGL2, sigmaU]

private lemma mS2_mE02 : mS2 * mE02 = mE01 * mS2 := by
  calc mS2 * mE02 = (mS2 * mE02 * mS2) * mS2 := by simp [mul_assoc, mS2_sq]
    _ = mE01 * mS2 := by rw [mS2_mE02_mS2]

private lemma mS2_mE01 : mS2 * mE01 = mE02 * mS2 := by
  calc mS2 * mE01 = mS2 * (mS2 * mE02 * mS2) := by rw [mS2_mE02_mS2]
    _ = mE02 * mS2 := by simp [← mul_assoc, mS2_sq]

private lemma sigmaMat_rgen_E12 :
    (∀ c : ZMod 2, sigmaMat (f2S2 * f2E12 c * (f2E12 1)) = sigmaMat (f2S2 * f2E12 c) * mE12) ∧
    (∀ c₁ c₂ : ZMod 2, sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂ * (f2E12 1)) =
      sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂) * mE12) := by
  have pE01 : (f2E01 1 2 0 = 0 ∧ f2E01 1 2 1 = 0 ∧ f2E01 1 2 2 = 1) ∧ Matrix.det (f2E01 1) = 1 :=
    by simp [f2E01, Matrix.det_fin_three]
  have pE02 : (f2E02 1 2 0 = 0 ∧ f2E02 1 2 1 = 0 ∧ f2E02 1 2 2 = 1) ∧ Matrix.det (f2E02 1) = 1 :=
    by simp [f2E02, Matrix.det_fin_three]
  have pE12 : (f2E12 1 2 0 = 0 ∧ f2E12 1 2 1 = 0 ∧ f2E12 1 2 2 = 1) ∧ Matrix.det (f2E12 1) = 1 :=
    by simp [f2E12, Matrix.det_fin_three]
  have pS1 : (f2S1 2 0 = 0 ∧ f2S1 2 1 = 0 ∧ f2S1 2 2 = 1) ∧ Matrix.det f2S1 = 1 :=
    by simp [f2S1, Matrix.det_fin_three]
  have sp12 : sigmaP (f2E12 1) = mE12 := by simp [sigmaP, f2E12, sigmaGL2, sigmaU]
  have sp02 : sigmaP (f2E02 1) = mE02 := by simp [sigmaP, f2E02, sigmaGL2, sigmaU]
  have sp01 : sigmaP (f2E01 1) = mE01 := by simp [sigmaP, f2E01, sigmaGL2, sigmaU]
  have spS1 : sigmaP f2S1 = mS1 := by simp [sigmaP, f2S1, sigmaGL2, sigmaU]
  have hdS2 : Matrix.det f2S2 = 1 := by simp [f2S2, Matrix.det_fin_three]
  have hd1 : ∀ c, Matrix.det (f2S2 * f2E12 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [Matrix.det_mul, hdS2, f2E12, Matrix.det_fin_three]
  have hd2 : ∀ c₁ c₂, Matrix.det (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂) = 1 := fun c₁ c₂ => by
    have d1 : Matrix.det (f2E01 c₁) = 1 := by
      rcases zmod2_cases c₁ with rfl | rfl <;> simp [f2E01, Matrix.det_fin_three]
    have d2 : Matrix.det (f2E02 c₂) = 1 := by
      rcases zmod2_cases c₂ with rfl | rfl <;> simp [f2E02, Matrix.det_fin_three]
    simp [Matrix.det_mul, hdS2, pS1.2, d1, d2]
  have mE12_sq : mE12 * mE12 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE12, Matrix.mul_apply, Fin.sum_univ_three]
  have mE02_sq : mE02 * mE02 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE02, Matrix.mul_apply, Fin.sum_univ_three]
  have mE01_sq : mE01 * mE01 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE01, Matrix.mul_apply, Fin.sum_univ_three]
  have mS1_sq : mS1 * mS1 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, Matrix.mul_apply, Fin.sum_univ_three]
  have mE01_mE02 : mE01 * mE02 = mE02 * mE01 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE01, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mE12_mE02 : mE12 * mE02 = mE02 * mE12 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mS1_mE12 : mS1 * mE12 = mE02 * mS1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mS1_mE02 : mS1 * mE02 = mE12 * mS1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · intro c; rcases zmod2_cases c with rfl | rfl
    · rw [show f2S2 * f2E12 0 * f2E12 1 = f2S2 * f2E12 1 by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_coset1 1, sigmaMat_coset1 0]; simp
    · rw [show f2S2 * f2E12 1 * f2E12 1 = f2S2 * f2E12 0 by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_coset1 0, sigmaMat_coset1 1]; simp [mul_assoc, mE12_sq]
  · intro c₁ c₂; rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl
    · rw [show f2S2 * f2S1 * f2E01 0 * f2E02 0 * f2E12 1 =
          f2E01 1 * (f2S2 * f2S1 * f2E01 0 * f2E02 0) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P pE01.1 pE01.2 (hd2 0 0), sp01, sigmaMat_coset2 0 0]
      simp only [↓reduceIte, mul_one]
      rw [← mul_assoc, ← mS2_mE02, mul_assoc, ← mS1_mE12, mul_assoc]
    · rw [show f2S2 * f2S1 * f2E01 0 * f2E02 1 * f2E12 1 =
          f2E01 1 * (f2S2 * f2S1 * f2E01 0 * f2E02 1) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P pE01.1 pE01.2 (hd2 0 1), sp01, sigmaMat_coset2 0 1]
      simp only [↓reduceIte, one_ne_zero, mul_one]
      calc mE01 * (mS2 * mS1 * mE02)
          = (mE01 * mS2) * mS1 * mE02 := by simp [mul_assoc]
        _ = mS2 * (mE02 * mS1) * mE02 := by rw [← mS2_mE02]; simp [mul_assoc]
        _ = mS2 * mS1 * mE02 * mE12 := by rw [← mS1_mE12]; simp [mul_assoc, mE12_mE02]
    · rw [show f2S2 * f2S1 * f2E01 1 * f2E02 0 * f2E12 1 =
          f2E01 1 * (f2S2 * f2S1 * f2E01 1 * f2E02 1) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P pE01.1 pE01.2 (hd2 1 1), sp01, sigmaMat_coset2 1 1,
        sigmaMat_coset2 1 0]
      simp only [one_ne_zero, ↓reduceIte, mul_one]
      have hrel : mE12 * (mE01 * mE02) = mE01 * mE12 := by
            ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl
                | rfl | rfl <;>
          simp [mE01, mE12, mE02, Matrix.mul_apply, Fin.sum_univ_three]
      calc mE01 * (mS2 * mS1 * mE01 * mE02)
          = (mE01 * mS2) * mS1 * mE01 * mE02 := by simp [mul_assoc]
        _ = mS2 * (mE02 * mS1) * mE01 * mE02 := by rw [← mS2_mE02]; simp [mul_assoc]
        _ = mS2 * mS1 * (mE12 * (mE01 * mE02)) := by rw [← mS1_mE12]; simp [mul_assoc]
        _ = mS2 * mS1 * mE01 * mE12 := by rw [hrel]; simp [mul_assoc]
    · rw [show f2S2 * f2S1 * f2E01 1 * f2E02 1 * f2E12 1 =
          f2E01 1 * (f2S2 * f2S1 * f2E01 1 * f2E02 0) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P pE01.1 pE01.2 (hd2 1 0), sp01, sigmaMat_coset2 1 0,
        sigmaMat_coset2 1 1]
      simp only [one_ne_zero, ↓reduceIte, mul_one]
      have hrel : mE12 * mE01 = mE01 * mE02 * mE12 := by
            ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl
                | rfl | rfl <;>
          simp [mE01, mE12, mE02, Matrix.mul_apply, Fin.sum_univ_three]
      calc mE01 * (mS2 * mS1 * mE01)
          = (mE01 * mS2) * mS1 * mE01 := by simp [mul_assoc]
        _ = mS2 * (mE02 * mS1) * mE01 := by rw [← mS2_mE02]; simp [mul_assoc]
        _ = mS2 * mS1 * (mE12 * mE01) := by rw [← mS1_mE12]; simp [mul_assoc]
        _ = mS2 * mS1 * mE01 * mE02 * mE12 := by rw [hrel]; simp [mul_assoc]

private lemma sigmaMat_rgen_E02 :
    (∀ c : ZMod 2, sigmaMat (f2S2 * f2E12 c * (f2E02 1)) = sigmaMat (f2S2 * f2E12 c) * mE02) ∧
    (∀ c₁ c₂ : ZMod 2, sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂ * (f2E02 1)) =
      sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂) * mE02) := by
  have pE01 : (f2E01 1 2 0 = 0 ∧ f2E01 1 2 1 = 0 ∧ f2E01 1 2 2 = 1) ∧ Matrix.det (f2E01 1) = 1 :=
    by simp [f2E01, Matrix.det_fin_three]
  have pE02 : (f2E02 1 2 0 = 0 ∧ f2E02 1 2 1 = 0 ∧ f2E02 1 2 2 = 1) ∧ Matrix.det (f2E02 1) = 1 :=
    by simp [f2E02, Matrix.det_fin_three]
  have pE12 : (f2E12 1 2 0 = 0 ∧ f2E12 1 2 1 = 0 ∧ f2E12 1 2 2 = 1) ∧ Matrix.det (f2E12 1) = 1 :=
    by simp [f2E12, Matrix.det_fin_three]
  have pS1 : (f2S1 2 0 = 0 ∧ f2S1 2 1 = 0 ∧ f2S1 2 2 = 1) ∧ Matrix.det f2S1 = 1 :=
    by simp [f2S1, Matrix.det_fin_three]
  have sp12 : sigmaP (f2E12 1) = mE12 := by simp [sigmaP, f2E12, sigmaGL2, sigmaU]
  have sp02 : sigmaP (f2E02 1) = mE02 := by simp [sigmaP, f2E02, sigmaGL2, sigmaU]
  have sp01 : sigmaP (f2E01 1) = mE01 := by simp [sigmaP, f2E01, sigmaGL2, sigmaU]
  have spS1 : sigmaP f2S1 = mS1 := by simp [sigmaP, f2S1, sigmaGL2, sigmaU]
  have hdS2 : Matrix.det f2S2 = 1 := by simp [f2S2, Matrix.det_fin_three]
  have hd1 : ∀ c, Matrix.det (f2S2 * f2E12 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [Matrix.det_mul, hdS2, f2E12, Matrix.det_fin_three]
  have hd2 : ∀ c₁ c₂, Matrix.det (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂) = 1 := fun c₁ c₂ => by
    have d1 : Matrix.det (f2E01 c₁) = 1 := by
      rcases zmod2_cases c₁ with rfl | rfl <;> simp [f2E01, Matrix.det_fin_three]
    have d2 : Matrix.det (f2E02 c₂) = 1 := by
      rcases zmod2_cases c₂ with rfl | rfl <;> simp [f2E02, Matrix.det_fin_three]
    simp [Matrix.det_mul, hdS2, pS1.2, d1, d2]
  have mE12_sq : mE12 * mE12 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE12, Matrix.mul_apply, Fin.sum_univ_three]
  have mE02_sq : mE02 * mE02 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE02, Matrix.mul_apply, Fin.sum_univ_three]
  have mE01_sq : mE01 * mE01 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE01, Matrix.mul_apply, Fin.sum_univ_three]
  have mS1_sq : mS1 * mS1 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, Matrix.mul_apply, Fin.sum_univ_three]
  have mE01_mE02 : mE01 * mE02 = mE02 * mE01 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE01, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mE12_mE02 : mE12 * mE02 = mE02 * mE12 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mS1_mE12 : mS1 * mE12 = mE02 * mS1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mS1_mE02 : mS1 * mE02 = mE12 * mS1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · intro c; rcases zmod2_cases c with rfl | rfl
    · rw [show f2S2 * f2E12 0 * f2E02 1 = f2E01 1 * (f2S2 * f2E12 0) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P pE01.1 pE01.2 (hd1 0), sp01, sigmaMat_coset1 0]
      simp [mS2_mE02]
    · rw [show f2S2 * f2E12 1 * f2E02 1 = f2E01 1 * (f2S2 * f2E12 1) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P pE01.1 pE01.2 (hd1 1), sp01, sigmaMat_coset1 1]
      calc mE01 * (mS2 * mE12) = (mE01 * mS2) * mE12 := by simp only [mul_assoc]
        _ = mS2 * (mE02 * mE12) := by rw [← mS2_mE02]; simp only [mul_assoc]
        _ = mS2 * mE12 * mE02 := by rw [← mE12_mE02, ← mul_assoc]
  · intro c₁ c₂; rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl
    · rw [show f2S2 * f2S1 * f2E01 0 * f2E02 0 * f2E02 1 =
          f2S2 * f2S1 * f2E01 0 * f2E02 1 by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_coset2 0 1, sigmaMat_coset2 0 0]; simp
    · rw [show f2S2 * f2S1 * f2E01 0 * f2E02 1 * f2E02 1 =
          f2S2 * f2S1 * f2E01 0 * f2E02 0 by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_coset2 0 0, sigmaMat_coset2 0 1]; simp [mul_assoc, mE02_sq]
    · rw [show f2S2 * f2S1 * f2E01 1 * f2E02 0 * f2E02 1 =
          f2S2 * f2S1 * f2E01 1 * f2E02 1 by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_coset2 1 1, sigmaMat_coset2 1 0]; simp
    · rw [show f2S2 * f2S1 * f2E01 1 * f2E02 1 * f2E02 1 =
          f2S2 * f2S1 * f2E01 1 * f2E02 0 by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_coset2 1 0, sigmaMat_coset2 1 1]; simp [mul_assoc, mE02_sq]

private lemma sigmaMat_rgen_E01 :
    (∀ c : ZMod 2, sigmaMat (f2S2 * f2E12 c * (f2E01 1)) = sigmaMat (f2S2 * f2E12 c) * mE01) ∧
    (∀ c₁ c₂ : ZMod 2, sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂ * (f2E01 1)) =
      sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂) * mE01) := by
  have pE01 : (f2E01 1 2 0 = 0 ∧ f2E01 1 2 1 = 0 ∧ f2E01 1 2 2 = 1) ∧ Matrix.det (f2E01 1) = 1 :=
    by simp [f2E01, Matrix.det_fin_three]
  have pE02 : (f2E02 1 2 0 = 0 ∧ f2E02 1 2 1 = 0 ∧ f2E02 1 2 2 = 1) ∧ Matrix.det (f2E02 1) = 1 :=
    by simp [f2E02, Matrix.det_fin_three]
  have pE12 : (f2E12 1 2 0 = 0 ∧ f2E12 1 2 1 = 0 ∧ f2E12 1 2 2 = 1) ∧ Matrix.det (f2E12 1) = 1 :=
    by simp [f2E12, Matrix.det_fin_three]
  have pS1 : (f2S1 2 0 = 0 ∧ f2S1 2 1 = 0 ∧ f2S1 2 2 = 1) ∧ Matrix.det f2S1 = 1 :=
    by simp [f2S1, Matrix.det_fin_three]
  have sp12 : sigmaP (f2E12 1) = mE12 := by simp [sigmaP, f2E12, sigmaGL2, sigmaU]
  have sp02 : sigmaP (f2E02 1) = mE02 := by simp [sigmaP, f2E02, sigmaGL2, sigmaU]
  have sp01 : sigmaP (f2E01 1) = mE01 := by simp [sigmaP, f2E01, sigmaGL2, sigmaU]
  have spS1 : sigmaP f2S1 = mS1 := by simp [sigmaP, f2S1, sigmaGL2, sigmaU]
  have hdS2 : Matrix.det f2S2 = 1 := by simp [f2S2, Matrix.det_fin_three]
  have hd1 : ∀ c, Matrix.det (f2S2 * f2E12 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [Matrix.det_mul, hdS2, f2E12, Matrix.det_fin_three]
  have hd2 : ∀ c₁ c₂, Matrix.det (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂) = 1 := fun c₁ c₂ => by
    have d1 : Matrix.det (f2E01 c₁) = 1 := by
      rcases zmod2_cases c₁ with rfl | rfl <;> simp [f2E01, Matrix.det_fin_three]
    have d2 : Matrix.det (f2E02 c₂) = 1 := by
      rcases zmod2_cases c₂ with rfl | rfl <;> simp [f2E02, Matrix.det_fin_three]
    simp [Matrix.det_mul, hdS2, pS1.2, d1, d2]
  have mE12_sq : mE12 * mE12 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE12, Matrix.mul_apply, Fin.sum_univ_three]
  have mE02_sq : mE02 * mE02 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE02, Matrix.mul_apply, Fin.sum_univ_three]
  have mE01_sq : mE01 * mE01 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE01, Matrix.mul_apply, Fin.sum_univ_three]
  have mS1_sq : mS1 * mS1 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, Matrix.mul_apply, Fin.sum_univ_three]
  have mE01_mE02 : mE01 * mE02 = mE02 * mE01 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE01, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mE12_mE02 : mE12 * mE02 = mE02 * mE12 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mS1_mE12 : mS1 * mE12 = mE02 * mS1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mS1_mE02 : mS1 * mE02 = mE12 * mS1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · intro c; rcases zmod2_cases c with rfl | rfl
    · rw [show f2S2 * f2E12 0 * f2E01 1 = f2E02 1 * (f2S2 * f2E12 0) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P pE02.1 pE02.2 (hd1 0), sp02, sigmaMat_coset1 0]
      simp [mS2_mE01]
    · rw [show f2S2 * f2E12 1 * f2E01 1 = f2E02 1 * (f2E01 1 * (f2S2 * f2E12 1)) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P pE02.1 pE02.2 (by simp [Matrix.det_mul, pE01.2, hd1 1]),
        sigmaMat_left_P pE01.1 pE01.2 (hd1 1), sp02, sp01, sigmaMat_coset1 1]
      simp only [one_ne_zero, ↓reduceIte]
      have hrel : mE01 * (mE02 * mE12) = mE12 * mE01 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [mE01, mE02, mE12, Matrix.mul_apply, Fin.sum_univ_three]
      calc mE02 * (mE01 * (mS2 * mE12))
          = mE02 * ((mE01 * mS2) * mE12) := by simp [mul_assoc]
        _ = (mE02 * mS2) * (mE02 * mE12) := by rw [← mS2_mE02]; simp [mul_assoc]
        _ = mS2 * (mE01 * (mE02 * mE12)) := by rw [← mS2_mE01]; simp [mul_assoc]
        _ = mS2 * mE12 * mE01 := by rw [hrel, mul_assoc]
  · intro c₁ c₂; rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl
    · rw [show f2S2 * f2S1 * f2E01 0 * f2E02 0 * f2E01 1 =
          f2S2 * f2S1 * f2E01 1 * f2E02 0 by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_coset2 1 0, sigmaMat_coset2 0 0]; simp
    · rw [show f2S2 * f2S1 * f2E01 0 * f2E02 1 * f2E01 1 =
          f2S2 * f2S1 * f2E01 1 * f2E02 1 by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_coset2 1 1, sigmaMat_coset2 0 1]; simp [mul_assoc, mE01_mE02]
    · rw [show f2S2 * f2S1 * f2E01 1 * f2E02 0 * f2E01 1 =
          f2S2 * f2S1 * f2E01 0 * f2E02 0 by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_coset2 0 0, sigmaMat_coset2 1 0]; simp [mul_assoc, mE01_sq]
    · rw [show f2S2 * f2S1 * f2E01 1 * f2E02 1 * f2E01 1 =
          f2S2 * f2S1 * f2E01 0 * f2E02 1 by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_coset2 0 1, sigmaMat_coset2 1 1]
      simp only [↓reduceIte, one_ne_zero, mul_one]
      calc mS2 * mS1 * mE02 = mS2 * mS1 * (mE01 * mE01) * mE02 := by rw [mE01_sq, mul_one]
        _ = mS2 * mS1 * mE01 * (mE01 * mE02) := by simp only [mul_assoc]
        _ = mS2 * mS1 * mE01 * mE02 * mE01 := by rw [mE01_mE02]; simp only [mul_assoc]

private lemma sigmaMat_rgen_S1 :
    (∀ c : ZMod 2, sigmaMat (f2S2 * f2E12 c * f2S1) = sigmaMat (f2S2 * f2E12 c) * mS1) ∧
    (∀ c₁ c₂ : ZMod 2, sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂ * f2S1) =
      sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂) * mS1) := by
  have pE01 : (f2E01 1 2 0 = 0 ∧ f2E01 1 2 1 = 0 ∧ f2E01 1 2 2 = 1) ∧ Matrix.det (f2E01 1) = 1 :=
    by simp [f2E01, Matrix.det_fin_three]
  have pE02 : (f2E02 1 2 0 = 0 ∧ f2E02 1 2 1 = 0 ∧ f2E02 1 2 2 = 1) ∧ Matrix.det (f2E02 1) = 1 :=
    by simp [f2E02, Matrix.det_fin_three]
  have pE12 : (f2E12 1 2 0 = 0 ∧ f2E12 1 2 1 = 0 ∧ f2E12 1 2 2 = 1) ∧ Matrix.det (f2E12 1) = 1 :=
    by simp [f2E12, Matrix.det_fin_three]
  have pS1 : (f2S1 2 0 = 0 ∧ f2S1 2 1 = 0 ∧ f2S1 2 2 = 1) ∧ Matrix.det f2S1 = 1 :=
    by simp [f2S1, Matrix.det_fin_three]
  have sp12 : sigmaP (f2E12 1) = mE12 := by simp [sigmaP, f2E12, sigmaGL2, sigmaU]
  have sp02 : sigmaP (f2E02 1) = mE02 := by simp [sigmaP, f2E02, sigmaGL2, sigmaU]
  have sp01 : sigmaP (f2E01 1) = mE01 := by simp [sigmaP, f2E01, sigmaGL2, sigmaU]
  have spS1 : sigmaP f2S1 = mS1 := by simp [sigmaP, f2S1, sigmaGL2, sigmaU]
  have hdS2 : Matrix.det f2S2 = 1 := by simp [f2S2, Matrix.det_fin_three]
  have hd1 : ∀ c, Matrix.det (f2S2 * f2E12 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [Matrix.det_mul, hdS2, f2E12, Matrix.det_fin_three]
  have hd2 : ∀ c₁ c₂, Matrix.det (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂) = 1 := fun c₁ c₂ => by
    have d1 : Matrix.det (f2E01 c₁) = 1 := by
      rcases zmod2_cases c₁ with rfl | rfl <;> simp [f2E01, Matrix.det_fin_three]
    have d2 : Matrix.det (f2E02 c₂) = 1 := by
      rcases zmod2_cases c₂ with rfl | rfl <;> simp [f2E02, Matrix.det_fin_three]
    simp [Matrix.det_mul, hdS2, pS1.2, d1, d2]
  have mE12_sq : mE12 * mE12 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE12, Matrix.mul_apply, Fin.sum_univ_three]
  have mE02_sq : mE02 * mE02 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE02, Matrix.mul_apply, Fin.sum_univ_three]
  have mE01_sq : mE01 * mE01 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE01, Matrix.mul_apply, Fin.sum_univ_three]
  have mS1_sq : mS1 * mS1 = 1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, Matrix.mul_apply, Fin.sum_univ_three]
  have mE01_mE02 : mE01 * mE02 = mE02 * mE01 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE01, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mE12_mE02 : mE12 * mE02 = mE02 * mE12 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mS1_mE12 : mS1 * mE12 = mE02 * mS1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  have mS1_mE02 : mS1 * mE02 = mE12 * mS1 := by
    ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [mS1, mE12, mE02, Matrix.mul_apply,
          Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · intro c; rcases zmod2_cases c with rfl | rfl
    · rw [show f2S2 * f2E12 0 * f2S1 = f2S2 * f2S1 * f2E01 0 * f2E02 0 by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [f2S2, f2S1, f2E12, f2E01, f2E02, Matrix.mul_apply, Fin.sum_univ_three],
        sigmaMat_coset2 0 0, sigmaMat_coset1 0]; simp
    · rw [show f2S2 * f2E12 1 * f2S1 = f2S2 * f2S1 * f2E01 0 * f2E02 1 by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [f2S2, f2S1, f2E12, f2E01, f2E02, Matrix.mul_apply, Fin.sum_univ_three],
        sigmaMat_coset2 0 1, sigmaMat_coset1 1]
      simp only [↓reduceIte, one_ne_zero, mul_one]
      rw [mul_assoc mS2 mE12 mS1, ← mS1_mE02, ← mul_assoc]
  · intro c₁ c₂
    have hrel1 : mE01 * (mS1 * mE01) = mS1 * mE01 * mS1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mS1, mE01, Matrix.mul_apply, Fin.sum_univ_three]
    have hrel2 : mE01 * (mE02 * (mS1 * (mE01 * mE02))) = mS1 * mE01 * mE02 * mS1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mS1, mE01, mE02, Matrix.mul_apply, Fin.sum_univ_three]
    rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl
    · rw [show f2S2 * f2S1 * f2E01 0 * f2E02 0 * f2S1 = f2S2 * f2E12 0 by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [f2S2, f2S1, f2E12, f2E01, f2E02, Matrix.mul_apply, Fin.sum_univ_three],
        sigmaMat_coset1 0, sigmaMat_coset2 0 0]; simp [mul_assoc, mS1_sq]
    · rw [show f2S2 * f2S1 * f2E01 0 * f2E02 1 * f2S1 = f2S2 * f2E12 1 by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [f2S2, f2S1, f2E12, f2E01, f2E02, Matrix.mul_apply, Fin.sum_univ_three],
        sigmaMat_coset1 1, sigmaMat_coset2 0 1]
      simp only [↓reduceIte, one_ne_zero, mul_one]
      calc mS2 * mE12 = mS2 * (mS1 * mS1) * mE12 := by rw [mS1_sq, mul_one]
        _ = mS2 * mS1 * (mS1 * mE12) := by simp only [mul_assoc]
        _ = mS2 * mS1 * mE02 * mS1 := by rw [mS1_mE12, ← mul_assoc]
    · rw [show f2S2 * f2S1 * f2E01 1 * f2E02 0 * f2S1 =
          f2E02 1 * (f2S2 * f2S1 * f2E01 1 * f2E02 0) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P pE02.1 pE02.2 (hd2 1 0), sp02, sigmaMat_coset2 1 0]
      simp only [one_ne_zero, ↓reduceIte, mul_one]
      calc mE02 * (mS2 * mS1 * mE01)
          = (mE02 * mS2) * (mS1 * mE01) := by simp [mul_assoc]
        _ = mS2 * (mE01 * (mS1 * mE01)) := by rw [← mS2_mE01]; simp [mul_assoc]
        _ = mS2 * mS1 * mE01 * mS1 := by rw [hrel1]; simp [mul_assoc]
    · rw [show f2S2 * f2S1 * f2E01 1 * f2E02 1 * f2S1 =
          f2E02 1 * (f2E01 1 * (f2S2 * f2S1 * f2E01 1 * f2E02 1)) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P pE02.1 pE02.2 (by simp [Matrix.det_mul, pE01.2, hd2 1 1]),
        sigmaMat_left_P pE01.1 pE01.2 (hd2 1 1), sp02, sp01, sigmaMat_coset2 1 1]
      simp only [one_ne_zero, ↓reduceIte]
      calc mE02 * (mE01 * (mS2 * mS1 * mE01 * mE02))
          = mE02 * ((mE01 * mS2) * (mS1 * (mE01 * mE02))) := by simp [mul_assoc]
        _ = (mE02 * mS2) * (mE02 * (mS1 * (mE01 * mE02))) := by
            rw [← mS2_mE02]; simp [mul_assoc]
        _ = mS2 * (mE01 * (mE02 * (mS1 * (mE01 * mE02)))) := by
            rw [← mS2_mE01]; simp [mul_assoc]
        _ = mS2 * mS1 * mE01 * mE02 * mS1 := by rw [hrel2]; simp [mul_assoc]

private lemma sigmaMat_mul_right_P (g q : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hdg : Matrix.det g = 1)
    (hq : q 2 0 = 0 ∧ q 2 1 = 0 ∧ q 2 2 = 1) (hdq : Matrix.det q = 1) :
    sigmaMat (g * q) = sigmaMat g * sigmaP q := by
  have pE12 : ∀ c, (f2E12 c 2 0 = 0 ∧ f2E12 c 2 1 = 0 ∧ f2E12 c 2 2 = 1) ∧
      Matrix.det (f2E12 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [f2E12, Matrix.det_fin_three]
  have pE02 : ∀ c, (f2E02 c 2 0 = 0 ∧ f2E02 c 2 1 = 0 ∧ f2E02 c 2 2 = 1) ∧
      Matrix.det (f2E02 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [f2E02, Matrix.det_fin_three]
  have pE01 : ∀ c, (f2E01 c 2 0 = 0 ∧ f2E01 c 2 1 = 0 ∧ f2E01 c 2 2 = 1) ∧
      Matrix.det (f2E01 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [f2E01, Matrix.det_fin_three]
  have pS1 : (f2S1 2 0 = 0 ∧ f2S1 2 1 = 0 ∧ f2S1 2 2 = 1) ∧ Matrix.det f2S1 = 1 := by
    simp [f2S1, Matrix.det_fin_three]
  have sp01 : sigmaP (f2E01 1) = mE01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f2E01, sigmaP, sigmaGL2, sigmaU, mE01]
  have sp02 : sigmaP (f2E02 1) = mE02 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f2E02, sigmaP, sigmaGL2, sigmaU, mE02]
  have sp12 : sigmaP (f2E12 1) = mE12 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f2E12, sigmaP, sigmaGL2, sigmaU, mE12]
  have spS1 : sigmaP f2S1 = mS1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f2S1, sigmaP, sigmaGL2, sigmaU, mS1]
  suffices hgen :
      (∀ x, Matrix.det x = 1 → sigmaMat (x * f2E12 1) = sigmaMat x * mE12) ∧
      (∀ x, Matrix.det x = 1 → sigmaMat (x * f2E02 1) = sigmaMat x * mE02) ∧
      (∀ x, Matrix.det x = 1 → sigmaMat (x * f2E01 1) = sigmaMat x * mE01) ∧
      (∀ x, Matrix.det x = 1 → sigmaMat (x * f2S1) = sigmaMat x * mS1) by
    rcases hgen with ⟨hE12, hE02, hE01, hS1⟩
    have step : ∀ (r s : Matrix (Fin 3) (Fin 3) (ZMod 2)),
        (r 2 0 = 0 ∧ r 2 1 = 0 ∧ r 2 2 = 1) → Matrix.det r = 1 →
        (∀ x, Matrix.det x = 1 → sigmaMat (x * r) = sigmaMat x * sigmaP r) →
        (s 2 0 = 0 ∧ s 2 1 = 0 ∧ s 2 2 = 1) → Matrix.det s = 1 →
        (∀ x, Matrix.det x = 1 → sigmaMat (x * s) = sigmaMat x * sigmaP s) →
        ∀ x, Matrix.det x = 1 → sigmaMat (x * (r * s)) = sigmaMat x * sigmaP (r * s) := by
      intro r s hr hdr hxr hs hds hxs x hdx
      rw [← mul_assoc, hxs (x * r) (by simp [Matrix.det_mul, hdx, hdr]),
        hxr x hdx, sigmaP_mul hr hdr hs hds, mul_assoc]
    have rE12 : ∀ c x, Matrix.det x = 1 →
        sigmaMat (x * f2E12 c) = sigmaMat x * sigmaP (f2E12 c) := fun c x hdx => by
      rcases zmod2_cases c with rfl | rfl
      · rw [show f2E12 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [f2E12]]
        simp [sigmaP, sigmaGL2, sigmaU]
      · rw [hE12 x hdx, sp12]
    have rE02 : ∀ c x, Matrix.det x = 1 →
        sigmaMat (x * f2E02 c) = sigmaMat x * sigmaP (f2E02 c) := fun c x hdx => by
      rcases zmod2_cases c with rfl | rfl
      · rw [show f2E02 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [f2E02]]
        simp [sigmaP, sigmaGL2, sigmaU]
      · rw [hE02 x hdx, sp02]
    have rE01 : ∀ c x, Matrix.det x = 1 →
        sigmaMat (x * f2E01 c) = sigmaMat x * sigmaP (f2E01 c) := fun c x hdx => by
      rcases zmod2_cases c with rfl | rfl
      · rw [show f2E01 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [f2E01]]
        simp [sigmaP, sigmaGL2, sigmaU]
      · rw [hE01 x hdx, sp01]
    have rS1 : ∀ x, Matrix.det x = 1 → sigmaMat (x * f2S1) = sigmaMat x * sigmaP f2S1 :=
      fun x hdx => by rw [hS1 x hdx, spS1]
    let y : ZMod 2 := q 0 0 * q 1 2 + q 1 0 * q 0 2
    let z : ZMod 2 := q 1 1 * q 0 2 + q 0 1 * q 1 2
    let l : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![q 0 0, q 0 1, 0; q 1 0, q 1 1, 0; 0, 0, 1]
    have hq2 := isP21_det hq hdq
    have hq_fac : q = l * (f2E12 y * f2E02 z) := by
      rcases hq with ⟨q20, q21, q22⟩
      have hfac : ∀ a00 a01 a10 a11 a02 a12 : ZMod 2, a00 * a11 + a01 * a10 = 1 →
          (!![a00, a01, a02; a10, a11, a12; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 2)) =
            !![a00, a01, 0; a10, a11, 0; 0, 0, 1] *
              (f2E12 (a00 * a12 + a10 * a02) * f2E02 (a11 * a02 + a01 * a12)) := by
        intro a00 a01 a10 a11 a02 a12 ha
        ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;>
          simp [f2E12, f2E02, Matrix.mul_apply, Fin.sum_univ_three]
        · calc a02 = (a00 * a11 + a01 * a10) * a02 + (a00 * a01 * a12 + a00 * a01 * a12) := by
                rw [ha, one_mul, zmod2_add_self, add_zero]
            _ = _ := by ring
        · calc a12 = (a00 * a11 + a01 * a10) * a12 + (a10 * a11 * a02 + a10 * a11 * a02) := by
                rw [ha, one_mul, zmod2_add_self, add_zero]
            _ = _ := by ring
      have hqeq : q = !![q 0 0, q 0 1, q 0 2; q 1 0, q 1 1, q 1 2; 0, 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [q20, q21, q22]
      exact hqeq.trans (hfac _ _ _ _ _ _ hq2)
    have pl : (l 2 0 = 0 ∧ l 2 1 = 0 ∧ l 2 2 = 1) ∧ Matrix.det l = 1 := by
      refine ⟨by simp [l], ?_⟩
      have : Matrix.det l = q 0 0 * q 1 1 - q 0 1 * q 1 0 := by
        rw [Matrix.det_fin_three]; simp [l]
      rw [this]
      calc q 0 0 * q 1 1 - q 0 1 * q 1 0
          = q 0 0 * q 1 1 + q 0 1 * q 1 0 - 2 * (q 0 1 * q 1 0) := by ring
        _ = 1 := by rw [hq2, show (2 : ZMod 2) = 0 from rfl]; ring
    have rl : ∀ x, Matrix.det x = 1 → sigmaMat (x * l) = sigmaMat x * sigmaP l := by
      intro x hdx
      have hl_cases : l = f2E01 (q 0 1) ∨ l = f2E01 (q 0 0) * (f2S1 * f2E01 (q 1 1)) := by
        dsimp only [l]
        generalize q 0 0 = a00, q 0 1 = a01, q 1 0 = a10, q 1 1 = a11 at hq2 ⊢
        rcases gl2_f2_cases hq2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩
        · left; ext i j; fin_cases i <;> fin_cases j <;> simp [f2E01]
        · left; ext i j; fin_cases i <;> fin_cases j <;> simp [f2E01]
        · right; ext i j; fin_cases i <;> fin_cases j <;>
            simp [f2E01, f2S1, Matrix.mul_apply, Fin.sum_univ_three]
        · right; ext i j; fin_cases i <;> fin_cases j <;>
            simp [f2E01, f2S1, Matrix.mul_apply, Fin.sum_univ_three]
        · right; ext i j; fin_cases i <;> fin_cases j <;>
            simp [f2E01, f2S1, Matrix.mul_apply, Fin.sum_univ_three]
        · right; ext i j; fin_cases i <;> fin_cases j <;>
            simp [f2E01, f2S1, Matrix.mul_apply, Fin.sum_univ_three, zmod2_add_self]
      rcases hl_cases with hl1 | hl2
      · rw [hl1]; exact rE01 _ x hdx
      · rw [hl2]
        have hSE := step f2S1 (f2E01 (q 1 1)) pS1.1 pS1.2 rS1
          (pE01 (q 1 1)).1 (pE01 (q 1 1)).2 (rE01 (q 1 1))
        exact step (f2E01 (q 0 0)) (f2S1 * f2E01 (q 1 1)) (pE01 (q 0 0)).1 (pE01 (q 0 0)).2
          (rE01 (q 0 0))
          (by simp [f2S1, f2E01, Matrix.mul_apply, Fin.sum_univ_three])
          (by simp [Matrix.det_mul, pS1.2, (pE01 (q 1 1)).2]) hSE x hdx
    rw [hq_fac]
    exact step _ _ pl.1 pl.2 rl
      ⟨by simp [f2E12, f2E02, Matrix.mul_apply, Fin.sum_univ_three],
       by simp [f2E12, f2E02, Matrix.mul_apply, Fin.sum_univ_three],
       by simp [f2E12, f2E02, Matrix.mul_apply, Fin.sum_univ_three]⟩
      (by simp [Matrix.det_mul, (pE12 y).2, (pE02 z).2])
      (step _ _ (pE12 y).1 (pE12 y).2 (rE12 y) (pE02 z).1 (pE02 z).2 (rE02 z)) g hdg
  have hdS2 : Matrix.det f2S2 = 1 := by simp [f2S2, Matrix.det_fin_three]
  have hd1 : ∀ c, Matrix.det (f2S2 * f2E12 c) = 1 := fun c => by
    simp [Matrix.det_mul, hdS2, (pE12 c).2]
  have d01 : ∀ c, Matrix.det (f2E01 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [f2E01, Matrix.det_fin_three]
  have d02 : ∀ c, Matrix.det (f2E02 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [f2E02, Matrix.det_fin_three]
  have d12 : ∀ c, Matrix.det (f2E12 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [f2E12, Matrix.det_fin_three]
  have hd2 : ∀ a b, Matrix.det (f2S2 * f2S1 * f2E01 a * f2E02 b) = 1 := fun a b => by
    simp [Matrix.det_mul, d01, d02, pS1.2, hdS2]
  have reduce_coset : ∀ (r : Matrix (Fin 3) (Fin 3) (ZMod 2)) (mr : Matrix (Fin 3) (Fin 3) ℂ),
      (r 2 0 = 0 ∧ r 2 1 = 0 ∧ r 2 2 = 1) → Matrix.det r = 1 → sigmaP r = mr →
      (∀ c : ZMod 2, sigmaMat (f2S2 * f2E12 c * r) = sigmaMat (f2S2 * f2E12 c) * mr) →
      (∀ c₁ c₂ : ZMod 2, sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂ * r) =
        sigmaMat (f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂) * mr) →
      ∀ x, Matrix.det x = 1 → sigmaMat (x * r) = sigmaMat x * mr := by
    intro r mr hr hdr hmr hc1 hc2 x hdx
    rcases sigmaMat_decomp x hdx with ⟨p, hp, hdp, rfl⟩ |
      ⟨p, c, hp, hdp, rfl⟩ | ⟨p, c₁, c₂, hp, hdp, rfl⟩
    · rw [sigmaMat_of_P hp, sigmaMat_left_P hp hdp hdr, sigmaMat_of_P hr, hmr]
    · rw [mul_assoc p, sigmaMat_left_P hp hdp (by simp [Matrix.det_mul, hd1 c, hdr]),
        sigmaMat_left_P hp hdp (hd1 c), hc1 c]; simp only [mul_assoc]
    · rw [mul_assoc p, sigmaMat_left_P hp hdp (by simp [Matrix.det_mul, hd2 c₁ c₂, hdr]),
        sigmaMat_left_P hp hdp (hd2 c₁ c₂), hc2 c₁ c₂]; simp only [mul_assoc]
  exact ⟨reduce_coset (f2E12 1) mE12 (pE12 1).1 (pE12 1).2 sp12
      sigmaMat_rgen_E12.1 sigmaMat_rgen_E12.2,
    reduce_coset (f2E02 1) mE02 (pE02 1).1 (pE02 1).2 sp02
      sigmaMat_rgen_E02.1 sigmaMat_rgen_E02.2,
    reduce_coset (f2E01 1) mE01 (pE01 1).1 (pE01 1).2 sp01
      sigmaMat_rgen_E01.1 sigmaMat_rgen_E01.2,
    reduce_coset f2S1 mS1 pS1.1 pS1.2 spS1
      sigmaMat_rgen_S1.1 sigmaMat_rgen_S1.2⟩

private lemma sigmaMat_mul_right_S2 (g : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hdg : Matrix.det g = 1) :
    sigmaMat (g * f2S2) = sigmaMat g * mS2 := by
  have hdS2 : Matrix.det f2S2 = 1 := by simp [f2S2, Matrix.det_fin_three]
  have p12 : (f2E12 1 2 0 = 0 ∧ f2E12 1 2 1 = 0 ∧ f2E12 1 2 2 = 1) ∧
      Matrix.det (f2E12 1) = 1 := by simp [f2E12, Matrix.det_fin_three]
  have sp12 : sigmaP (f2E12 1) = mE12 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f2E12, sigmaP, sigmaGL2, sigmaU, mE12]
  have pS1 : (f2S1 2 0 = 0 ∧ f2S1 2 1 = 0 ∧ f2S1 2 2 = 1) ∧ Matrix.det f2S1 = 1 := by
    simp [f2S1, Matrix.det_fin_three]
  have spS1 : sigmaP f2S1 = mS1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f2S1, sigmaP, sigmaGL2, sigmaU, mS1]
  have d01 : ∀ c, Matrix.det (f2E01 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [f2E01, Matrix.det_fin_three]
  have d02 : ∀ c, Matrix.det (f2E02 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [f2E02, Matrix.det_fin_three]
  have d12 : ∀ c, Matrix.det (f2E12 c) = 1 := fun c => by
    rcases zmod2_cases c with rfl | rfl <;> simp [f2E12, Matrix.det_fin_three]
  have hd2 : ∀ a b, Matrix.det (f2S2 * f2S1 * f2E01 a * f2E02 b) = 1 := fun a b => by
    simp [Matrix.det_mul, d01, d02, pS1.2, hdS2]
  rcases sigmaMat_decomp g hdg with ⟨p, hp, hdp, rfl⟩ |
    ⟨p, c, hp, hdp, rfl⟩ | ⟨p, c₁, c₂, hp, hdp, rfl⟩
  · have h0 : f2S2 = f2S2 * f2E12 0 := by
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl | rfl
          | rfl <;>
            (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
             simp only [Matrix.mul_apply, Fin.sum_univ_three]
             dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
               Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
             rfl))
    rw [sigmaMat_left_P hp hdp hdS2, sigmaMat_of_P hp]
    conv_lhs => rw [h0]
    rw [sigmaMat_coset1 0]; simp
  · have hd1 : Matrix.det (f2S2 * f2E12 c) = 1 := by simp [Matrix.det_mul, hdS2, d12]
    rw [mul_assoc p, sigmaMat_left_P hp hdp (by simp [Matrix.det_mul, hd1, hdS2]),
      sigmaMat_left_P hp hdp hd1, mul_assoc (sigmaP p)]; congr 1
    rcases zmod2_cases c with rfl | rfl
    · rw [show f2S2 * f2E12 0 * f2S2 = 1 by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [f2S2, f2E12, Matrix.mul_apply, Fin.sum_univ_three],
        sigmaMat_one, sigmaMat_coset1 0]; simp [mS2_sq]
    · rw [show f2S2 * f2E12 1 * f2S2 = f2E12 1 * (f2S2 * f2E12 1) by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                  | rfl | rfl <;>
                    (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                     simp only [Matrix.mul_apply, Fin.sum_univ_three]
                     dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                       Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                     rfl)),
        sigmaMat_left_P p12.1 p12.2 (by simp [Matrix.det_mul, hdS2, d12]), sp12, sigmaMat_coset1 1]
      simp [← mul_assoc, mS2_mE12_mS2]
  · have hcos : ∀ a b : ZMod 2,
        sigmaMat (f2S2 * f2S1 * f2E01 a * f2E02 b * f2S2) =
          sigmaMat (f2S2 * f2S1 * f2E01 a * f2E02 b) * mS2 := by
      intro c₁ c₂
      rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl
      · rw [show f2S2 * f2S1 * f2E01 0 * f2E02 0 * f2S2 =
            f2S1 * (f2S2 * f2S1 * f2E01 0 * f2E02 0) by
                ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                    | rfl | rfl <;>
                      (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                       simp only [Matrix.mul_apply, Fin.sum_univ_three]
                       dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                         Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                       rfl)),
          sigmaMat_left_P pS1.1 pS1.2 (hd2 0 0), spS1, sigmaMat_coset2 0 0]
        simp [← mul_assoc, mS1_mS2_braid]
      · rw [show f2S2 * f2S1 * f2E01 0 * f2E02 1 * f2S2 =
            f2S1 * (f2S2 * f2S1 * f2E01 1 * f2E02 0) by
                ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                    | rfl | rfl <;>
                      (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                       simp only [Matrix.mul_apply, Fin.sum_univ_three]
                       dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                         Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                       rfl)),
          sigmaMat_left_P pS1.1 pS1.2 (hd2 1 0), spS1, sigmaMat_coset2 1 0, sigmaMat_coset2 0 1]
        simp only [↓reduceIte, one_ne_zero, mul_one]
        calc mS1 * (mS2 * mS1 * mE01) = (mS1 * mS2 * mS1) * mE01 := by simp [mul_assoc]
          _ = mS2 * mS1 * (mS2 * mE01) := by rw [← mS1_mS2_braid]; simp [mul_assoc]
          _ = mS2 * mS1 * mE02 * mS2 := by rw [mS2_mE01]; simp [mul_assoc]
      · rw [show f2S2 * f2S1 * f2E01 1 * f2E02 0 * f2S2 =
            f2S1 * (f2S2 * f2S1 * f2E01 0 * f2E02 1) by
                ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                    | rfl | rfl <;>
                      (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                       simp only [Matrix.mul_apply, Fin.sum_univ_three]
                       dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                         Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                       rfl)),
          sigmaMat_left_P pS1.1 pS1.2 (hd2 0 1), spS1, sigmaMat_coset2 0 1, sigmaMat_coset2 1 0]
        simp only [↓reduceIte, one_ne_zero, mul_one]
        calc mS1 * (mS2 * mS1 * mE02) = (mS1 * mS2 * mS1) * mE02 := by simp [mul_assoc]
          _ = mS2 * mS1 * (mS2 * mE02) := by rw [← mS1_mS2_braid]; simp [mul_assoc]
          _ = mS2 * mS1 * mE01 * mS2 := by rw [mS2_mE02]; simp [mul_assoc]
      · rw [show f2S2 * f2S1 * f2E01 1 * f2E02 1 * f2S2 =
            f2S1 * (f2S2 * f2S1 * f2E01 1 * f2E02 1) by
                ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> (rcases fin3_cases j with rfl
                    | rfl | rfl <;>
                      (dsimp only [f2S2, f2S1, f2E01, f2E02, f2E12]
                       simp only [Matrix.mul_apply, Fin.sum_univ_three]
                       dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                         Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
                       rfl)),
          sigmaMat_left_P pS1.1 pS1.2 (hd2 1 1), spS1, sigmaMat_coset2 1 1]
        simp only [one_ne_zero, ↓reduceIte]
        have mE01_mE02 : mE01 * mE02 = mE02 * mE01 := by
              ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl
                  | rfl | rfl <;>
            simp [mE01, mE02, Matrix.mul_apply, Fin.sum_univ_three]
        calc mS1 * (mS2 * mS1 * mE01 * mE02)
            = (mS1 * mS2 * mS1) * mE01 * mE02 := by simp [mul_assoc]
          _ = mS2 * mS1 * ((mS2 * mE01) * mE02) := by rw [← mS1_mS2_braid]; simp [mul_assoc]
          _ = mS2 * mS1 * (mE02 * (mS2 * mE02)) := by rw [mS2_mE01]; simp [mul_assoc]
          _ = mS2 * mS1 * (mE02 * mE01) * mS2 := by rw [mS2_mE02]; simp only [mul_assoc]
          _ = mS2 * mS1 * mE01 * mE02 * mS2 := by
              rw [show mS2 * mS1 * (mE02 * mE01) * mS2 = mS2 * mS1 * (mE01 * mE02) * mS2 by
                  rw [mE01_mE02]]; simp only [mul_assoc]
    rw [mul_assoc p, sigmaMat_left_P hp hdp (by simp [Matrix.det_mul, hd2 c₁ c₂, hdS2]),
      sigmaMat_left_P hp hdp (hd2 c₁ c₂), hcos c₁ c₂]; simp only [mul_assoc]

private lemma sigmaMat_mul (g h : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hdg : Matrix.det g = 1) (hdh : Matrix.det h = 1) :
    sigmaMat (g * h) = sigmaMat g * sigmaMat h := by
  have hdS2 : Matrix.det f2S2 = 1 := by simp [f2S2, Matrix.det_fin_three]
  have hs2 : sigmaMat f2S2 = mS2 := by
    simpa [sigmaMat_one] using sigmaMat_mul_right_S2 1 (by simp)
  have stepS2P : ∀ (x q : Matrix (Fin 3) (Fin 3) (ZMod 2)), Matrix.det x = 1 →
      (q 2 0 = 0 ∧ q 2 1 = 0 ∧ q 2 2 = 1) → Matrix.det q = 1 →
      sigmaMat (x * (f2S2 * q)) = sigmaMat x * sigmaMat (f2S2 * q) := by
    intro x q hdx hq hdq
    rw [← mul_assoc, sigmaMat_mul_right_P (x * f2S2) q (by simp [Matrix.det_mul, hdx, hdS2]) hq hdq,
      sigmaMat_mul_right_S2 x hdx, sigmaMat_mul_right_P f2S2 q hdS2 hq hdq, hs2, mul_assoc]
  rcases sigmaMat_decomp h hdh with ⟨p, hp, hdp, rfl⟩ |
    ⟨p, c, hp, hdp, rfl⟩ | ⟨p, c₁, c₂, hp, hdp, rfl⟩
  · rw [sigmaMat_mul_right_P g h hdg hp hdp, sigmaMat_of_P hp]
  · have hq : (f2E12 c 2 0 = 0 ∧ f2E12 c 2 1 = 0 ∧ f2E12 c 2 2 = 1) ∧
        Matrix.det (f2E12 c) = 1 := by
            rcases zmod2_cases c with rfl | rfl <;> simp [f2E12, Matrix.det_fin_three]
    rw [← mul_assoc, stepS2P (g * p) _ (by simp [Matrix.det_mul, hdg, hdp]) hq.1 hq.2,
      sigmaMat_mul_right_P g p hdg hp hdp,
      sigmaMat_left_P hp hdp (by simp [Matrix.det_mul, hdS2, hq.2]), mul_assoc]
  · let q := f2S1 * f2E01 c₁ * f2E02 c₂
    have hq : (q 2 0 = 0 ∧ q 2 1 = 0 ∧ q 2 2 = 1) ∧ Matrix.det q = 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [q, f2S1, f2E01, f2E02]; simp [Matrix.mul_apply, Fin.sum_univ_three]
      · have d1 : Matrix.det (f2E01 c₁) = 1 := by
          rcases zmod2_cases c₁ with rfl | rfl <;> simp [f2E01, Matrix.det_fin_three]
        have d2 : Matrix.det (f2E02 c₂) = 1 := by
          rcases zmod2_cases c₂ with rfl | rfl <;> simp [f2E02, Matrix.det_fin_three]
        have dS : Matrix.det f2S1 = 1 := by simp [f2S1, Matrix.det_fin_three]
        simp [q, Matrix.det_mul, dS, d1, d2]
    rw [show f2S2 * f2S1 * f2E01 c₁ * f2E02 c₂ = f2S2 * q by simp [q, mul_assoc],
      ← mul_assoc, stepS2P (g * p) q (by simp [Matrix.det_mul, hdg, hdp]) hq.1 hq.2,
      sigmaMat_mul_right_P g p hdg hp hdp,
      sigmaMat_left_P hp hdp (by simp [Matrix.det_mul, hdS2, hq.2]), mul_assoc]

private noncomputable def sigmaHom : GL3 (ZMod 2) →* (Vec3 →ₗ[ℂ] Vec3) where
  toFun g := Matrix.mulVecLin (sigmaMat g.1)
  map_one' := by ext v i; simp [sigmaMat_one]
  map_mul' g h := by
    apply LinearMap.ext; intro v
    change (sigmaMat (g.1 * h.1)).mulVec v = (sigmaMat g.1).mulVec ((sigmaMat h.1).mulVec v)
    rw [sigmaMat_mul g.1 h.1 (zmod2_det_unit g) (zmod2_det_unit h), Matrix.mulVec_mulVec]

private lemma sigmaMat_uMat (y z : ZMod 2) : sigmaMat (uMat y z) = sigmaU y z := by
  rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaMat, uMat, sigmaP, sigmaGL2, sigmaU, mE12, mE02,
        Matrix.mul_apply, Fin.sum_univ_three])

private lemma sigmaHom_uGL_zero (y z : ZMod 2) (w : Vec3) :
    sigmaHom (uGL y z) w 0 = (if y = 0 then 1 else -1) * w 0 := by
  change (sigmaMat (uMat y z)).mulVec w 0 = _
  rw [sigmaMat_uMat]
  rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    simp [sigmaU, mE12, mE02, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_mE12 (u : Vec3) : mE12.mulVec u = ![-u 0, u 1, -u 2] := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [mE12, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_mE02 (u : Vec3) : mE02.mulVec u = ![u 0, -u 1, -u 2] := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [mE02, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_mE01 (u : Vec3) : mE01.mulVec u = ![-u 0, u 2, u 1] := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [mE01, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_mS1 (u : Vec3) : mS1.mulVec u = ![-u 1, -u 0, -u 2] := by
  ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [mS1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma sigma_irred (W : Submodule ℂ Vec3)
    (hinv : ∀ g : GL3 (ZMod 2), ∀ w ∈ W, sigmaHom g w ∈ W) (hne : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h12 : ∀ v ∈ W, mE12.mulVec v ∈ W := fun v hv => by
    simpa [sigmaHom, uGL, sigmaMat_uMat, sigmaU] using hinv (uGL 1 0) v hv
  have h02 : ∀ v ∈ W, mE02.mulVec v ∈ W := fun v hv => by
    simpa [sigmaHom, uGL, sigmaMat_uMat, sigmaU] using hinv (uGL 0 1) v hv
  have sq01 : f2E01 1 * f2E01 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [f2E01, Matrix.mul_apply, Fin.sum_univ_three, zmod2_add_self]
  have h01 : ∀ v ∈ W, mE01.mulVec v ∈ W := fun v hv => by
    have hm : sigmaMat (f2E01 1) = mE01 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sigmaMat, f2E01, sigmaP, sigmaGL2, sigmaU, mE01]
    simpa [sigmaHom, hm] using hinv ⟨f2E01 1, f2E01 1, sq01, sq01⟩ v hv
  have sqS1 : f2S1 * f2S1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f2S1, Matrix.mul_apply, Fin.sum_univ_three]
  have hS1 : ∀ v ∈ W, mS1.mulVec v ∈ W := fun v hv => by
    have hm : sigmaMat f2S1 = mS1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaMat, f2S1, sigmaP, sigmaGL2, sigmaU, mS1]
    simpa [sigmaHom, hm] using hinv ⟨f2S1, f2S1, sqS1, sqS1⟩ v hv
  have proj0 : w 0 • (Pi.single 0 (1 : ℂ) : Vec3) ∈ W := by
    convert W.smul_mem (4⁻¹ : ℂ) (W.sub_mem (W.add_mem (W.sub_mem hwW (h12 w hwW)) (h02 w hwW))
      (h12 _ (h02 w hwW))) using 1
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, mulVec_mE02, mulVec_mE12, smul_eq_mul]
    rcases fin3_cases i with rfl | rfl | rfl <;> (first | (simp; done) | (simp; ring))
  have proj1 : w 1 • (Pi.single 1 (1 : ℂ) : Vec3) ∈ W := by
    convert W.smul_mem (4⁻¹ : ℂ) (W.sub_mem (W.sub_mem (W.add_mem hwW (h12 w hwW)) (h02 w hwW))
      (h12 _ (h02 w hwW))) using 1
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, mulVec_mE02, mulVec_mE12, smul_eq_mul]
    rcases fin3_cases i with rfl | rfl | rfl <;> (first | (simp; done) | (simp; ring))
  have proj2 : w 2 • (Pi.single 2 (1 : ℂ) : Vec3) ∈ W := by
    convert W.smul_mem (4⁻¹ : ℂ) (W.add_mem (W.sub_mem (W.sub_mem hwW (h12 w hwW)) (h02 w hwW))
      (h12 _ (h02 w hwW))) using 1
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, mulVec_mE02, mulVec_mE12, smul_eq_mul]
    rcases fin3_cases i with rfl | rfl | rfl <;> (first | (simp; done) | (simp; ring))
  have h1mem : (Pi.single 1 (1 : ℂ) : Vec3) ∈ W := by
    by_cases hc0 : w 0 ≠ 0
    · have he0 : (Pi.single 0 (1 : ℂ) : Vec3) ∈ W := by
        simpa [smul_smul, inv_mul_cancel₀ hc0] using W.smul_mem (w 0)⁻¹ proj0
      convert W.neg_mem (hS1 _ he0) using 1
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [mS1]
    · by_cases hc1 : w 1 ≠ 0
      · simpa [smul_smul, inv_mul_cancel₀ hc1] using W.smul_mem (w 1)⁻¹ proj1
      · have hc2 : w 2 ≠ 0 := fun h2 => hw0 (by ext i; fin_cases i <;> simp_all)
        have he2 : (Pi.single 2 (1 : ℂ) : Vec3) ∈ W := by
          simpa [smul_smul, inv_mul_cancel₀ hc2] using W.smul_mem (w 2)⁻¹ proj2
        convert h01 _ he2 using 1
        ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [mE01]
  have h0mem : (Pi.single 0 (1 : ℂ) : Vec3) ∈ W := by
    convert W.neg_mem (hS1 _ h1mem) using 1
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [mS1]
  have h2mem : (Pi.single 2 (1 : ℂ) : Vec3) ∈ W := by
    convert h01 _ h1mem using 1
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [mE01]
  refine eq_top_iff.mpr fun v _ => ?_
  rw [show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 by
    ext i; fin_cases i <;> simp]
  exact W.add_mem (W.add_mem (W.smul_mem _ h0mem) (W.smul_mem _ h1mem)) (W.smul_mem _ h2mem)

private def lowerU21 (c₀ c₁ : ZMod 2) : GL3 (ZMod 2) where
  val := !![1, 0, 0; 0, 1, 0; c₀, c₁, 1]
  inv := !![1, 0, 0; 0, 1, 0; c₀, c₁, 1]
  val_inv := by
    rcases zmod2_cases c₀ with rfl | rfl <;> rcases zmod2_cases c₁ with rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three,
          zmod2_add_self])
  inv_val := by
    rcases zmod2_cases c₀ with rfl | rfl <;> rcases zmod2_cases c₁ with rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three,
          zmod2_add_self])

private def lowerU12 (c₁ c₂ : ZMod 2) : GL3 (ZMod 2) where
  val := !![1, 0, 0; c₁, 1, 0; c₂, 0, 1]
  inv := !![1, 0, 0; c₁, 1, 0; c₂, 0, 1]
  val_inv := by
    rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three,
          zmod2_add_self])
  inv_val := by
    rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three,
          zmod2_add_self])

private def f2W0 : GL3 (ZMod 2) where
  val := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  inv := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma sigma_cuspidal_lowerU21 (v : Vec3)
    (h : ∀ c₀ c₁ : ZMod 2, sigmaHom (lowerU21 c₀ c₁) v = v) : v = 0 := by
  let w : Vec3 := sigmaHom f2W0 v
  have hw : ∀ c₀ c₁ : ZMod 2, (sigmaMat !![1, c₁, c₀; 0, 1, 0; 0, 0, 1]).mulVec w = w := by
    intro c₀ c₁
    have hmul : sigmaHom (f2W0 * lowerU21 c₀ c₁ * f2W0⁻¹) w = w := by
      simpa [w, map_mul] using congrArg (sigmaHom f2W0) (h c₀ c₁)
    have hval : (f2W0 * lowerU21 c₀ c₁ * f2W0⁻¹).1 = !![1, c₁, c₀; 0, 1, 0; 0, 0, 1] := by
      rcases zmod2_cases c₀ with rfl | rfl <;> rcases zmod2_cases c₁ with rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [f2W0, lowerU21, Matrix.mul_apply, Fin.sum_univ_three])
    change (sigmaMat (f2W0 * lowerU21 c₀ c₁ * f2W0⁻¹).1).mulVec w = w at hmul
    rwa [hval] at hmul
  have s01 : sigmaMat !![1, 0, 1; 0, 1, 0; 0, 0, 1] = mE02 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaMat, sigmaP, sigmaGL2, sigmaU, mE02]
  have s10 : sigmaMat !![1, 1, 0; 0, 1, 0; 0, 0, 1] = mE01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaMat, sigmaP, sigmaGL2, sigmaU, mE01]
  have s11 : sigmaMat !![1, 1, 1; 0, 1, 0; 0, 0, 1] = mE01 * mE02 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaMat, sigmaP, sigmaGL2, sigmaU, mE01, mE02, Matrix.mul_apply, Fin.sum_univ_three]
  have hsum : w + (sigmaMat !![1, 0, 1; 0, 1, 0; 0, 0, 1]).mulVec w +
      (sigmaMat !![1, 1, 0; 0, 1, 0; 0, 0, 1]).mulVec w +
      (sigmaMat !![1, 1, 1; 0, 1, 0; 0, 0, 1]).mulVec w = 0 := by
    rw [s01, s10, s11, ← Matrix.mulVec_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.zero_apply, mulVec_mE02, mulVec_mE01]
    rcases fin3_cases i with rfl | rfl | rfl <;> (dsimp; ring)
  rw [hw 1 0, hw 0 1, hw 1 1] at hsum
  have hw0 : w = 0 := by
    ext i; have hi := congrFun hsum i
    change w i + w i + w i + w i = 0 at hi
    exact (mul_eq_zero.mp (show (4 : ℂ) * w i = 0 by linear_combination hi)).resolve_left
      (by norm_num)
  calc v = sigmaHom f2W0⁻¹ w := by simp [w, ← Module.End.mul_apply, ← map_mul]
    _ = 0 := by rw [hw0, map_zero]

private lemma sigma_cuspidal_lowerU12 (v : Vec3)
    (h : ∀ c₁ c₂ : ZMod 2, sigmaHom (lowerU12 c₁ c₂) v = v) : v = 0 := by
  let w : Vec3 := sigmaHom f2W0 v
  have hw : ∀ c₁ c₂ : ZMod 2, (sigmaU c₁ c₂).mulVec w = w := by
    intro c₁ c₂
    have hmul : sigmaHom (f2W0 * lowerU12 c₁ c₂ * f2W0⁻¹) w = w := by
      simpa [w, map_mul] using congrArg (sigmaHom f2W0) (h c₁ c₂)
    have hval : (f2W0 * lowerU12 c₁ c₂ * f2W0⁻¹).1 = uMat c₁ c₂ := by
      rcases zmod2_cases c₁ with rfl | rfl <;> rcases zmod2_cases c₂ with rfl | rfl <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [f2W0, lowerU12, uMat, Matrix.mul_apply, Fin.sum_univ_three])
    change (sigmaMat (f2W0 * lowerU12 c₁ c₂ * f2W0⁻¹).1).mulVec w = w at hmul
    rwa [hval, sigmaMat_uMat] at hmul
  have hsum : w + (sigmaU 1 0).mulVec w + (sigmaU 0 1).mulVec w + (sigmaU 1 1).mulVec w = 0 := by
    have u10 : sigmaU 1 0 = mE12 := by simp [sigmaU]
    have u01 : sigmaU 0 1 = mE02 := by simp [sigmaU]
    have u11 : sigmaU 1 1 = mE12 * mE02 := by simp [sigmaU]
    rw [u10, u01, u11, ← Matrix.mulVec_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.zero_apply, mulVec_mE02, mulVec_mE12]
    rcases fin3_cases i with rfl | rfl | rfl <;> (dsimp; ring)
  rw [hw 1 0, hw 0 1, hw 1 1] at hsum
  have hw0 : w = 0 := by
    ext i; have hi := congrFun hsum i
    change w i + w i + w i + w i = 0 at hi
    exact (mul_eq_zero.mp (show (4 : ℂ) * w i = 0 by linear_combination hi)).resolve_left
      (by norm_num)
  calc v = sigmaHom f2W0⁻¹ w := by simp [w, ← Module.End.mul_apply, ← map_mul]
    _ = 0 := by rw [hw0, map_zero]

/-! ### Section 4: `K₀ = GL₃(ℤ₂)`, congruence subgroups `K_m`, `ZK`, and Cartan decomposition -/

private lemma z2_det_coe (M : Matrix (Fin 3) (Fin 3) ℤ_[2]) :
    ((Matrix.det M : ℤ_[2]) : F2) = Matrix.det (fun i j => (M i j : F2)) := by
  exact RingHom.map_det (PadicInt.Coe.ringHom (p := 2)) M

private lemma z2_norm_det_le_one (M : Matrix (Fin 3) (Fin 3) F2) (hM : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖Matrix.det M‖ ≤ 1 := by
  let MZ : Matrix (Fin 3) (Fin 3) ℤ_[2] := fun i j => ⟨M i j, hM i j⟩
  have h : Matrix.det M = ((Matrix.det MZ : ℤ_[2]) : F2) := (z2_det_coe MZ).symm
  rw [h]; exact PadicInt.norm_le_one (Matrix.det MZ)

private lemma z2_toZMod_sub (a b : ℤ_[2]) :
    PadicInt.toZMod (a - b) = PadicInt.toZMod a - PadicInt.toZMod b :=
  (PadicInt.toZMod (p := 2)).map_sub a b

private lemma z2_toZModPow_sub (n : ℕ) (a b : ℤ_[2]) :
    PadicInt.toZModPow n (a - b) = PadicInt.toZModPow n a - PadicInt.toZModPow n b :=
  (PadicInt.toZModPow (p := 2) n).map_sub a b

private lemma z2_toZMod_bit (c : ZMod 2) (h : ‖(if c = 0 then (0 : F2) else 1)‖ ≤ 1) :
    PadicInt.toZMod (⟨if c = 0 then (0 : F2) else 1, h⟩ : ℤ_[2]) = c := by
  rcases zmod2_cases c with rfl | rfl
  · have e : (⟨if (0 : ZMod 2) = 0 then (0 : F2) else 1, h⟩ : ℤ_[2]) = (0 : ℤ_[2]) :=
      Subtype.ext (by simp)
    rw [e, map_zero]
  · have e : (⟨if (1 : ZMod 2) = 0 then (0 : F2) else 1, h⟩ : ℤ_[2]) = (1 : ℤ_[2]) :=
      Subtype.ext (by simp)
    rw [e, map_one]

private def K0 : Subgroup (GL3 F2) where
  carrier := {g | (∀ i j, ‖g.1 i j‖ ≤ 1) ∧ (∀ i j, ‖(g⁻¹).1 i j‖ ≤ 1)}
  one_mem' := by
    constructor <;> intro i j <;>
      (by_cases h : i = j; (subst h; simp); simp [Matrix.one_apply_ne h])
  mul_mem' {a b} ha hb := by
    have hmul : ∀ A B : Matrix (Fin 3) (Fin 3) F2,
        (∀ i j, ‖A i j‖ ≤ 1) → (∀ i j, ‖B i j‖ ≤ 1) → ∀ i j, ‖(A * B) i j‖ ≤ 1 := by
      intro A B hA hB i j
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans
        (max_le ?_ ?_)) ?_) <;>
        (rw [norm_mul]; exact mul_le_one₀ (hA _ _) (norm_nonneg _) (hB _ _))
    exact ⟨hmul a.1 b.1 ha.1 hb.1,
      by simpa [mul_inv_rev] using hmul (b⁻¹).1 (a⁻¹).1 hb.2 ha.2⟩
  inv_mem' {a} ha := ⟨ha.2, ha.1⟩

private lemma norm_mat_mul_le (A B : Matrix (Fin 3) (Fin 3) F2) {cA cB : ℝ}
    (hcA : 0 ≤ cA) (_ : 0 ≤ cB)
    (hA : ∀ i j, ‖A i j‖ ≤ cA) (hB : ∀ i j, ‖B i j‖ ≤ cB) (i j : Fin 3) :
    ‖(A * B) i j‖ ≤ cA * cB := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans
    (max_le ?_ ?_)) ?_) <;>
    (rw [norm_mul]; exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) hcA)

private lemma mem_K0_of_norm_det (g : GL3 F2)
    (hg : ∀ i j, ‖g.1 i j‖ ≤ 1) (hdet : ‖Matrix.det g.1‖ = 1) : g ∈ K0 := by
  refine ⟨hg, fun i j => ?_⟩
  have hinv : (g⁻¹).1 = (Matrix.det g.1)⁻¹ • Matrix.adjugate g.1 := by
    have h1 : (g⁻¹).1 * (g.1 * ((Matrix.det g.1)⁻¹ • Matrix.adjugate g.1)) = (g⁻¹).1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
        inv_mul_cancel₀ (gl_det_ne_zero g), one_smul, Matrix.mul_one]
    have h2 : (g⁻¹).1 * g.1 = 1 := g.inv_val
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul] at h1
    exact h1.symm
  rw [hinv, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hdet, inv_one, one_mul,
    Matrix.adjugate_apply]
  have hdet3 : ∀ M : Matrix (Fin 3) (Fin 3) F2, (∀ a b, ‖M a b‖ ≤ 1) → ‖Matrix.det M‖ ≤ 1 := by
    intro M hM
    let MZ : Matrix (Fin 3) (Fin 3) Z2 := fun a b => ⟨M a b, hM a b⟩
    have heq : Matrix.det M = ((Matrix.det MZ : ℤ_[2]) : F2) := by
      exact (z2_det_coe MZ).symm
    rw [heq]; exact PadicInt.norm_le_one (Matrix.det MZ)
  refine hdet3 _ fun a b => ?_
  by_cases ha : a = j
  · subst ha; by_cases hb : b = i
    · subst hb; simp
    · simp [hb]
  · simp [ha, hg a b]

private lemma K0_norm_det (k : K0) : ‖Matrix.det k.1.1‖ = 1 := by
  have hle : ∀ A : Matrix (Fin 3) (Fin 3) F2, (∀ i j, ‖A i j‖ ≤ 1) → ‖Matrix.det A‖ ≤ 1 := by
    intro A hA
    let AZ : Matrix (Fin 3) (Fin 3) Z2 := fun i j => ⟨A i j, hA i j⟩
    have heq : Matrix.det A = ((Matrix.det AZ : ℤ_[2]) : F2) := by
      exact (z2_det_coe AZ).symm
    rw [heq]; exact PadicInt.norm_le_one (Matrix.det AZ)
  have h1 := hle k.1.1 k.2.1
  have h2 := hle (k.1⁻¹).1 k.2.2
  have hvi : k.1.1 * (k.1⁻¹).1 = 1 := k.1.val_inv
  have hprod : ‖Matrix.det k.1.1‖ * ‖Matrix.det (k.1⁻¹).1‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, hvi, Matrix.det_one, norm_one]
  refine le_antisymm h1 ?_
  by_contra hlt
  have hpos : 0 ≤ ‖Matrix.det (k.1⁻¹).1‖ := norm_nonneg _
  have : ‖Matrix.det k.1.1‖ * ‖Matrix.det (k.1⁻¹).1‖ < 1 := by
    rcases eq_or_lt_of_le hpos with h0 | hp
    · rw [← h0, mul_zero]; norm_num
    · calc ‖Matrix.det k.1.1‖ * ‖Matrix.det (k.1⁻¹).1‖
          < 1 * ‖Matrix.det (k.1⁻¹).1‖ := mul_lt_mul_of_pos_right (lt_of_not_ge hlt) hp
        _ ≤ 1 := by simpa using h2
  linarith

private noncomputable def redMat (A : Matrix (Fin 3) (Fin 3) F2) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  fun i j => PadicInt.toZMod ⟨A i j, hA i j⟩

private lemma redMat_mul (A B : Matrix (Fin 3) (Fin 3) F2)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1)
    (hAB : ∀ i j, ‖(A * B) i j‖ ≤ 1) :
    redMat (A * B) hAB = redMat A hA * redMat B hB := by
  ext i j
  let aZ : Matrix (Fin 3) (Fin 3) ℤ_[2] := fun r c => ⟨A r c, hA r c⟩
  let bZ : Matrix (Fin 3) (Fin 3) ℤ_[2] := fun r c => ⟨B r c, hB r c⟩
  have hab : (⟨(A * B) i j, hAB i j⟩ : ℤ_[2]) = (aZ * bZ) i j := by
    apply Subtype.ext
    have hcoe : (((aZ * bZ) i j : ℤ_[2]) : F2) =
        ((aZ i 0 : F2) * (bZ 0 j : F2) + (aZ i 1 : F2) * (bZ 1 j : F2)) +
          (aZ i 2 : F2) * (bZ 2 j : F2) := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, PadicInt.coe_add, PadicInt.coe_add,
        PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_mul]
    exact (by rw [Matrix.mul_apply, Fin.sum_univ_three] : (A * B) i j = _).trans hcoe.symm
  change PadicInt.toZMod (⟨(A * B) i j, hAB i j⟩ : ℤ_[2]) =
    ((redMat A hA) * (redMat B hB)) i j
  rw [hab, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    map_add, map_add, map_mul, map_mul, map_mul]; rfl

private lemma redMat_one (h1 : ∀ i j : Fin 3, ‖(1 : Matrix (Fin 3) (Fin 3) F2) i j‖ ≤ 1) :
    redMat 1 h1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    have he : (⟨(1 : Matrix (Fin 3) (Fin 3) F2) i i, h1 i i⟩ : ℤ_[2]) = (1 : ℤ_[2]) :=
      Subtype.ext (by simp)
    change PadicInt.toZMod (⟨(1 : Matrix (Fin 3) (Fin 3) F2) i i, h1 i i⟩ : ℤ_[2]) = _
    rw [he, map_one]; simp
  · have he : (⟨(1 : Matrix (Fin 3) (Fin 3) F2) i j, h1 i j⟩ : ℤ_[2]) = (0 : ℤ_[2]) :=
      Subtype.ext (by simp [Matrix.one_apply_ne h])
    change PadicInt.toZMod (⟨(1 : Matrix (Fin 3) (Fin 3) F2) i j, h1 i j⟩ : ℤ_[2]) = _
    rw [he, map_zero, Matrix.one_apply_ne h]

private noncomputable def redMod2 : K0 →* GL3 (ZMod 2) where
  toFun k :=
    { val := redMat k.1.1 k.2.1
      inv := redMat (k.1⁻¹).1 k.2.2
      val_inv := by
        have hvi : k.1.1 * (k.1⁻¹).1 = 1 := k.1.val_inv
        have h1 : ∀ (M : Matrix (Fin 3) (Fin 3) F2) (e : M = 1) (hM : ∀ i j, ‖M i j‖ ≤ 1),
            redMat M hM = 1 := by rintro _ rfl hM; exact redMat_one hM
        exact (redMat_mul _ _ k.2.1 k.2.2 (by rw [hvi]; exact K0.one_mem.1)).symm.trans (h1 _ hvi _)
      inv_val := by
        have hiv : (k.1⁻¹).1 * k.1.1 = 1 := k.1.inv_val
        have h1 : ∀ (M : Matrix (Fin 3) (Fin 3) F2) (e : M = 1) (hM : ∀ i j, ‖M i j‖ ≤ 1),
            redMat M hM = 1 := by rintro _ rfl hM; exact redMat_one hM
        exact (redMat_mul _ _ k.2.2 k.2.1 (by rw [hiv]; exact K0.one_mem.1)).symm.trans
          (h1 _ hiv _) }
  map_one' := by ext i j; exact congrFun (congrFun (redMat_one _) i) j
  map_mul' a b := by
    ext i j
    exact congrFun (congrFun (redMat_mul a.1.1 b.1.1 a.2.1 b.2.1 (K0.mul_mem a.2 b.2).1) i) j

private def Km (m : ℕ) : Subgroup (GL3 F2) where
  carrier := {g | g ∈ K0 ∧ ∀ i j, ‖(g.1 - 1) i j‖ ≤ (2 : ℝ) ^ (-(m : ℤ))}
  one_mem' := ⟨K0.one_mem, fun i j => by
      change ‖((1 : Matrix (Fin 3) (Fin 3) F2) - 1) i j‖ ≤ _; rw [sub_self]; simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨K0.mul_mem ha.1 hb.1, fun i j => ?_⟩
    have hrew : (a.1 * b.1 - 1) i j = ((a.1 - 1) * b.1) i j + (b.1 - 1) i j := by
      have : a.1 * b.1 - 1 = (a.1 - 1) * b.1 + (b.1 - 1) := by
          rw [Matrix.sub_mul, one_mul, sub_add_sub_cancel]
      rw [this, Matrix.add_apply]
    change ‖(a.1 * b.1 - 1) i j‖ ≤ _
    rw [hrew]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ (hb.2 i j))
    simpa using norm_mat_mul_le (a.1 - 1) b.1 (by positivity) zero_le_one ha.2 hb.1.1 i j
  inv_mem' {a} ha := by
    refine ⟨K0.inv_mem ha.1, fun i j => ?_⟩
    have hrew : ((a⁻¹).1 - 1) i j = -(((a⁻¹).1 * (a.1 - 1)) i j) := by
      have : (a⁻¹).1 - 1 = -((a⁻¹).1 * (a.1 - 1)) := by
        have hiv : (a⁻¹).1 * a.1 = 1 := a.inv_val
        rw [Matrix.mul_sub, hiv, Matrix.mul_one, neg_sub]
      rw [this, Matrix.neg_apply]
    rw [hrew, norm_neg]
    simpa using norm_mat_mul_le (a⁻¹).1 (a.1 - 1) zero_le_one (by positivity) ha.1.2 ha.2 i j

private lemma mem_Km_of_close {m : ℕ} (hm : 1 ≤ m) (g : GL3 F2)
    (h : ∀ i j, ‖(g.1 - 1) i j‖ ≤ (2 : ℝ) ^ (-(m : ℤ))) : g ∈ Km m := by
  have hhalf : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ)⁻¹ := by
    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(m : ℤ) ≤ -1)
  have hg : ∀ i j, ‖g.1 i j‖ ≤ 1 := fun i j => by
    have heq : g.1 i j = (g.1 - 1) i j + (1 : Matrix (Fin 3) (Fin 3) F2) i j := by simp
    rw [heq]
    refine (Padic.nonarchimedean _ _).trans (max_le ((h i j).trans (by linarith)) ?_)
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  let gZ : Matrix (Fin 3) (Fin 3) Z2 := fun i j => ⟨g.1 i j, hg i j⟩
  have hred1 : (PadicInt.toZMod (p := 2)).mapMatrix gZ = 1 := by
    ext i j
    have hlt : ‖g.1 i j - (1 : Matrix (Fin 3) (Fin 3) F2) i j‖ < 1 :=
      lt_of_le_of_lt ((h i j).trans hhalf) (by norm_num)
    have hker : gZ i j - ⟨(1 : Matrix (Fin 3) (Fin 3) F2) i j, K0.one_mem.1 i j⟩ ∈
        RingHom.ker (PadicInt.toZMod (p := 2)) := by
      rw [PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits.mpr hlt
    have heq : PadicInt.toZMod (gZ i j) =
        PadicInt.toZMod (⟨(1 : Matrix (Fin 3) (Fin 3) F2) i j, K0.one_mem.1 i j⟩ : Z2) :=
      sub_eq_zero.mp ((PadicInt.toZMod (p :=
          2)).map_sub (gZ i j) ⟨(1 : Matrix (Fin 3) (Fin 3) F2) i j, K0.one_mem.1 i j⟩ ▸ hker)
    change PadicInt.toZMod (gZ i j) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j
    rw [heq]; exact congrFun (congrFun (redMat_one K0.one_mem.1) i) j
  have hdet_mod : PadicInt.toZMod (Matrix.det gZ) = 1 := by
    rw [RingHom.map_det, hred1, Matrix.det_one]
  have hdetZ : ‖Matrix.det gZ‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    by_contra hlt
    have : Matrix.det gZ ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
      rw [PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits.mpr (lt_of_not_ge hlt)
    exact one_ne_zero (hdet_mod.symm.trans this)
  have hdet : ‖Matrix.det g.1‖ = 1 := by
    have : Matrix.det g.1 = ((Matrix.det gZ : ℤ_[2]) : F2) := by
      exact (z2_det_coe gZ).symm
    rw [this]; exact hdetZ
  exact ⟨mem_K0_of_norm_det g hg hdet, h⟩

private lemma Km_isOpen {m : ℕ} (hm : 1 ≤ m) : IsOpen (Km m : Set (GL3 F2)) := by
  have hset : (Km m : Set (GL3 F2)) =
      ⋂ (i : Fin 3) (j : Fin 3),
        (fun g : GL3 F2 => (g.1 - 1) i j) ⁻¹' Metric.ball (0 : F2) ((2 : ℝ) ^ (-(m : ℤ)) +
          (2 : ℝ) ^ (-((m : ℤ) + 1))) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    constructor
    · intro hg i j
      exact lt_of_le_of_lt (hg.2 i j) (lt_add_of_pos_right _ (by positivity))
    · intro h
      refine mem_Km_of_close hm g fun i j => ?_
      have hij := h i j
      rcases norm_F2_eq_zero_or_zpow ((g.1 - 1) i j) with h0 | ⟨k, hk⟩
      · rw [h0, norm_zero]; positivity
      · rw [hk] at hij ⊢
        have hkm : (m : ℤ) ≤ k := by
          by_contra hlt
          have hle : (2 : ℝ) ^ (-(m : ℤ) + 1) ≤ (2 : ℝ) ^ (-k) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h1 : (2 : ℝ) ^ (-(m : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
            rw [zpow_add₀ (by norm_num), zpow_one]; ring
          have h2 : (2 : ℝ) ^ (-((m : ℤ) + 1)) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(m : ℤ)) := by
            rw [show -((m : ℤ) + 1) = -(m : ℤ) + (-1) by omega,
              zpow_add₀ (by norm_num), zpow_neg_one]; ring
          have hpos : 0 < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
          linarith
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [hset]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    Metric.isOpen_ball.preimage ?_
  exact (continuous_entry i j).sub continuous_const

private lemma exists_Km_subset_open {U : Set (GL3 F2)} (hU : IsOpen U) (h1 : (1 : GL3 F2) ∈ U) :
    ∃ m : ℕ, 1 ≤ m ∧ (Km m : Set (GL3 F2)) ⊆ U := by
  rcases isOpen_induced_iff.mp hU with ⟨W, hW, rfl⟩
  rcases isOpen_prod_iff.mp hW (1 : Matrix (Fin 3) (Fin 3) F2)
      (MulOpposite.op (1 : Matrix (Fin 3) (Fin 3) F2)) h1 with ⟨W₁, W₂, hW₁, hW₂, h1₁, h1₂, hsub⟩
  have hmat_ball : ∀ {V : Set (Matrix (Fin 3) (Fin 3) F2)}, IsOpen V →
      (1 : Matrix (Fin 3) (Fin 3) F2) ∈ V →
      ∃ ε : ℝ, 0 < ε ∧ ∀ M : Matrix (Fin 3) (Fin 3) F2,
        (∀ i j, ‖(M - 1) i j‖ < ε) → M ∈ V := by
    intro V hV h1V
    let oneM : Matrix (Fin 3) (Fin 3) F2 := 1
    rcases isOpen_pi_iff.mp hV oneM h1V with ⟨I, u, hu, hIu⟩
    have hrow : ∀ i : Fin 3, ∃ δ : ℝ, 0 < δ ∧
        (i ∈ I → ∀ r : Fin 3 → F2, (∀ j, ‖r j - oneM i j‖ < δ) →
          r ∈ u i) := by
      intro i
      by_cases hi : i ∈ I
      · rcases isOpen_pi_iff.mp (hu i hi).1 (oneM i) (hu i hi).2 with
          ⟨J, v, hv, hJv⟩
        have hcol : ∀ j : Fin 3, ∃ η : ℝ, 0 < η ∧
            (j ∈ J → Metric.ball (oneM i j) η ⊆ v j) := by
          intro j
          by_cases hj : j ∈ J
          · rcases Metric.isOpen_iff.mp (hv j hj).1 _ (hv j hj).2 with ⟨η, hη, hb⟩
            exact ⟨η, hη, fun _ => hb⟩
          · exact ⟨1, one_pos, fun h => False.elim (hj h)⟩
        choose η hη hsubJ using hcol
        refine ⟨min (η 0) (min (η 1) (η 2)), lt_min (hη 0) (lt_min (hη 1) (hη 2)),
          fun _ r hr => hJv fun j hj => hsubJ j hj (Metric.mem_ball.mpr ?_)⟩
        rw [dist_eq_norm]
        refine lt_of_lt_of_le (hr j) ?_
        rcases fin3_cases j with rfl | rfl | rfl
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      · exact ⟨1, one_pos, fun h => False.elim (hi h)⟩
    choose δ hδ hsubI using hrow
    refine ⟨min (δ 0) (min (δ 1) (δ 2)), lt_min (hδ 0) (lt_min (hδ 1) (hδ 2)),
      fun M hM => hIu fun i hi => hsubI i hi (M i) fun j => lt_of_lt_of_le (hM i j) ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  rcases hmat_ball hW₁ h1₁ with ⟨ε₁, hε₁, hb₁⟩
  have hW₂' : IsOpen ((MulOpposite.op : Matrix (Fin 3) (Fin 3) F2 → _) ⁻¹' W₂) :=
    hW₂.preimage MulOpposite.continuous_op
  rcases hmat_ball hW₂' h1₂ with ⟨ε₂, hε₂, hb₂⟩
  obtain ⟨k, hk⟩ := exists_two_pow_neg_lt (lt_min hε₁ hε₂)
  have hle : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < min ε₁ ε₂ := lt_of_le_of_lt
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -((k + 1 : ℕ) : ℤ) ≤ -(k : ℤ))) hk
  refine ⟨k + 1, by omega, fun g hg => hsub (Set.mk_mem_prod
    (hb₁ g.1 fun i j => lt_of_le_of_lt (hg.2 i j) (lt_of_lt_of_le hle (min_le_left _ _)))
    (hb₂ (g⁻¹).1 fun i j => lt_of_le_of_lt (((Km (k + 1)).inv_mem hg).2 i j)
      (lt_of_lt_of_le hle (min_le_right _ _))))⟩

private lemma Km_normal_in_K0 (m : ℕ) (k : K0) {u : GL3 F2} (hu : u ∈ Km m) :
    k.1 * u * k.1⁻¹ ∈ Km m := by
  refine ⟨K0.mul_mem (K0.mul_mem k.2 hu.1) (K0.inv_mem k.2), fun i j => ?_⟩
  have hrew : ((k.1 * u * k.1⁻¹).1 - 1) i j = (k.1.1 * (u.1 - 1) * (k.1⁻¹).1) i j := by
    have he : k.1.1 * u.1 * (k.1⁻¹).1 - 1 = k.1.1 * (u.1 - 1) * (k.1⁻¹).1 := by
      have hvi : k.1.1 * (k.1⁻¹).1 = 1 := k.1.val_inv
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hvi]
    exact congrFun (congrFun he i) j
  rw [hrew]
  have h1 := norm_mat_mul_le k.1.1 (u.1 - 1) zero_le_one (by positivity) k.2.1 hu.2
  simpa using norm_mat_mul_le (k.1.1 * (u.1 - 1)) (k.1⁻¹).1 (by positivity) zero_le_one
    (fun a b => by simpa using h1 a b) k.2.2 i j

private lemma Km_mono {m n : ℕ} (h : m ≤ n) : Km n ≤ Km m := fun _ hg =>
  ⟨hg.1, fun i j => (hg.2 i j).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩

private lemma Km1_subset_ker_redMod2 {u : GL3 F2} (hu : u ∈ Km 1) :
    redMod2 ⟨u, hu.1⟩ = 1 := by
  have h1m : ∀ a b : Fin 3, ‖(1 : Matrix (Fin 3) (Fin 3) F2) a b‖ ≤ 1 := fun a b => by
    by_cases h : a = b; (· subst h; simp); (· simp [Matrix.one_apply_ne h])
  apply Units.ext; ext i j
  have hdiff : ‖u.1 i j - (1 : Matrix (Fin 3) (Fin 3) F2) i j‖ < 1 :=
    lt_of_le_of_lt (hu.2 i j) (by norm_num)
  let uz : ℤ_[2] := ⟨u.1 i j, hu.1.1 i j⟩
  let oz : ℤ_[2] := ⟨(1 : Matrix (Fin 3) (Fin 3) F2) i j, h1m i j⟩
  have hker : uz - oz ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
    rw [PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits.mpr hdiff
  have heq : PadicInt.toZMod uz = PadicInt.toZMod oz :=
    sub_eq_zero.mp ((z2_toZMod_sub uz oz).symm.trans hker)
  exact heq.trans (congrFun (congrFun (redMat_one h1m) i) j)

private lemma exists_finset_left_cosets (H : Subgroup (GL3 F2)) (hHK : H ≤ K0) (N : ℕ)
    (_ : Km N ≤ H) :
    ∃ R : Finset (GL3 F2),
      R.Nonempty ∧
      (∀ r ∈ R, r ∈ H) ∧
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁⁻¹ * r₂ ∈ Km N → r₁ = r₂) ∧
      (∀ h ∈ H, ∃ r ∈ R, r⁻¹ * h ∈ Km N) := by
  let code : H → Matrix (Fin 3) (Fin 3) (ZMod (2 ^ N)) := fun h i j =>
    PadicInt.toZModPow N ⟨h.1.1 i j, (hHK h.2).1 i j⟩
  have hsame : ∀ h₁ h₂ : H, code h₁ = code h₂ → h₁.1⁻¹ * h₂.1 ∈ Km N := by
    intro h₁ h₂ hc
    refine ⟨K0.mul_mem (K0.inv_mem (hHK h₁.2)) (hHK h₂.2), fun i j => ?_⟩
    have hdiff : ∀ a b, ‖(h₂.1.1 - h₁.1.1) a b‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) := fun a b => by
      have hz : PadicInt.toZModPow N
          (⟨h₂.1.1 a b, (hHK h₂.2).1 a b⟩ - ⟨h₁.1.1 a b, (hHK h₁.2).1 a b⟩) = 0 := by
        exact (z2_toZModPow_sub N _ _).trans (sub_eq_zero.mpr (congrFun (congrFun hc a) b).symm)
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow] at hz
      exact (PadicInt.norm_le_pow_iff_mem_span_pow _ N).mpr hz
    have hrew : ((h₁.1⁻¹ * h₂.1).1 - 1) i j = ((h₁.1⁻¹).1 * (h₂.1.1 - h₁.1.1)) i j := by
      have he : (h₁.1⁻¹).1 * h₂.1.1 - 1 = (h₁.1⁻¹).1 * (h₂.1.1 - h₁.1.1) := by
        have hiv : (h₁.1⁻¹).1 * h₁.1.1 = 1 := h₁.1.inv_val; rw [Matrix.mul_sub, hiv]
      exact congrFun (congrFun he i) j
    rw [hrew]
    simpa using norm_mat_mul_le (h₁.1⁻¹).1 (h₂.1.1 - h₁.1.1) zero_le_one (by positivity)
      (hHK h₁.2).2 hdiff i j
  have hrange : (Set.range code).Finite := Set.toFinite _
  classical
  let pick : Set.range code → GL3 F2 := fun y => (y.2.choose : GL3 F2)
  let R : Finset (GL3 F2) := hrange.toFinset.attach.image
    (fun y => (pick ⟨y.1, hrange.mem_toFinset.mp y.2⟩))
  have hR_mem : ∀ r ∈ R, r ∈ H := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨y, _, rfl⟩
    exact (⟨y.1, hrange.mem_toFinset.mp y.2⟩ : Set.range code).2.choose.2
  have hR_cov : ∀ h ∈ H, ∃ r ∈ R, r⁻¹ * h ∈ Km N := by
    intro h hh
    have hy : code ⟨h, hh⟩ ∈ hrange.toFinset := hrange.mem_toFinset.mpr ⟨⟨h, hh⟩, rfl⟩
    let s : Set.range code := ⟨code ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩⟩
    refine ⟨pick s, Finset.mem_image.mpr ⟨⟨code ⟨h, hh⟩, hy⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    exact hsame s.2.choose ⟨h, hh⟩ s.2.choose_spec
  have hR_ne : R.Nonempty := by
    rcases hR_cov 1 H.one_mem with ⟨r, hr, _⟩; exact ⟨r, hr⟩
  have hR_disj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁⁻¹ * r₂ ∈ Km N → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ h12
    rcases Finset.mem_image.mp hr₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨y₂, _, rfl⟩
    let s₁ : Set.range code := ⟨y₁.1, hrange.mem_toFinset.mp y₁.2⟩
    let s₂ : Set.range code := ⟨y₂.1, hrange.mem_toFinset.mp y₂.2⟩
    suffices hs : y₁.1 = y₂.1 by
      have : s₁ = s₂ := Subtype.ext hs
      change pick s₁ = pick s₂; rw [this]
    rw [← s₁.2.choose_spec, ← s₂.2.choose_spec]
    ext a b
    have hsub : ‖(s₂.2.choose.1.1 - s₁.2.choose.1.1) a b‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
      have hrew : (s₂.2.choose.1.1 - s₁.2.choose.1.1) a b =
          (s₁.2.choose.1.1 * ((s₁.2.choose.1⁻¹ * s₂.2.choose.1).1 - 1)) a b := by
        have : s₂.2.choose.1.1 - s₁.2.choose.1.1 =
            s₁.2.choose.1.1 * ((s₁.2.choose.1⁻¹).1 * s₂.2.choose.1.1 - 1) := by
          have hvi : s₁.2.choose.1.1 * (s₁.2.choose.1⁻¹).1 = 1 := s₁.2.choose.1.val_inv
          rw [Matrix.mul_sub, ← Matrix.mul_assoc, hvi, Matrix.one_mul, Matrix.mul_one]
        exact congrFun (congrFun this a) b
      rw [hrew]
      simpa using norm_mat_mul_le s₁.2.choose.1.1 _ zero_le_one (by positivity)
        (hHK s₁.2.choose.2).1 h12.2 a b
    have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow
      (⟨s₂.2.choose.1.1 a b, (hHK s₂.2.choose.2).1 a b⟩ -
        ⟨s₁.2.choose.1.1 a b, (hHK s₁.2.choose.2).1 a b⟩) N).mp hsub
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker] at hmem
    exact (sub_eq_zero.mp ((z2_toZModPow_sub N _ _).symm.trans hmem)).symm
  exact ⟨R, hR_ne, hR_mem, hR_disj, hR_cov⟩

private noncomputable def zScalar (t : ℤ) : GL3 F2 where
  val := ((2 : F2) ^ t) • (1 : Matrix (Fin 3) (Fin 3) F2)
  inv := ((2 : F2) ^ (-t)) • (1 : Matrix (Fin 3) (Fin 3) F2)
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, zpow_neg,
      mul_inv_cancel₀ (zpow_ne_zero t two_ne_zero_F2), one_smul]
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, zpow_neg,
      inv_mul_cancel₀ (zpow_ne_zero t two_ne_zero_F2), one_smul]

private lemma zScalar_zero : zScalar 0 = 1 := by apply Units.ext; simp [zScalar]

private lemma zScalar_add (s t : ℤ) : zScalar (s + t) = zScalar s * zScalar t := by
  apply Units.ext
  change ((2 : F2) ^ (s + t)) • (1 : Matrix (Fin 3) (Fin 3) F2) =
    (((2 : F2) ^ s) • 1) * (((2 : F2) ^ t) • 1)
  rw [zpow_add₀ two_ne_zero_F2, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]

private lemma zScalar_inv (t : ℤ) : (zScalar t)⁻¹ = zScalar (-t) := by
  apply Units.ext; rfl

private lemma zScalar_comm (t : ℤ) (g : GL3 F2) : zScalar t * g = g * zScalar t := by
  apply Units.ext
  change (((2 : F2) ^ t) • (1 : Matrix (Fin 3) (Fin 3) F2)) * g.1 = g.1 * (((2 : F2) ^ t) • 1)
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

private lemma zScalar_det (t : ℤ) : Matrix.det (zScalar t).1 = (2 : F2) ^ (3 * t) := by
  change Matrix.det (((2 : F2) ^ t) • (1 : Matrix (Fin 3) (Fin 3) F2)) = (2 : F2) ^ (3 * t)
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← zpow_natCast, ← zpow_mul]
  congr 1; omega

private def ZK : Subgroup (GL3 F2) where
  carrier := {g | ∃ (t : ℤ) (k : K0), g = zScalar t * k.1}
  one_mem' := ⟨0, 1, by simp [zScalar_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, k₁, rfl⟩ ⟨t₂, k₂, rfl⟩
    refine ⟨t₁ + t₂, k₁ * k₂, ?_⟩
    calc (zScalar t₁ * k₁.1) * (zScalar t₂ * k₂.1)
        = zScalar t₁ * ((k₁.1 * zScalar t₂) * k₂.1) := by simp only [mul_assoc]
      _ = (zScalar t₁ * zScalar t₂) * (k₁.1 * k₂.1) := by
          rw [← zScalar_comm t₂ k₁.1]; simp only [mul_assoc]
      _ = zScalar (t₁ + t₂) * (k₁ * k₂).1 := by rw [zScalar_add]; rfl
  inv_mem' := by
    rintro _ ⟨t, k, rfl⟩
    refine ⟨-t, k⁻¹, ?_⟩
    rw [mul_inv_rev, zScalar_inv, zScalar_comm]; rfl

private lemma ZK_unique {t₁ t₂ : ℤ} {k₁ k₂ : K0}
    (h : zScalar t₁ * k₁.1 = zScalar t₂ * k₂.1) : t₁ = t₂ ∧ k₁ = k₂ := by
  have hd : ‖Matrix.det (zScalar t₁ * k₁.1).1‖ = ‖Matrix.det (zScalar t₂ * k₂.1).1‖ := by rw [h]
  simp only [Units.val_mul, Matrix.det_mul, norm_mul, K0_norm_det, mul_one, zScalar_det,
    norm_two_zpow] at hd
  have hinj : -(3 * t₁) = -(3 * t₂) := zpow_right_injective₀ (by norm_num) (by norm_num) hd
  have ht : t₁ = t₂ := by omega
  subst ht
  exact ⟨rfl, Subtype.ext (mul_left_cancel h)⟩

private noncomputable def sigmaTilde : ZK →* (Vec3 →ₗ[ℂ] Vec3) where
  toFun h := sigmaHom (redMod2 h.2.choose_spec.choose)
  map_one' := by
    have h1 := (ZK.one_mem : (1 : GL3 F2) ∈ ZK).choose_spec.choose_spec
    have hk : (ZK.one_mem : (1 : GL3 F2) ∈ ZK).choose_spec.choose = 1 :=
      (ZK_unique (k₂ := 1) (t₂ := 0) (h1.symm.trans (by simp [zScalar_zero]))).2
    change sigmaHom (redMod2 _) = 1; rw [hk, map_one, map_one]
  map_mul' a b := by
    have ha := a.2.choose_spec.choose_spec
    have hb := b.2.choose_spec.choose_spec
    have hab := (a * b).2.choose_spec.choose_spec
    set ta := a.2.choose; set ka := a.2.choose_spec.choose
    set tb := b.2.choose; set kb := b.2.choose_spec.choose
    set tab := (a * b).2.choose; set kab := (a * b).2.choose_spec.choose
    have hprod : zScalar tab * kab.1 = zScalar (ta + tb) * (ka * kb).1 := by
      calc zScalar tab * kab.1 = a.1 * b.1 := hab.symm
        _ = (zScalar ta * ka.1) * (zScalar tb * kb.1) := by rw [ha, hb]
        _ = zScalar ta * ((ka.1 * zScalar tb) * kb.1) := by simp only [mul_assoc]
        _ = zScalar (ta + tb) * (ka * kb).1 := by
            rw [← zScalar_comm tb ka.1, zScalar_add]; simp only [mul_assoc, Subgroup.coe_mul]
    have hk : kab = ka * kb := (ZK_unique hprod).2
    change sigmaHom (redMod2 kab) = sigmaHom (redMod2 ka) * sigmaHom (redMod2 kb)
    rw [hk, map_mul, map_mul]

private lemma sigmaTilde_zScalar_mul (t : ℤ) (k : K0) :
    sigmaTilde ⟨zScalar t * k.1, ⟨t, k, rfl⟩⟩ = sigmaHom (redMod2 k) := by
  have hmem : zScalar t * k.1 ∈ ZK := ⟨t, k, rfl⟩
  have hk : hmem.choose_spec.choose = k := (ZK_unique hmem.choose_spec.choose_spec.symm).2
  change sigmaHom (redMod2 hmem.choose_spec.choose) = _
  rw [hk]

private lemma sigmaTilde_of_K0 (k : K0) :
    sigmaTilde ⟨k.1, ⟨0, k, by simp [zScalar_zero]⟩⟩ = sigmaHom (redMod2 k) := by
  have := sigmaTilde_zScalar_mul 0 k
  simpa [zScalar_zero] using this

private lemma sigmaTilde_of_Km1 {u : GL3 F2} (hu : u ∈ Km 1) :
    sigmaTilde ⟨u, ⟨0, ⟨u, hu.1⟩, by simp [zScalar_zero]⟩⟩ = 1 := by
  rw [sigmaTilde_of_K0 ⟨u, hu.1⟩, Km1_subset_ker_redMod2 hu, map_one]

private noncomputable def diagGL (a b c : F2) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : GL3 F2 where
  val := Matrix.diagonal ![a, b, c]
  inv := Matrix.diagonal ![a⁻¹, b⁻¹, c⁻¹]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, inv_mul_cancel₀ hc]

private noncomputable def diagPow (a b : ℕ) : GL3 F2 :=
  diagGL ((2 : F2) ^ a) ((2 : F2) ^ b) 1
    (pow_ne_zero a two_ne_zero_F2) (pow_ne_zero b two_ne_zero_F2) one_ne_zero

private noncomputable def dMat (n : ℕ) : GL3 F2 := diagPow n 0

private lemma permGL_mem_K0 (σ : Equiv.Perm (Fin 3)) :
    let P : Matrix (Fin 3) (Fin 3) F2 := fun i j => if σ j = i then 1 else 0
    ∃ k : K0, k.1.1 = P := by
  intro P
  let Q : Matrix (Fin 3) (Fin 3) F2 := fun i j => if σ i = j then 1 else 0
  have hPQ : P * Q = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ.symm i)]
    · dsimp only [P, Q]; rw [σ.apply_symm_apply, if_pos rfl, one_mul]
    · intro k _ hk; dsimp only [P]
      rw [if_neg (fun e => hk (by rw [← e, σ.symm_apply_apply])), zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hQP : Q * P = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ i)]
    · dsimp only [P, Q]; rw [if_pos rfl, one_mul]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun e => h (σ.injective e.symm)), if_neg h]
    · intro k _ hk; dsimp only [Q]; rw [if_neg hk.symm, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  refine ⟨⟨⟨P, Q, hPQ, hQP⟩, fun i j => ?_, fun i j => ?_⟩, rfl⟩
  · change ‖if σ j = i then (1 : F2) else 0‖ ≤ 1; split_ifs <;> simp
  · change ‖if σ i = j then (1 : F2) else 0‖ ≤ 1; split_ifs <;> simp

private lemma perm_mul_entry (σ₁ σ₂ : Equiv.Perm (Fin 3)) (A P Q : Matrix (Fin 3) (Fin 3) F2)
    (hP : P = fun i j => if σ₁ j = i then (1 : F2) else 0)
    (hQ : Q = fun i j => if σ₂ j = i then (1 : F2) else 0) (i j : Fin 3) :
    (P * A * Q) i j = A (σ₁.symm i) (σ₂ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ₂ j)]
  · rw [hQ]; dsimp only; rw [if_pos rfl, mul_one, Matrix.mul_apply,
      Finset.sum_eq_single (σ₁.symm i)]
    · rw [hP]; dsimp only; rw [σ₁.apply_symm_apply, if_pos rfl, one_mul]
    · intro k _ hk; rw [hP]; dsimp only
      rw [if_neg (fun e => hk (by rw [← e, σ₁.symm_apply_apply])), zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro k _ hk; rw [hQ]; dsimp only; rw [if_neg (fun e => hk e.symm), mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private noncomputable def singleM (i j : Fin 3) (x : F2) : Matrix (Fin 3) (Fin 3) F2 :=
  fun r c => if r = i ∧ c = j then x else 0

private lemma transvGL_mem_K0 (i j : Fin 3) (hij : i ≠ j) (x : F2) (hx : ‖x‖ ≤ 1) :
    ∃ k : K0, k.1.1 = 1 + singleM i j x := by
  have hmul : ∀ a b : F2, (1 + singleM i j a) * (1 + singleM i j b) =
      1 + singleM i j (a + b) := fun a b => by
    have h0 : singleM i j a * singleM i j b = 0 := by
      ext r c; rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [singleM]
      by_cases h1 : r = i ∧ k = j
      · rw [if_pos h1, if_neg (fun h2 => hij (h2.1.symm.trans h1.2)), mul_zero]
      · rw [if_neg h1, zero_mul]
    have hadd : singleM i j a + singleM i j b = singleM i j (a + b) := by
      ext r c; dsimp only [singleM, Matrix.add_apply]; split_ifs <;> simp
    calc (1 + singleM i j a) * (1 + singleM i j b)
        = 1 + (singleM i j b + singleM i j a) + singleM i j a * singleM i j b := by noncomm_ring
      _ = 1 + singleM i j (a + b) := by rw [h0, add_zero, add_comm (singleM i j b), hadd]
  have h0s : singleM i j 0 = 0 := by ext r c; dsimp only [singleM]; simp
  have hnorm : ∀ a : F2, ‖a‖ ≤ 1 → ∀ r c : Fin 3, ‖(1 + singleM i j a) r c‖ ≤ 1 := by
    intro a ha r c; change ‖(1 : Matrix (Fin 3) (Fin 3) F2) r c + singleM i j a r c‖ ≤ 1
    dsimp only [singleM]
    by_cases h : r = i ∧ c = j
    · rw [if_pos h, Matrix.one_apply_ne (h.1.symm ▸ h.2.symm ▸ hij), zero_add]; exact ha
    · rw [if_neg h, add_zero]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [Matrix.one_apply_ne hrc]
  exact ⟨⟨⟨1 + singleM i j x, 1 + singleM i j (-x),
    by simp [hmul, h0s], by simp [hmul, h0s]⟩, hnorm x hx, hnorm (-x) (by simpa using hx)⟩, rfl⟩

private lemma block2_elim (M E1 E2 : Matrix (Fin 3) (Fin 3) F2)
    (b02 : M 0 2 = 0) (b12 : M 1 2 = 0) (b20 : M 2 0 = 0) (b21 : M 2 1 = 0) (b22 : M 2 2 = 1)
    (h11 : M 1 1 ≠ 0)
    (hE1 : E1 = 1 + singleM 0 1 (-(M 0 1 / M 1 1)))
    (hE2 : E2 = 1 + singleM 1 0 (-(M 1 0 / M 1 1))) :
    E1 * M * E2 = Matrix.diagonal ![M 0 0 - M 0 1 * (M 1 0 / M 1 1), M 1 1, 1] := by
  subst hE1; subst hE2
  have h1 : ∀ i j : Fin 3,
      ((1 + singleM 0 1 (-(M 0 1 / M 1 1))) * M) i j =
      if i = 0 then M 0 j - (M 0 1 / M 1 1) * M 1 j else M i j := fun i j => by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_three, singleM]; (first | done | ring))
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three, h1, h1, h1]
     dsimp [singleM, Matrix.diagonal]
     (first
      | (simp [b02, b12, b20, b21, b22]; done)
      | (simp [b02, b12]; (first | (ring; done) | (field_simp [h11]; (first | done | ring))))))

private lemma block3_elim (M R1 R0 C0 C1 : Matrix (Fin 3) (Fin 3) F2) (h22 : M 2 2 = 1)
    (hR0 : R0 = 1 + singleM 0 2 (-M 0 2)) (hR1 : R1 = 1 + singleM 1 2 (-M 1 2))
    (hC0 : C0 = 1 + singleM 2 0 (-M 2 0)) (hC1 : C1 = 1 + singleM 2 1 (-M 2 1)) :
    let G := R1 * R0 * M * (C0 * C1)
    G 0 2 = 0 ∧ G 1 2 = 0 ∧ G 2 0 = 0 ∧ G 2 1 = 0 ∧ G 2 2 = 1 := by
  subst hR0; subst hR1; subst hC0; subst hC1
  have hstep : ∀ i j : Fin 3,
      ((1 + singleM 1 2 (-M 1 2)) * (1 + singleM 0 2 (-M 0 2)) * M *
        ((1 + singleM 2 0 (-M 2 0)) * (1 + singleM 2 1 (-M 2 1)))) i j =
      ((if i = 0 then M 0 j - M 0 2 * M 2 j
        else if i = 1 then M 1 j - M 1 2 * M 2 j else M 2 j) +
       (if j = 0 then (if i = 0 then M 0 2 - M 0 2 * M 2 2
          else if i = 1 then M 1 2 - M 1 2 * M 2 2 else M 2 2) * (-M 2 0)
        else if j = 1 then (if i = 0 then M 0 2 - M 0 2 * M 2 2
          else if i = 1 then M 1 2 - M 1 2 * M 2 2 else M 2 2) * (-M 2 1) else 0)) := by
    intro i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_three, singleM]; (first | done | ring))
  exact ⟨(hstep 0 2).trans (by simp [h22]), (hstep 1 2).trans (by simp [h22]),
    (hstep 2 0).trans (by simp [h22]), (hstep 2 1).trans (by simp [h22]),
    (hstep 2 2).trans (by simp [h22])⟩

private lemma cartan_step1 (g : GL3 F2) :
    ∃ (c : ℤ) (kA kB : K0) (g₃ : GL3 F2),
      g₃ = kA.1 * (zScalar (-c) * g) * kB.1 ∧
      (g₃.1 0 2 = 0 ∧ g₃.1 1 2 = 0 ∧ g₃.1 2 0 = 0 ∧ g₃.1 2 1 = 0 ∧ g₃.1 2 2 = 1) ∧
      (∀ i j, ‖g₃.1 i j‖ ≤ 1) := by
  have hne : (Finset.univ : Finset (Fin 3 × Fin 3)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨⟨i₀, j₀⟩, _, hmax₀⟩ :=
    Finset.exists_max_image Finset.univ (fun ij : Fin 3 × Fin 3 => ‖g.1 ij.1 ij.2‖) hne
  have hg0 : g.1 i₀ j₀ ≠ 0 := by
    intro h0
    have hall : ∀ i j, g.1 i j = 0 := fun i j => norm_le_zero_iff.mp
      (by simpa [h0] using hmax₀ (i, j) (Finset.mem_univ _))
    have : g.1 = 0 := by ext i j; exact hall i j
    exact (gl_det_ne_zero g) (by simp [this])
  obtain ⟨c, u₀, hu₀, hgu₀⟩ := exists_zpow_unit (g.1 i₀ j₀) hg0
  obtain ⟨pL, hpL⟩ := permGL_mem_K0 (Equiv.swap i₀ 2)
  obtain ⟨pR, hpR⟩ := permGL_mem_K0 (Equiv.swap j₀ 2)
  let g₁ : GL3 F2 := pL.1 * (zScalar (-c) * g) * pR.1
  have hg₁_ent : ∀ i j, g₁.1 i j =
      (2 : F2) ^ (-c) * g.1 (Equiv.swap i₀ 2 i) (Equiv.swap j₀ 2 j) := fun i j => by
    have h1 := perm_mul_entry (Equiv.swap i₀ 2) (Equiv.swap j₀ 2) ((zScalar (-c)).1 * g.1)
      pL.1.1 pR.1.1 hpL hpR i j
    have hs : ∀ a b, ((zScalar (-c)).1 * g.1) a b = (2 : F2) ^ (-c) * g.1 a b := fun a b => by
      change ((((2 : F2) ^ (-c)) • (1 : Matrix (Fin 3) (Fin 3) F2)) * g.1) a b = _
      rw [Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul]
    change (pL.1.1 * ((zScalar (-c)).1 * g.1) * pR.1.1) i j = _
    rw [h1, Equiv.symm_swap, hs]
  have hg₁_norm : ∀ i j, ‖g₁.1 i j‖ ≤ 1 := fun i j => by
    rw [hg₁_ent, norm_mul, norm_two_zpow, neg_neg]
    have hle := hmax₀ (Equiv.swap i₀ 2 i, Equiv.swap j₀ 2 j) (Finset.mem_univ _)
    rw [hgu₀, norm_mul, norm_two_zpow, show ‖(u₀ : F2)‖ = 1 from hu₀, mul_one] at hle
    calc (2 : ℝ) ^ c * ‖g.1 (Equiv.swap i₀ 2 i) (Equiv.swap j₀ 2 j)‖
        ≤ (2 : ℝ) ^ c * (2 : ℝ) ^ (-c) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have hg₁_22 : g₁.1 2 2 = (u₀ : F2) := by
    rw [hg₁_ent, Equiv.swap_apply_right, Equiv.swap_apply_right, hgu₀, ← mul_assoc,
      ← zpow_add₀ two_ne_zero_F2, neg_add_cancel, zpow_zero, one_mul]
  have hu₀0 : (u₀ : F2) ≠ 0 := fun h => by
      have hn : ‖(u₀ : F2)‖ = 1 := hu₀; rw [h, norm_zero] at hn; norm_num at hn
  have hu₀_inv : ‖(u₀ : F2)⁻¹‖ = 1 := by rw [norm_inv]; simpa using hu₀
  let sC : K0 := ⟨diagGL 1 1 (u₀ : F2)⁻¹ one_ne_zero one_ne_zero (inv_ne_zero hu₀0),
    by
      have hd : ∀ (x : F2), ‖x‖ = 1 → ∀ i j : Fin 3,
          ‖(Matrix.diagonal ![1, 1, x] : Matrix (Fin 3) (Fin 3) F2) i j‖ ≤ 1 := by
        intro x hx i j; by_cases h : i = j
        · subst h; rcases fin3_cases i with rfl | rfl | rfl <;> simp [hx]
        · simp [Matrix.diagonal_apply_ne _ h]
      refine ⟨hd (u₀ : F2)⁻¹ hu₀_inv, fun i j => ?_⟩
      change ‖(Matrix.diagonal ![(1 : F2)⁻¹, 1⁻¹, ((u₀ : F2)⁻¹)⁻¹]) i j‖ ≤ 1
      rw [inv_one, inv_inv]; exact hd (u₀ : F2) (show ‖(u₀ : F2)‖ = 1 from hu₀) i j⟩
  let g₂ : GL3 F2 := g₁ * sC.1
  have hg₂_22 : g₂.1 2 2 = 1 := by
    simp [g₂, sC, diagGL, Matrix.mul_apply, Fin.sum_univ_three, hg₁_22, mul_inv_cancel₀ hu₀0]
  have hg₂_norm : ∀ i j, ‖g₂.1 i j‖ ≤ 1 := fun i j => by
    have h := norm_mat_mul_le g₁.1 sC.1.1 zero_le_one zero_le_one hg₁_norm sC.2.1 i j
    rw [mul_one] at h; exact h
  obtain ⟨r0, hr0⟩ := transvGL_mem_K0 0 2 (by
      intro h; cases h) (-g₂.1 0 2) (by simpa using hg₂_norm 0 2)
  obtain ⟨r1, hr1⟩ := transvGL_mem_K0 1 2 (by
      intro h; cases h) (-g₂.1 1 2) (by simpa using hg₂_norm 1 2)
  obtain ⟨c0, hc0⟩ := transvGL_mem_K0 2 0 (by
      intro h; cases h) (-g₂.1 2 0) (by simpa using hg₂_norm 2 0)
  obtain ⟨c1, hc1⟩ := transvGL_mem_K0 2 1 (by
      intro h; cases h) (-g₂.1 2 1) (by simpa using hg₂_norm 2 1)
  let kA : K0 := r1 * r0 * pL
  let kB : K0 := pR * sC * (c0 * c1)
  have hg₃_eq : kA.1 * (zScalar (-c) * g) * kB.1 = (r1.1 * r0.1) * g₂ * (c0.1 * c1.1) := by
    dsimp only [kA, kB, g₂, g₁]; simp only [Subgroup.coe_mul, mul_assoc]
  have hg₃_block : (kA.1 * (zScalar (-c) * g) * kB.1).1 0 2 = 0 ∧
      (kA.1 * (zScalar (-c) * g) * kB.1).1 1 2 = 0 ∧
      (kA.1 * (zScalar (-c) * g) * kB.1).1 2 0 = 0 ∧
      (kA.1 * (zScalar (-c) * g) * kB.1).1 2 1 = 0 ∧
      (kA.1 * (zScalar (-c) * g) * kB.1).1 2 2 = 1 := by
    rw [hg₃_eq]; exact block3_elim g₂.1 r1.1.1 r0.1.1 c0.1.1 c1.1.1 hg₂_22 hr0 hr1 hc0 hc1
  have hg₃_norm : ∀ i j, ‖(kA.1 * (zScalar (-c) * g) * kB.1).1 i j‖ ≤ 1 := fun i j => by
    rw [hg₃_eq]
    have hL : ∀ a b, ‖((r1.1 * r0.1).1 * g₂.1) a b‖ ≤ 1 := fun a b => by
      have h := norm_mat_mul_le (r1.1 * r0.1).1 g₂.1 zero_le_one zero_le_one
        (K0.mul_mem r1.2 r0.2).1 hg₂_norm a b
      rwa [mul_one] at h
    have hR := norm_mat_mul_le ((r1.1 * r0.1).1 * g₂.1) (c0.1 * c1.1).1 zero_le_one zero_le_one
      hL (K0.mul_mem c0.2 c1.2).1 i j
    rwa [mul_one] at hR
  exact ⟨c, kA, kB, kA.1 * (zScalar (-c) * g) * kB.1, rfl, hg₃_block, hg₃_norm⟩

private lemma cartan_decomp (g : GL3 F2) :
    ∃ (c : ℤ) (k₁ k₂ : K0) (a b : ℕ), b ≤ a ∧
      g = zScalar c * k₁.1 * diagPow a b * k₂.1 := by
  obtain ⟨c, kA, kB, g₃, hg₃_def, hg₃_block, hg₃_norm⟩ := cartan_step1 g
  let S2 : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 0), (1, 1)}
  obtain ⟨⟨i₁, j₁⟩, hmem₁, hmax₁⟩ :=
    Finset.exists_max_image S2 (fun ij : Fin 3 × Fin 3 => ‖g₃.1 ij.1 ij.2‖) ⟨(0, 0), by simp [S2]⟩
  have hg₃_ne : g₃.1 i₁ j₁ ≠ 0 := fun h0 => by
    have hz : ∀ p ∈ S2, g₃.1 p.1 p.2 = 0 := fun p hp =>
      norm_le_zero_iff.mp (by simpa [h0] using hmax₁ p hp)
    have : Matrix.det g₃.1 = 0 := by
      rw [Matrix.det_fin_three]
      simp [hz (0, 0) (by simp [S2]), hz (0, 1) (by simp [S2]),
        hz (1, 0) (by simp [S2]), hz (1, 1) (by simp [S2]),
        hg₃_block.1, hg₃_block.2.1, hg₃_block.2.2.1, hg₃_block.2.2.2.1]
    exact (gl_det_ne_zero g₃) this
  obtain ⟨bz, u₁, hu₁, hgu₁⟩ := exists_zpow_unit (g₃.1 i₁ j₁) hg₃_ne
  have hbz_nn : 0 ≤ bz := by
    have hle := hg₃_norm i₁ j₁
    rw [hgu₁, norm_mul, norm_two_zpow, show ‖(u₁ : F2)‖ = 1 from hu₁, mul_one] at hle
    by_contra hlt
    have : (1 : ℝ) < (2 : ℝ) ^ (-bz) := one_lt_zpow₀ (by norm_num) (by omega)
    linarith
  let b : ℕ := bz.toNat
  have hbz : (b : ℤ) = bz := Int.toNat_of_nonneg hbz_nn
  have hi₁_ne2 : i₁ ≠ 2 := by
    simp only [S2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem₁
    rcases hmem₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hj₁_ne2 : j₁ ≠ 2 := by
    simp only [S2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem₁
    rcases hmem₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  obtain ⟨qL, hqL⟩ := permGL_mem_K0 (Equiv.swap i₁ 1)
  obtain ⟨qR, hqR⟩ := permGL_mem_K0 (Equiv.swap j₁ 1)
  have hswL2 : Equiv.swap i₁ 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne hi₁_ne2.symm (by omega)
  have hswR2 : Equiv.swap j₁ 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne hj₁_ne2.symm (by omega)
  let g₄ : GL3 F2 := qL.1 * g₃ * qR.1
  have hg₄_ent : ∀ i j, g₄.1 i j = g₃.1 (Equiv.swap i₁ 1 i) (Equiv.swap j₁ 1 j) := by
    intro i j
    have h1 := perm_mul_entry (Equiv.swap i₁ 1) (Equiv.swap j₁ 1) g₃.1 qL.1.1 qR.1.1 hqL hqR i j
    rwa [Equiv.symm_swap] at h1
  have hg₄_block : g₄.1 0 2 = 0 ∧ g₄.1 1 2 = 0 ∧ g₄.1 2 0 = 0 ∧ g₄.1 2 1 = 0 ∧ g₄.1 2 2 = 1 := by
    have h0L : Equiv.swap i₁ 1 0 ≠ 2 := fun e => by
      have := congrArg (Equiv.swap i₁ 1) e; simp [hswL2] at this
    have h0R : Equiv.swap j₁ 1 0 ≠ 2 := fun e => by
      have := congrArg (Equiv.swap j₁ 1) e; simp [hswR2] at this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hg₄_ent, hswR2]
      generalize Equiv.swap i₁ 1 0 = r at h0L
      rcases fin3_cases r with rfl | rfl | rfl; exact hg₃_block.1; exact hg₃_block.2.1;
          exact False.elim (h0L rfl)
    · rw [hg₄_ent, hswR2, Equiv.swap_apply_right]
      rcases fin3_cases i₁ with rfl | rfl | rfl; exact hg₃_block.1; exact hg₃_block.2.1;
          exact False.elim (hi₁_ne2 rfl)
    · rw [hg₄_ent, hswL2]
      generalize Equiv.swap j₁ 1 0 = r at h0R
      rcases fin3_cases r with rfl | rfl | rfl; exact hg₃_block.2.2.1; exact hg₃_block.2.2.2.1;
          exact False.elim (h0R rfl)
    · rw [hg₄_ent, hswL2, Equiv.swap_apply_right]
      rcases fin3_cases j₁ with rfl | rfl | rfl; exact hg₃_block.2.2.1; exact hg₃_block.2.2.2.1;
          exact False.elim (hj₁_ne2 rfl)
    · rw [hg₄_ent, hswL2, hswR2, hg₃_block.2.2.2.2]
  have hg₄_11 : g₄.1 1 1 = (2 : F2) ^ b * (u₁ : F2) := by
    rw [hg₄_ent, Equiv.swap_apply_right, Equiv.swap_apply_right, hgu₁, ← zpow_natCast, hbz]
  have hg₄_sub : ∀ p ∈ S2, ‖g₄.1 p.1 p.2‖ ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
    intro p hp
    rw [hg₄_ent]
    have hmem' : (Equiv.swap i₁ 1 p.1, Equiv.swap j₁ 1 p.2) ∈ S2 := by
      have hneL : p.1 ≠ 2 → Equiv.swap i₁ 1 p.1 ≠ 2 := fun h e =>
        h (by simpa [hswL2] using congrArg (Equiv.swap i₁ 1) e)
      have hneR : p.2 ≠ 2 → Equiv.swap j₁ 1 p.2 ≠ 2 := fun h e =>
        h (by simpa [hswR2] using congrArg (Equiv.swap j₁ 1) e)
      simp only [S2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
      have hpL : p.1 ≠ 2 := by
          rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro h; cases h)
      have hpR : p.2 ≠ 2 := by
          rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)
      have a := hneL hpL; have d := hneR hpR
      generalize Equiv.swap i₁ 1 p.1 = x at a
      generalize Equiv.swap j₁ 1 p.2 = y at d
      rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
        (first | exact False.elim (a rfl) | exact False.elim (d rfl) | simp)
    have := hmax₁ _ hmem'
    rwa [hgu₁, norm_mul, norm_two_zpow, show ‖(u₁ : F2)‖ = 1 from hu₁, mul_one, ← hbz] at this
  have h11_ne : g₄.1 1 1 ≠ 0 := by
    rw [hg₄_11]
    exact mul_ne_zero (pow_ne_zero b two_ne_zero_F2)
      (fun h => by have hn : ‖(u₁ : F2)‖ = 1 := hu₁; rw [h, norm_zero] at hn; norm_num at hn)
  have h11_norm : ‖g₄.1 1 1‖ = (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [hg₄_11, norm_mul, norm_two_pow, show ‖(u₁ : F2)‖ = 1 from hu₁, mul_one]
  have hq01 : ‖-(g₄.1 0 1 / g₄.1 1 1)‖ ≤ 1 := by
    rw [norm_neg, norm_div, h11_norm, div_le_one (by positivity)]
    exact hg₄_sub (0, 1) (by simp [S2])
  have hq10 : ‖-(g₄.1 1 0 / g₄.1 1 1)‖ ≤ 1 := by
    rw [norm_neg, norm_div, h11_norm, div_le_one (by positivity)]
    exact hg₄_sub (1, 0) (by simp [S2])
  obtain ⟨eL, heL⟩ := transvGL_mem_K0 0 1 (by intro h; cases h) (-(g₄.1 0 1 / g₄.1 1 1)) hq01
  obtain ⟨eR, heR⟩ := transvGL_mem_K0 1 0 (by intro h; cases h) (-(g₄.1 1 0 / g₄.1 1 1)) hq10
  let d00 : F2 := g₄.1 0 0 - g₄.1 0 1 * (g₄.1 1 0 / g₄.1 1 1)
  have hg₅ : (eL.1 * g₄ * eR.1).1 = Matrix.diagonal ![d00, g₄.1 1 1, 1] :=
    block2_elim g₄.1 eL.1.1 eR.1.1 hg₄_block.1 hg₄_block.2.1 hg₄_block.2.2.1
      hg₄_block.2.2.2.1 hg₄_block.2.2.2.2 h11_ne heL heR
  have hd00_ne : d00 ≠ 0 := fun h0 => (gl_det_ne_zero (eL.1 * g₄ * eR.1)) (by
    rw [hg₅]; simp [Matrix.det_diagonal, Fin.prod_univ_three, h0])
  have hd00_le : ‖d00‖ ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
    dsimp only [d00]; rw [sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le (hg₄_sub (0, 0) (by simp [S2])) ?_)
    rw [norm_neg, norm_mul]
    calc ‖g₄.1 0 1‖ * ‖g₄.1 1 0 / g₄.1 1 1‖
        ≤ (2 : ℝ) ^ (-(b : ℤ)) * 1 :=
          mul_le_mul (hg₄_sub (0, 1) (by simp [S2])) (by simpa using hq10)
            (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-(b : ℤ)) := mul_one _
  obtain ⟨az, u₂, hu₂, hdu₂⟩ := exists_zpow_unit d00 hd00_ne
  have hba_z : (b : ℤ) ≤ az := by
    rw [hdu₂, norm_mul, norm_two_zpow, show ‖(u₂ : F2)‖ = 1 from hu₂, mul_one] at hd00_le
    by_contra hlt
    have : (2 : ℝ) ^ (-(b : ℤ)) < (2 : ℝ) ^ (-az) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    linarith
  let a : ℕ := az.toNat
  have haz : (a : ℤ) = az := Int.toNat_of_nonneg (by omega)
  have hba : b ≤ a := by omega
  have hd_unit : ∀ (x y : F2), ‖x‖ = 1 → ‖y‖ = 1 →
      ∀ i j : Fin 3, ‖(Matrix.diagonal ![x, y, 1] : Matrix (Fin 3) (Fin 3) F2) i j‖ ≤ 1 := by
    intro x y hx hy i j
    by_cases hij : i = j
    · subst hij; rcases fin3_cases i with rfl | rfl | rfl <;> simp [hx, hy]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hu₁0 : (u₁ : F2) ≠ 0 := fun h => by
    have hn : ‖(u₁ : F2)‖ = 1 := hu₁; rw [h, norm_zero] at hn; norm_num at hn
  have hu₂0 : (u₂ : F2) ≠ 0 := fun h => by
    have hn : ‖(u₂ : F2)‖ = 1 := hu₂; rw [h, norm_zero] at hn; norm_num at hn
  let sD : K0 := ⟨diagGL (u₂ : F2) (u₁ : F2) 1 hu₂0 hu₁0 one_ne_zero,
    ⟨hd_unit _ _ hu₂ hu₁, fun i j => by
      change ‖(Matrix.diagonal ![(u₂ : F2)⁻¹, (u₁ : F2)⁻¹, (1 : F2)⁻¹]) i j‖ ≤ 1
      rw [inv_one]
      have h2i : ‖(u₂ : F2)⁻¹‖ = 1 := by rw [norm_inv, show ‖(u₂ : F2)‖ = 1 from hu₂, inv_one]
      have h1i : ‖(u₁ : F2)⁻¹‖ = 1 := by rw [norm_inv, show ‖(u₁ : F2)‖ = 1 from hu₁, inv_one]
      exact hd_unit _ _ h2i h1i i j⟩⟩
  have hdu₂' : d00 = (2 : F2) ^ a * (u₂ : F2) := by rw [hdu₂, ← zpow_natCast, haz]
  have hdiag : eL.1 * g₄ * eR.1 = diagPow a b * sD.1 := by
    apply Units.ext
    change (eL.1 * g₄ * eR.1).1 = Matrix.diagonal ![(2 : F2) ^ a, (2 : F2) ^ b, 1] *
      Matrix.diagonal ![(u₂ : F2), (u₁ : F2), 1]
    rw [hg₅, Matrix.diagonal_mul_diagonal]; congr 1; ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [hdu₂', hg₄_11]
  let uL : K0 := eL * qL * kA
  let uR : K0 := kB * qR * eR
  have hcomb : uL.1 * ((zScalar c)⁻¹ * g) * uR.1 = diagPow a b * sD.1 := by
    rw [zScalar_inv c]
    calc (eL.1 * qL.1 * kA.1) * (zScalar (-c) * g) * (kB.1 * qR.1 * eR.1)
        = eL.1 * (qL.1 * (kA.1 * (zScalar (-c) * g) * kB.1) * qR.1) * eR.1 := by
            simp only [mul_assoc]
      _ = eL.1 * g₄ * eR.1 := by rw [← hg₃_def]
      _ = diagPow a b * sD.1 := hdiag
  refine ⟨c, uL⁻¹, sD * uR⁻¹, a, b, hba, ?_⟩
  have h1 : (zScalar c)⁻¹ * g = uL.1⁻¹ * (diagPow a b * sD.1) * uR.1⁻¹ := by
    rw [← hcomb]; group
  calc g = zScalar c * ((zScalar c)⁻¹ * g) := by group
    _ = zScalar c * (uL.1⁻¹ * (diagPow a b * sD.1) * uR.1⁻¹) := by rw [h1]
    _ = zScalar c * (uL⁻¹ : K0).1 * diagPow a b * (sD * uR⁻¹ : K0).1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]

private noncomputable def lowerGL21 (x y : F2) : GL3 F2 :=
  have hm : ∀ a₁ b₁ a₂ b₂ : F2,
      (!![1, 0, 0; 0, 1, 0; a₁, b₁, 1] : Matrix (Fin 3) (Fin 3) F2) *
        !![1, 0, 0; 0, 1, 0; a₂, b₂, 1] = !![1, 0, 0; 0, 1, 0; a₁ + a₂, b₁ + b₂, 1] := by
    intro a₁ b₁ a₂ b₂; ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  ⟨!![1, 0, 0; 0, 1, 0; x, y, 1], !![1, 0, 0; 0, 1, 0; -x, -y, 1],
    by rw [hm]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
         rcases fin3_cases j with rfl | rfl | rfl <;> simp,
    by rw [hm]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
         rcases fin3_cases j with rfl | rfl | rfl <;> simp⟩

private noncomputable def lowerGL12 (x y : F2) : GL3 F2 :=
  have hm : ∀ a₁ b₁ a₂ b₂ : F2,
      (!![1, 0, 0; a₁, 1, 0; b₁, 0, 1] : Matrix (Fin 3) (Fin 3) F2) *
        !![1, 0, 0; a₂, 1, 0; b₂, 0, 1] = !![1, 0, 0; a₁ + a₂, 1, 0; b₁ + b₂, 0, 1] := by
    intro a₁ b₁ a₂ b₂; ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  ⟨!![1, 0, 0; x, 1, 0; y, 0, 1], !![1, 0, 0; -x, 1, 0; -y, 0, 1],
    by rw [hm]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
         rcases fin3_cases j with rfl | rfl | rfl <;> simp,
    by rw [hm]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
         rcases fin3_cases j with rfl | rfl | rfl <;> simp⟩

private lemma redMod2_entry (k : K0) (i j : Fin 3) :
    (redMod2 k).1 i j = PadicInt.toZMod ⟨k.1.1 i j, k.2.1 i j⟩ := rfl

private lemma toZMod_eq_of_val {x y : F2} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : x = y) :
    PadicInt.toZMod ⟨x, hx⟩ = PadicInt.toZMod ⟨y, hy⟩ := by
  congr 1; exact Subtype.ext h

private lemma toZMod_val_eq {x : F2} (hx : ‖x‖ ≤ 1) {c : ZMod 2}
    (h : (c = 0 ∧ x = 0) ∨ (c = 1 ∧ x = 1)) : PadicInt.toZMod ⟨x, hx⟩ = c := by
  rcases h with ⟨rfl, hx0⟩ | ⟨rfl, hx1⟩
  · rw [toZMod_eq_of_val hx (by simp) hx0]; exact map_zero PadicInt.toZMod
  · rw [toZMod_eq_of_val hx (by simp) hx1]; exact map_one PadicInt.toZMod

private lemma toZMod_ite_bit (c : ZMod 2) {x : F2} (hx : ‖x‖ ≤ 1)
    (he : x = if c = 0 then 0 else 1) : PadicInt.toZMod ⟨x, hx⟩ = c := by
  refine toZMod_val_eq hx ?_
  rcases zmod2_cases c with rfl | rfl
  · exact Or.inl ⟨rfl, by simp [he]⟩
  · exact Or.inr ⟨rfl, by simp [he]⟩

private lemma redMod2_lowerGL21 (c₀ c₁ : ZMod 2)
    (hk : lowerGL21 (if c₀ = 0 then 0 else 1) (if c₁ = 0 then 0 else 1) ∈ K0) :
    redMod2 ⟨lowerGL21 (if c₀ = 0 then 0 else 1) (if c₁ = 0 then 0 else 1), hk⟩ =
      lowerU21 c₀ c₁ := by
  apply Units.ext; ext i j; rw [redMod2_entry]
  rcases fin3_cases i with rfl | rfl | rfl
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact toZMod_val_eq _ (Or.inr ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inr ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact toZMod_ite_bit c₀ _ rfl
    · exact toZMod_ite_bit c₁ _ rfl
    · exact toZMod_val_eq _ (Or.inr ⟨rfl, rfl⟩)

private lemma redMod2_lowerGL12 (c₁ c₂ : ZMod 2)
    (hk : lowerGL12 (if c₁ = 0 then 0 else 1) (if c₂ = 0 then 0 else 1) ∈ K0) :
    redMod2 ⟨lowerGL12 (if c₁ = 0 then 0 else 1) (if c₂ = 0 then 0 else 1), hk⟩ =
      lowerU12 c₁ c₂ := by
  apply Units.ext; ext i j; rw [redMod2_entry]
  rcases fin3_cases i with rfl | rfl | rfl
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact toZMod_val_eq _ (Or.inr ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact toZMod_ite_bit c₁ _ rfl
    · exact toZMod_val_eq _ (Or.inr ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact toZMod_ite_bit c₂ _ rfl
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inr ⟨rfl, rfl⟩)

private lemma cuspidal_vanish {m a b : ℕ} (hm : 1 ≤ m) (hba : b ≤ a) (ha : 2 * m - 1 ≤ a)
    (v : Vec3)
    (hfix : ∀ (u : GL3 F2), u ∈ Km m →
      ∀ (hconj : diagPow a b * u * (diagPow a b)⁻¹ ∈ K0),
        sigmaHom (redMod2 ⟨diagPow a b * u * (diagPow a b)⁻¹, hconj⟩) v = v) :
    v = 0 := by
  let bit : ZMod 2 → F2 := fun c => if c = 0 then 0 else 1
  have hbn : ∀ c : ZMod 2, ‖bit c‖ ≤ 1 := fun c => by dsimp [bit]; split_ifs <;> simp
  have ha0 : (2 : F2) ^ a ≠ 0 := pow_ne_zero a two_ne_zero_F2
  have hb0 : (2 : F2) ^ b ≠ 0 := pow_ne_zero b two_ne_zero_F2
  by_cases hbm : m ≤ b
  · apply sigma_cuspidal_lowerU21 v; intro c₀ c₁
    have hx : ‖bit c₀ * (2 : F2) ^ a‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [norm_mul, norm_two_pow]
      exact (mul_le_of_le_one_left (by positivity) (hbn c₀)).trans
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hy : ‖bit c₁ * (2 : F2) ^ b‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [norm_mul, norm_two_pow]
      exact (mul_le_of_le_one_left (by positivity) (hbn c₁)).trans
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    let u := lowerGL21 (bit c₀ * (2 : F2) ^ a) (bit c₁ * (2 : F2) ^ b)
    have hu : u ∈ Km m := mem_Km_of_close hm u fun i j => by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        (first
         | (simp [u, lowerGL21]; done)
         | (simpa [u, lowerGL21] using hx)
         | (simpa [u, lowerGL21] using hy))
    let u0 := lowerGL21 (bit c₀) (bit c₁)
    have hce : diagPow a b * u * (diagPow a b)⁻¹ = u0 := by
      apply Units.ext; ext i j
      change (Matrix.diagonal ![(2 : F2) ^ a, (2 : F2) ^ b, 1] * u.1 *
        Matrix.diagonal ![((2 : F2) ^ a)⁻¹, ((2 : F2) ^ b)⁻¹, 1⁻¹]) i j = u0.1 i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [u, u0, lowerGL21]
    have hu0 : u0 ∈ K0 := by
      constructor <;> intro i j <;>
        (rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
          simp [u0, lowerGL21, hbn])
    have hconj : diagPow a b * u * (diagPow a b)⁻¹ ∈ K0 := hce ▸ hu0
    have hred : redMod2 ⟨diagPow a b * u * (diagPow a b)⁻¹, hconj⟩ = lowerU21 c₀ c₁ := by
      rw [show (⟨diagPow a b * u * (diagPow a b)⁻¹, hconj⟩ : K0) = ⟨u0, hu0⟩ from Subtype.ext hce]
      exact redMod2_lowerGL21 c₀ c₁ hu0
    simpa [hred] using hfix u hu hconj
  · have hab : m ≤ a - b := by omega
    apply sigma_cuspidal_lowerU12 v; intro c₁ c₂
    have hx : ‖bit c₁ * (2 : F2) ^ (a - b)‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [norm_mul, norm_two_pow]
      exact (mul_le_of_le_one_left (by positivity) (hbn c₁)).trans
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hy : ‖bit c₂ * (2 : F2) ^ a‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [norm_mul, norm_two_pow]
      exact (mul_le_of_le_one_left (by positivity) (hbn c₂)).trans
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    let u := lowerGL12 (bit c₁ * (2 : F2) ^ (a - b)) (bit c₂ * (2 : F2) ^ a)
    have hu : u ∈ Km m := mem_Km_of_close hm u fun i j => by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        (first
         | (simp [u, lowerGL12]; done)
         | (simpa [u, lowerGL12] using hx)
         | (simpa [u, lowerGL12] using hy))
    let u0 := lowerGL12 (bit c₁) (bit c₂)
    have hpow : (2 : F2) ^ b * ((2 : F2) ^ (a - b) * ((2 : F2) ^ a)⁻¹) = 1 := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hba, mul_inv_cancel₀ ha0]
    have hce : diagPow a b * u * (diagPow a b)⁻¹ = u0 := by
      apply Units.ext; ext i j
      change (Matrix.diagonal ![(2 : F2) ^ a, (2 : F2) ^ b, 1] * u.1 *
        Matrix.diagonal ![((2 : F2) ^ a)⁻¹, ((2 : F2) ^ b)⁻¹, 1⁻¹]) i j = u0.1 i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        (first
          | (simp [u, u0, lowerGL12]; done)
          | (dsimp [u, u0, lowerGL12]
             calc (2 : F2) ^ b * (bit c₁ * (2 : F2) ^ (a - b)) * ((2 : F2) ^ a)⁻¹
                 = bit c₁ * ((2 : F2) ^ b * ((2 : F2) ^ (a - b) * ((2 : F2) ^ a)⁻¹)) := by ring
               _ = bit c₁ := by rw [hpow, mul_one]))
    have hu0 : u0 ∈ K0 := by
      constructor <;> intro i j <;>
        (rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
          simp [u0, lowerGL12, hbn])
    have hconj : diagPow a b * u * (diagPow a b)⁻¹ ∈ K0 := hce ▸ hu0
    have hred : redMod2 ⟨diagPow a b * u * (diagPow a b)⁻¹, hconj⟩ = lowerU12 c₁ c₂ := by
      rw [show (⟨diagPow a b * u * (diagPow a b)⁻¹, hconj⟩ : K0) = ⟨u0, hu0⟩ from Subtype.ext hce]
      exact redMod2_lowerGL12 c₁ c₂ hu0
    simpa [hred] using hfix u hu hconj

/-! ### Section 5: Depth-zero supercuspidal `(π, V) = c-ind_{ZK}^{GL₃(ℚ₂)}(σ̃)` -/

private def VSub : Submodule ℂ (GL3 F2 → Vec3) where
  carrier := {f | (∀ (h : ZK) (g : GL3 F2), f (h.1 * g) = sigmaTilde h (f g)) ∧
    ∃ S : Finset (GL3 F2), ∀ g : GL3 F2, f g ≠ 0 → ∃ s ∈ S, g * s⁻¹ ∈ ZK}
  zero_mem' := ⟨fun _ _ => by simp, ∅, fun _ h => False.elim (h rfl)⟩
  add_mem' := by
    rintro f₁ f₂ ⟨he₁, S₁, hS₁⟩ ⟨he₂, S₂, hS₂⟩
    classical
    refine ⟨fun h g => by simp [he₁, he₂], S₁ ∪ S₂, fun g hg => ?_⟩
    by_cases h1 : f₁ g ≠ 0
    · rcases hS₁ g h1 with ⟨s, hs, hgs⟩; exact ⟨s, Finset.mem_union_left _ hs, hgs⟩
    · have h2 : f₂ g ≠ 0 := fun h2 => hg (by simp [Classical.not_not.mp h1, h2])
      rcases hS₂ g h2 with ⟨s, hs, hgs⟩; exact ⟨s, Finset.mem_union_right _ hs, hgs⟩
  smul_mem' := by
    rintro c f ⟨he, S, hS⟩
    refine ⟨fun h g => by simp [he], S, fun g hg => hS g fun h0 => hg (by simp [h0])⟩

private abbrev VSpace : Type := ↥VSub

private lemma mem_Gpts (g : GL3 F2) : g ∈ groupG.pts F2 := by simp [groupG_pts]

private noncomputable def piRep : Representation ℂ (groupG.pts F2) VSpace where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g.1),
        fun h x => by simpa [mul_assoc] using f.2.1 h (x * g.1),
        by
          rcases f.2.2 with ⟨S, hS⟩
          classical
          refine ⟨S.image (fun s => s * g.1⁻¹), fun x hx => ?_⟩
          rcases hS (x * g.1) hx with ⟨s, hs, hxs⟩
          exact ⟨s * g.1⁻¹, Finset.mem_image_of_mem _ hs, by simpa [mul_assoc] using hxs⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x i; simp
  map_mul' g₁ g₂ := by ext f x i; simp [mul_assoc]

private noncomputable def singleCoset (s : GL3 F2) (v : Vec3) : VSpace := by
  classical
  refine ⟨fun g => if h : g * s⁻¹ ∈ ZK then sigmaTilde ⟨g * s⁻¹, h⟩ v else 0, ?_, ?_⟩
  · intro h g
    by_cases hgs : g * s⁻¹ ∈ ZK
    · have h2 : h.1 * g * s⁻¹ ∈ ZK := by
        rw [mul_assoc]; exact ZK.mul_mem h.2 hgs
      dsimp only; rw [dif_pos h2, dif_pos hgs, ← Module.End.mul_apply, ← map_mul]
      have he : (⟨h.1 * g * s⁻¹, h2⟩ : ZK) = h * ⟨g * s⁻¹, hgs⟩ := Subtype.ext (mul_assoc _ _ _)
      rw [he]
    · have h2 : h.1 * g * s⁻¹ ∉ ZK := fun hm => hgs (by
        have := ZK.mul_mem (ZK.inv_mem h.2) hm
        simpa [mul_assoc] using this)
      dsimp only; rw [dif_neg h2, dif_neg hgs, map_zero]
  · refine ⟨{s}, fun g hg => ⟨s, Finset.mem_singleton_self s, ?_⟩⟩
    by_contra hnot; dsimp only at hg; rw [dif_neg hnot] at hg; exact hg rfl

private lemma singleCoset_self (s : GL3 F2) (v : Vec3) : (singleCoset s v).1 s = v := by
  classical
  change (if h : s * s⁻¹ ∈ ZK then sigmaTilde ⟨s * s⁻¹, h⟩ v else 0) = v
  have h1 : s * s⁻¹ ∈ ZK := by rw [mul_inv_cancel]; exact ZK.one_mem
  rw [dif_pos h1, show (⟨s * s⁻¹, h1⟩ : ZK) = 1 from Subtype.ext (mul_inv_cancel s), map_one]
  rfl

private lemma singleCoset_of_mem (s : GL3 F2) (v : Vec3) (h : ZK) :
    (singleCoset s v).1 (h.1 * s) = sigmaTilde h v := by
  rw [(singleCoset s v).2.1 h s, singleCoset_self]

private lemma singleCoset_of_not_mem (s : GL3 F2) (v : Vec3) {g : GL3 F2}
    (hg : g * s⁻¹ ∉ ZK) : (singleCoset s v).1 g = 0 := by
  classical
  change (if h : g * s⁻¹ ∈ ZK then sigmaTilde ⟨g * s⁻¹, h⟩ v else 0) = 0
  exact dif_neg hg

private lemma singleCoset_zero (s : GL3 F2) : singleCoset s 0 = 0 := by
  apply Subtype.ext; ext g i
  by_cases hg : g * s⁻¹ ∈ ZK
  · have e := singleCoset_of_mem s 0 ⟨g * s⁻¹, hg⟩
    rw [inv_mul_cancel_right, map_zero] at e; exact congrFun e i
  · exact congrFun (singleCoset_of_not_mem s 0 hg) i

private lemma singleCoset_add (s : GL3 F2) (v₁ v₂ : Vec3) :
    singleCoset s (v₁ + v₂) = singleCoset s v₁ + singleCoset s v₂ := by
  apply Subtype.ext; ext g i
  by_cases hg : g * s⁻¹ ∈ ZK
  · have e0 := singleCoset_of_mem s (v₁ + v₂) ⟨g * s⁻¹, hg⟩
    have e1 := singleCoset_of_mem s v₁ ⟨g * s⁻¹, hg⟩
    have e2 := singleCoset_of_mem s v₂ ⟨g * s⁻¹, hg⟩
    rw [inv_mul_cancel_right] at e0 e1 e2
    change (singleCoset s (v₁ + v₂)).1 g i = (singleCoset s v₁).1 g i + (singleCoset s v₂).1 g i
    rw [e0, e1, e2, map_add]; rfl
  · change (singleCoset s (v₁ + v₂)).1 g i = (singleCoset s v₁).1 g i + (singleCoset s v₂).1 g i
    rw [singleCoset_of_not_mem s _ hg, singleCoset_of_not_mem s _ hg,
      singleCoset_of_not_mem s _ hg]; simp

private lemma singleCoset_smul (s : GL3 F2) (c : ℂ) (v : Vec3) :
    singleCoset s (c • v) = c • singleCoset s v := by
  apply Subtype.ext; ext g i
  by_cases hg : g * s⁻¹ ∈ ZK
  · have e0 := singleCoset_of_mem s (c • v) ⟨g * s⁻¹, hg⟩
    have e1 := singleCoset_of_mem s v ⟨g * s⁻¹, hg⟩
    rw [inv_mul_cancel_right] at e0 e1
    change (singleCoset s (c • v)).1 g i = c * (singleCoset s v).1 g i
    rw [e0, e1, map_smul]; rfl
  · change (singleCoset s (c • v)).1 g i = c * (singleCoset s v).1 g i
    rw [singleCoset_of_not_mem s _ hg, singleCoset_of_not_mem s _ hg]; simp

private lemma piRep_singleCoset_one (s : GL3 F2) (v : Vec3) :
    piRep ⟨s⁻¹, mem_Gpts s⁻¹⟩ (singleCoset 1 v) = singleCoset s v := by
  ext g i
  by_cases h : g * s⁻¹ ∈ ZK
  · have h1 : (singleCoset 1 v).1 (g * s⁻¹) = sigmaTilde ⟨g * s⁻¹, h⟩ v := by
      simpa using singleCoset_of_mem 1 v ⟨g * s⁻¹, h⟩
    have h2 : (singleCoset s v).1 g = sigmaTilde ⟨g * s⁻¹, h⟩ v := by
      simpa [mul_assoc] using singleCoset_of_mem s v ⟨g * s⁻¹, h⟩
    change (singleCoset 1 v).1 (g * s⁻¹) i = (singleCoset s v).1 g i
    rw [h1, h2]
  · change (singleCoset 1 v).1 (g * s⁻¹) i = (singleCoset s v).1 g i
    rw [singleCoset_of_not_mem 1 v (by simpa using h), singleCoset_of_not_mem s v h]

private lemma piRep_isSmooth : IsSmoothRep piRep := by
  intro f
  rcases f.2.2 with ⟨S, hS⟩
  let H : Subgroup (groupG.pts F2) :=
    ⨅ s ∈ S, (Km 1).comap
      ((MulAut.conj s).toMonoidHom.comp (groupG.pts F2).subtype)
  have hH_open : IsOpen (H : Set (groupG.pts F2)) := by
    have hset : (H : Set (groupG.pts F2)) =
        ⋂ s ∈ S, (fun g : groupG.pts F2 => s * g.1 * s⁻¹) ⁻¹' (Km 1 : Set (GL3 F2)) := by
      ext g; simp [H]
    rw [hset]
    exact S.finite_toSet.isOpen_biInter fun s _ => (Km_isOpen le_rfl).preimage
      (((continuous_const.mul continuous_subtype_val).mul continuous_const))
  have hfix : ∀ k ∈ H, piRep k f = f := by
    intro k hk
    have hkS : ∀ s ∈ S, s * k.1 * s⁻¹ ∈ Km 1 := fun s hs => by
      simp only [H, Subgroup.mem_iInf, Subgroup.mem_comap] at hk
      exact hk s hs
    have hstep : ∀ (f' : VSpace), (∀ g, f'.1 g ≠ 0 → ∃ s ∈ S, g * s⁻¹ ∈ ZK) →
        ∀ (u : GL3 F2), (∀ s ∈ S, s * u * s⁻¹ ∈ Km 1) → ∀ g, f'.1 (g * u) = f'.1 g := by
      intro f' hf' u hu g
      by_cases h0 : ∃ s ∈ S, g * s⁻¹ ∈ ZK
      · rcases h0 with ⟨s, hs, hgs⟩
        have hsu : s * u * s⁻¹ ∈ Km 1 := hu s hs
        have hrew : g * u = (g * s⁻¹) * ((s * u * s⁻¹) * s) := by group
        rw [hrew, f'.2.1 ⟨g * s⁻¹, hgs⟩,
          f'.2.1 ⟨s * u * s⁻¹, ⟨0, ⟨_, hsu.1⟩, by simp [zScalar_zero]⟩⟩,
          sigmaTilde_of_Km1 hsu, Module.End.one_apply, ← f'.2.1 ⟨g * s⁻¹, hgs⟩]
        simp [mul_assoc]
      · have hg0 : f'.1 g = 0 := Classical.not_not.mp (mt (hf' g) h0)
        have hgu0 : f'.1 (g * u) = 0 := Classical.not_not.mp fun hne => by
          rcases hf' (g * u) hne with ⟨s, hs, hgus⟩
          apply h0
          refine ⟨s, hs, ?_⟩
          have hsu_inv : s * u⁻¹ * s⁻¹ ∈ Km 1 := by
            convert (Km 1).inv_mem (hu s hs) using 1; group
          have hsu : s * u⁻¹ * s⁻¹ ∈ ZK := ⟨0, ⟨_, hsu_inv.1⟩, by simp [zScalar_zero]⟩
          have : (g * u * s⁻¹) * (s * u⁻¹ * s⁻¹) ∈ ZK := ZK.mul_mem hgus hsu
          convert this using 1; group
        rw [hgu0, hg0]
    ext g i
    exact congrFun (hstep f hS k.1 (fun s hs => by
      simp only [H, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp,
        Subgroup.coe_subtype, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        Subgroup.mem_comap] at hk
      exact hk s hs) g) i
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' (H : Set (groupG.pts F2)), ?_,
    hH_open.preimage (continuous_const.mul continuous_id), by simp [H.one_mem]⟩
  intro x hx
  change piRep x f = f
  rw [show x = g * (g⁻¹ * x) by simp, map_mul, Module.End.mul_apply, hfix _ hx, hg]

private lemma mem_fixedSubmodule_iff {H : Type} [Group H] {V : Type} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ H V) (K : Subgroup H) (v : V) :
    v ∈ fixedSubmodule π K ↔ ∀ k ∈ K, π k v = v := by
  simp [fixedSubmodule, Submodule.mem_iInf, sub_eq_zero]

private noncomputable def KmG (m : ℕ) : Subgroup (groupG.pts F2) :=
  (Km m).comap (groupG.pts F2).subtype

private lemma fixed_Km_vanish {m : ℕ} (hm : 1 ≤ m) {f : VSpace}
    (hf : f ∈ fixedSubmodule piRep (KmG m)) {c : ℤ} {k₁ k₂ : K0} {a b : ℕ}
    (hba : b ≤ a) (ha : 2 * m - 1 ≤ a) :
    f.1 (zScalar c * k₁.1 * diagPow a b * k₂.1) = 0 := by
  have hzk : zScalar c * k₁.1 ∈ ZK := ⟨c, k₁, rfl⟩
  rw [show zScalar c * k₁.1 * diagPow a b * k₂.1 = (zScalar c * k₁.1) * (diagPow a b * k₂.1) by
    simp [mul_assoc], f.2.1 ⟨_, hzk⟩]
  suffices h0 : f.1 (diagPow a b * k₂.1) = 0 by rw [h0, map_zero]
  apply cuspidal_vanish hm hba ha
  intro u hu hconj
  have hnorm : k₂.1⁻¹ * u * k₂.1 ∈ Km m := by
    simpa using Km_normal_in_K0 m k₂⁻¹ hu
  have hfix := (mem_fixedSubmodule_iff piRep (KmG m) f).mp hf
    ⟨k₂.1⁻¹ * u * k₂.1, mem_Gpts _⟩ hnorm
  have heval : f.1 (diagPow a b * k₂.1 * (k₂.1⁻¹ * u * k₂.1)) = f.1 (diagPow a b * k₂.1) :=
    congrFun (congrArg Subtype.val hfix) (diagPow a b * k₂.1)
  have hrew : diagPow a b * k₂.1 * (k₂.1⁻¹ * u * k₂.1) =
      (diagPow a b * u * (diagPow a b)⁻¹) * (diagPow a b * k₂.1) := by group
  rw [hrew, f.2.1 ⟨_, ⟨0, ⟨_, hconj⟩, by
      simp [zScalar_zero]⟩⟩, sigmaTilde_of_K0 ⟨_, hconj⟩] at heval
  exact heval

private lemma finite_of_injective_C {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B] (f : A →ₗ[ℂ] B)
    (hf : Function.Injective f) : Module.Finite ℂ A := by
  exact Module.Finite.of_injective f hf

private lemma piRep_isAdmissible : IsAdmissibleRep piRep := by
  refine ⟨piRep_isSmooth, fun K hK => ?_⟩
  have hK' : IsOpen ((groupG.pts F2).subtype '' (K : Set (groupG.pts F2))) := by
    have htop : IsOpen ((groupG.pts F2 : Set (GL3 F2))) := by
      rw [groupG_pts]; exact isOpen_univ
    exact htop.isOpenMap_subtype_val _ hK
  obtain ⟨m, hm, hmK⟩ := exists_Km_subset_open hK' ⟨1, K.one_mem, rfl⟩
  have hle : fixedSubmodule piRep K ≤ fixedSubmodule piRep (KmG m) := by
    intro f hf
    rw [mem_fixedSubmodule_iff] at hf ⊢
    intro k hk
    rcases hmK hk with ⟨k', hk', heq⟩
    have : k = k' := Subtype.ext heq.symm
    exact this ▸ hf k' hk'
  suffices hfin : Module.Finite ℂ (fixedSubmodule piRep (KmG m)) by
    exact @finite_of_injective_C (fixedSubmodule piRep K) (fixedSubmodule piRep (KmG m))
      _ _ _ _ hfin (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  obtain ⟨R, _, hRK, _, hRcov⟩ := exists_finset_left_cosets K0 (le_refl K0) m (fun _ h => h.1)
  classical
  let pairs : Finset (ℕ × ℕ) := (Finset.range (2 * m - 1)).product (Finset.range (2 * m - 1))
  let reps : Finset (GL3 F2) := pairs.biUnion (fun ab => R.image (fun r => diagPow ab.1 ab.2 * r⁻¹))
  let ev : fixedSubmodule piRep (KmG m) →ₗ[ℂ] (reps → Vec3) :=
    { toFun := fun f s => f.1.1 s.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective ev fun f₁ f₂ heq => ?_
  apply Subtype.ext; apply Subtype.ext; ext g i
  have hf : f₁.1 - f₂.1 ∈ fixedSubmodule piRep (KmG m) := Submodule.sub_mem _ f₁.2 f₂.2
  have hev0 : ∀ s ∈ reps, (f₁ - f₂).1.1 s = 0 := fun s hs => by
    have := congrFun (show ev f₁ = ev f₂ from heq) ⟨s, hs⟩
    simpa [ev, sub_eq_zero] using this
  suffices h0 : (f₁ - f₂).1.1 g = 0 by
    simpa [sub_eq_zero] using congrFun h0 i
  obtain ⟨c, k₁, k₂, a, b, hba, rfl⟩ := cartan_decomp g
  by_cases ha : 2 * m - 1 ≤ a
  · exact fixed_Km_vanish hm hf hba ha
  · obtain ⟨r, hrR, hrk⟩ := hRcov k₂.1⁻¹ (K0.inv_mem k₂.2)
    have hu : r⁻¹ * k₂.1⁻¹ ∈ Km m := hrk
    have hinv_u : k₂.1 * r ∈ Km m := by simpa using (Km m).inv_mem hu
    have hrk₂ : r * k₂.1 ∈ Km m := by
      have hc := Km_normal_in_K0 m ⟨r, hRK r hrR⟩ hinv_u
      have he : (⟨r, hRK r hrR⟩ : K0).1 * (k₂.1 * r) * (⟨r, hRK r hrR⟩ : K0).1⁻¹ = r * k₂.1 := by
        change r * (k₂.1 * r) * r⁻¹ = r * k₂.1; group
      rwa [he] at hc
    let s : GL3 F2 := diagPow a b * r⁻¹
    have hs : s ∈ reps := Finset.mem_biUnion.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, Finset.mem_image_of_mem _ hrR⟩
    have hfix := (mem_fixedSubmodule_iff piRep (KmG m) (f₁.1 - f₂.1)).mp hf
      ⟨r * k₂.1, mem_Gpts _⟩ hrk₂
    have h1 : (f₁ - f₂).1.1 (zScalar c * k₁.1 * diagPow a b * k₂.1) =
        (f₁ - f₂).1.1 ((zScalar c * k₁.1) * s) := by
      have hfx : (f₁.1 - f₂.1).1 ((zScalar c * k₁.1 * s) * (r * k₂.1)) =
          (f₁.1 - f₂.1).1 (zScalar c * k₁.1 * s) :=
        congrFun (congrArg Subtype.val hfix) (zScalar c * k₁.1 * s)
      have harg : (zScalar c * k₁.1 * s) * (r * k₂.1) =
          zScalar c * k₁.1 * diagPow a b * k₂.1 := by
        dsimp only [s]; group
      rw [harg] at hfx
      exact hfx
    rw [h1, (f₁ - f₂).1.2.1 ⟨zScalar c * k₁.1, ⟨c, k₁, rfl⟩⟩, hev0 s hs, map_zero]

private lemma fixed_Km1_eq_singleCoset {f : VSpace} (hf : f ∈ fixedSubmodule piRep (KmG 1)) :
    f = singleCoset 1 (f.1 1) := by
  ext g i
  by_cases hg : g ∈ ZK
  · rw [show g = g * 1 from (mul_one g).symm, f.2.1 ⟨g, hg⟩, singleCoset_of_mem 1 _ ⟨g, hg⟩]
  · rw [singleCoset_of_not_mem 1 _ (by simpa using hg)]
    obtain ⟨c, k₁, k₂, a, b, hba, rfl⟩ := cartan_decomp g
    by_cases ha : 1 ≤ a
    · exact congrFun (fixed_Km_vanish le_rfl hf hba ha) i
    · exfalso; apply hg
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      have hd1 : diagPow 0 0 = 1 := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [diagPow, diagGL, Matrix.diagonal]
      rw [hd1, mul_one, mul_assoc]
      exact ⟨c, k₁ * k₂, rfl⟩

private lemma singleCoset_one_mem_fixed_Km1 (v : Vec3) :
    singleCoset 1 v ∈ fixedSubmodule piRep (KmG 1) := by
  rw [mem_fixedSubmodule_iff]
  intro k hk
  have hk1 : k.1 ∈ Km 1 := hk
  ext g i
  change (singleCoset 1 v).1 (g * k.1) i = (singleCoset 1 v).1 g i
  have hkZK : k.1 ∈ ZK := ⟨0, ⟨k.1, hk1.1⟩, by simp [zScalar_zero]⟩
  by_cases hg : g ∈ ZK
  · have hgk : g * k.1 ∈ ZK := ZK.mul_mem hg hkZK
    have h1 : (singleCoset 1 v).1 (g * k.1) = sigmaTilde ⟨g * k.1, hgk⟩ v := by
      simpa using singleCoset_of_mem 1 v ⟨g * k.1, hgk⟩
    have h2 : (singleCoset 1 v).1 g = sigmaTilde ⟨g, hg⟩ v := by
      simpa using singleCoset_of_mem 1 v ⟨g, hg⟩
    have hmk : (⟨g * k.1, hgk⟩ : ZK) = ⟨g, hg⟩ * ⟨k.1, hkZK⟩ := rfl
    rw [h1, h2, hmk, map_mul, Module.End.mul_apply, sigmaTilde_of_Km1 hk1, Module.End.one_apply]
  · have hgk : g * k.1 ∉ ZK := fun h => hg (by
      simpa [mul_assoc] using ZK.mul_mem h (ZK.inv_mem hkZK))
    rw [singleCoset_of_not_mem 1 v (by simpa using hgk),
      singleCoset_of_not_mem 1 v (by simpa using hg)]

private lemma vspace_eq_sum_singleCoset (f : VSpace) :
    f ∈ Submodule.span ℂ
      {x : VSpace | ∃ (s : GL3 F2) (v : Vec3), x = piRep ⟨s⁻¹, mem_Gpts s⁻¹⟩ (singleCoset 1 v)} :=
          by
  rcases f.2.2 with ⟨S, hS⟩
  classical
  revert f
  refine Finset.induction_on S ?_ ?_
  · intro f hf
    have h0 : f = 0 := by
      ext g i
      have : f.1 g = 0 := Classical.not_not.mp fun hne => by
        rcases hf g hne with ⟨_, hm, _⟩; exact Finset.notMem_empty _ hm
      simp [this]
    rw [h0]; exact Submodule.zero_mem _
  · intro s₀ S' hs₀ ih f hf
    let f' : VSpace := f - singleCoset s₀ (f.1 s₀)
    have hf' : ∀ g, f'.1 g ≠ 0 → ∃ s ∈ S', g * s⁻¹ ∈ ZK := by
      intro g hg
      by_cases h0 : g * s₀⁻¹ ∈ ZK
      · exfalso; apply hg
        have heq : f.1 g = (singleCoset s₀ (f.1 s₀)).1 g := by
          conv_lhs => rw [show g = (g * s₀⁻¹) * s₀ by group]
          rw [f.2.1 ⟨g * s₀⁻¹, h0⟩]
          simpa [mul_assoc] using (singleCoset_of_mem s₀ (f.1 s₀) ⟨g * s₀⁻¹, h0⟩).symm
        simp [f', heq]
      · have hfg : f.1 g ≠ 0 := by
          simpa [f', singleCoset_of_not_mem s₀ _ h0] using hg
        rcases hf g hfg with ⟨s, hs, hgs⟩
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact False.elim (h0 hgs)
        · exact ⟨s, hs', hgs⟩
    have hsub : f = f' + piRep ⟨s₀⁻¹, mem_Gpts s₀⁻¹⟩ (singleCoset 1 (f.1 s₀)) := by
      rw [piRep_singleCoset_one]; simp [f']
    rw [hsub]
    exact Submodule.add_mem _ (ih f' hf') (Submodule.subset_span ⟨s₀, f.1 s₀, rfl⟩)

private lemma exists_Km_fixing (f : VSpace) (m₀ : ℕ) :
    ∃ N : ℕ, m₀ ≤ N ∧ 1 ≤ N ∧ f ∈ fixedSubmodule piRep (KmG N) := by
  have hopen := piRep_isSmooth f
  have htop : IsOpen (groupG.pts F2 : Set (GL3 F2)) := by rw [groupG_pts]; exact isOpen_univ
  have hopen' : IsOpen ((groupG.pts F2).subtype '' {g : groupG.pts F2 | piRep g f = f}) :=
    htop.isOpenMap_subtype_val _ hopen
  obtain ⟨n, hn, hsub⟩ := exists_Km_subset_open hopen' ⟨1, by simp, rfl⟩
  refine ⟨max m₀ n, le_max_left _ _, by omega, (mem_fixedSubmodule_iff _ _ _).mpr fun k hk => ?_⟩
  have hkn : k.1 ∈ Km n := Km_mono (le_max_right m₀ n) hk
  rcases hsub hkn with ⟨k', hk', heq⟩
  exact (show k = k' from Subtype.ext heq.symm) ▸ hk'

private noncomputable def avgOverCosets (R : Finset (GL3 F2)) (f : VSpace) : VSpace :=
  ((R.card : ℂ)⁻¹) • ∑ r ∈ R, piRep ⟨r, mem_Gpts r⟩ f

private lemma avgOverCosets_fixed {m N : ℕ} (_ : m ≤ N) {R : Finset (GL3 F2)}
    (hRm : ∀ r ∈ R, r ∈ Km m)
    (hRdisj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁⁻¹ * r₂ ∈ Km N → r₁ = r₂)
    (hRcov : ∀ h ∈ Km m, ∃ r ∈ R, r⁻¹ * h ∈ Km N)
    {f : VSpace} (hf : f ∈ fixedSubmodule piRep (KmG N)) :
    avgOverCosets R f ∈ fixedSubmodule piRep (KmG m) := by
  rw [mem_fixedSubmodule_iff]
  intro k hk
  have hkm : k.1 ∈ Km m := hk
  have hfN := (mem_fixedSubmodule_iff _ _ _).mp hf
  simp only [avgOverCosets, map_smul, map_sum]
  congr 1
  classical
  have pick : ∀ r ∈ R, ∃ s ∈ R, s⁻¹ * (k.1 * r) ∈ Km N := fun r hr =>
    hRcov _ ((Km m).mul_mem hkm (hRm r hr))
  refine Finset.sum_bij (fun r hr => (pick r hr).choose)
    (fun r hr => (pick r hr).choose_spec.1) ?_ ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := (pick r₁ hr₁).choose_spec.2
    have h2 := (pick r₂ hr₂).choose_spec.2
    rw [heq] at h1
    have hprod : r₁⁻¹ * r₂ ∈ Km N := by
      have := (Km N).mul_mem ((Km N).inv_mem h1) h2
      convert this using 1; group
    exact hRdisj r₁ hr₁ r₂ hr₂ hprod
  · intro s hs
    rcases hRcov _ ((Km m).mul_mem ((Km m).inv_mem hkm) (hRm s hs)) with ⟨r, hr, hsr⟩
    refine ⟨r, hr, hRdisj _ (pick r hr).choose_spec.1 s hs ?_⟩
    have h1 : ((pick r hr).choose)⁻¹ * (k.1 * r) ∈ Km N := (pick r hr).choose_spec.2
    have h2 : (k.1 * r)⁻¹ * s ∈ Km N := by
      have : r⁻¹ * (k.1⁻¹ * s) ∈ Km N := hsr
      convert this using 1; group
    have hprod := (Km N).mul_mem h1 h2
    convert hprod using 1; group
  · intro r hr
    set s := (pick r hr).choose
    have hs : s⁻¹ * (k.1 * r) ∈ Km N := (pick r hr).choose_spec.2
    have hsplit : (⟨k.1, k.2⟩ : groupG.pts F2) * ⟨r, mem_Gpts r⟩ =
        ⟨s, mem_Gpts s⟩ * ⟨s⁻¹ * (k.1 * r), mem_Gpts _⟩ := Subtype.ext (by
            change k.1 * r = s * (s⁻¹ * (k.1 * r)); group)
    rw [← Module.End.mul_apply, ← map_mul, hsplit, map_mul, Module.End.mul_apply,
      hfN _ hs]

private lemma redMod2_surjective : Function.Surjective redMod2 := fun g => by
  let liftBit : ZMod 2 → F2 := fun c => if c = 0 then 0 else 1
  have hA : ∀ i j : Fin 3, ‖liftBit (g.1 i j)‖ ≤ 1 := fun i j => by
    dsimp [liftBit]; split_ifs <;> simp
  let A : Matrix (Fin 3) (Fin 3) F2 := fun i j => liftBit (g.1 i j)
  have hdet_int : ‖Matrix.det A‖ ≤ 1 := z2_norm_det_le_one A hA
  let AZ : Matrix (Fin 3) (Fin 3) ℤ_[2] := fun i j => ⟨A i j, hA i j⟩
  have hdet_mod : PadicInt.toZMod (Matrix.det AZ) = 1 := by
    rw [RingHom.map_det]
    have hmap : (PadicInt.toZMod (p := 2)).mapMatrix AZ = g.1 := by
      ext i j; exact z2_toZMod_bit (g.1 i j) (hA i j)
    rw [hmap]; exact zmod2_det_unit g
  have hdet_norm : ‖Matrix.det A‖ = 1 := by
    refine le_antisymm hdet_int ?_
    by_contra hlt
    have heq : Matrix.det A = ((Matrix.det AZ : ℤ_[2]) : F2) := (z2_det_coe AZ).symm
    have hltZ : ‖Matrix.det AZ‖ < 1 := by have := lt_of_not_ge hlt; rwa [heq] at this
    have hker : Matrix.det AZ ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
      rw [PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits.mpr hltZ
    exact one_ne_zero (hdet_mod.symm.trans hker)
  have hdet_ne : Matrix.det A ≠ 0 := fun h => by
      rw [h, norm_zero] at hdet_norm; norm_num at hdet_norm
  let gA : GL3 F2 := Matrix.GeneralLinearGroup.mk'' A (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨⟨gA, mem_K0_of_norm_det gA hA hdet_norm⟩, ?_⟩
  ext i j; exact z2_toZMod_bit (g.1 i j) _

private lemma piRep_isIrreducible : IsIrreducibleRep piRep := by
  refine ⟨⟨⟨0, singleCoset 1 (Pi.single 0 1), fun h => ?_⟩⟩, fun W hW => ?_⟩
  · have := congrFun (congrFun (congrArg Subtype.val h.symm) 1) 0
    simp [singleCoset_self] at this
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨f₀, hf₀W, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨g₀, hg₀⟩ : ∃ g, f₀.1 g ≠ 0 := by
        by_contra hall
        exact hf₀0 (Subtype.ext (funext fun g => Classical.not_not.mp fun h => hall ⟨g, h⟩))
      let f₁ : VSpace := piRep ⟨g₀, mem_Gpts g₀⟩ f₀
      have hf₁W : f₁ ∈ W := hW _ f₀ hf₀W
      have hf₁1 : f₁.1 1 ≠ 0 := by change f₀.1 (1 * g₀) ≠ 0; rwa [one_mul]
      obtain ⟨N, h1N, _, hf₁N⟩ := exists_Km_fixing f₁ 1
      obtain ⟨R, hRne, hR1, hRdisj, hRcov⟩ :=
        exists_finset_left_cosets (Km 1) (fun _ h => h.1) N (Km_mono h1N)
      let f₂ : VSpace := avgOverCosets R f₁
      have hf₂W : f₂ ∈ W := W.smul_mem _ (W.sum_mem fun r _ => hW _ f₁ hf₁W)
      have hf₂fix : f₂ ∈ fixedSubmodule piRep (KmG 1) :=
        avgOverCosets_fixed h1N hR1 hRdisj hRcov hf₁N
      have hf₂1 : f₂.1 1 = f₁.1 1 := by
        have hcard : (R.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hRne.card_pos.ne'
        have hterm : ∀ r ∈ R, (piRep ⟨r, mem_Gpts r⟩ f₁).1 1 = f₁.1 1 := fun r hr => by
          change f₁.1 (1 * r) = f₁.1 1
          rw [one_mul, show r = r * 1 from (mul_one r).symm,
            f₁.2.1 ⟨r, ⟨0, ⟨r, (hR1 r hr).1⟩, by simp [zScalar_zero]⟩⟩,
            sigmaTilde_of_Km1 (hR1 r hr), Module.End.one_apply]
        change (((R.card : ℂ)⁻¹) • ∑ r ∈ R, piRep ⟨r, mem_Gpts r⟩ f₁).1 1 = f₁.1 1
        have hsum : (∑ r ∈ R, piRep ⟨r, mem_Gpts r⟩ f₁).1 1 =
            ∑ r ∈ R, (piRep ⟨r, mem_Gpts r⟩ f₁).1 1 := by
          ext i; simp [AddSubmonoidClass.coe_finsetSum]
        change ((R.card : ℂ)⁻¹) • (∑ r ∈ R, piRep ⟨r, mem_Gpts r⟩ f₁).1 1 = f₁.1 1
        rw [hsum, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ext i;
            change (R.card : ℂ)⁻¹ * ((R.card : ℂ) * f₁.1 1 i) = f₁.1 1 i;
            rw [inv_mul_cancel_left₀ hcard]
      let W0 : Submodule ℂ Vec3 :=
        { carrier := {v | singleCoset 1 v ∈ W}
          zero_mem' := by change singleCoset 1 0 ∈ W; rw [singleCoset_zero]; exact W.zero_mem
          add_mem' {v₁ v₂} h₁ h₂ := by
            change singleCoset 1 (v₁ + v₂) ∈ W
            rw [singleCoset_add]; exact W.add_mem h₁ h₂
          smul_mem' c {v} h := by
            change singleCoset 1 (c • v) ∈ W
            rw [singleCoset_smul]; exact W.smul_mem c h }
      have hW0_ne : W0 ≠ ⊥ := fun hb => hf₁1 (by
        have hmem : f₂.1 1 ∈ W0 := by
          change singleCoset 1 (f₂.1 1) ∈ W
          rwa [← fixed_Km1_eq_singleCoset hf₂fix]
        rw [hb, Submodule.mem_bot, hf₂1] at hmem; exact hmem)
      have hW0_inv : ∀ q : GL3 (ZMod 2), ∀ v ∈ W0, sigmaHom q v ∈ W0 := by
        intro q v hv
        obtain ⟨k, rfl⟩ := redMod2_surjective q
        have hact : piRep ⟨k.1, mem_Gpts k.1⟩ (singleCoset 1 v) ∈ W := hW _ _ hv
        have hfix_k : piRep ⟨k.1, mem_Gpts k.1⟩ (singleCoset 1 v) ∈
            fixedSubmodule piRep (KmG 1) := by
          rw [mem_fixedSubmodule_iff]; intro u hu
          have hku : (k⁻¹).1 * u.1 * (k⁻¹).1⁻¹ ∈ Km 1 := Km_normal_in_K0 1 k⁻¹ hu
          have heqG : u * (⟨k.1, mem_Gpts k.1⟩ : groupG.pts F2) =
              ⟨k.1, mem_Gpts k.1⟩ * ⟨(k⁻¹).1 * u.1 * (k⁻¹).1⁻¹, mem_Gpts _⟩ :=
            Subtype.ext (by change u.1 * k.1 = k.1 * (k.1⁻¹ * u.1 * (k.1⁻¹)⁻¹); group)
          have hf0 : piRep ⟨(k⁻¹).1 * u.1 * (k⁻¹).1⁻¹, mem_Gpts _⟩ (singleCoset 1 v) =
              singleCoset 1 v :=
            (mem_fixedSubmodule_iff _ _ _).mp (singleCoset_one_mem_fixed_Km1 v) _ hku
          change piRep u (piRep ⟨k.1, mem_Gpts k.1⟩ (singleCoset 1 v)) = _
          rw [← Module.End.mul_apply, ← map_mul, heqG, map_mul, Module.End.mul_apply, hf0]
        have hev : (piRep ⟨k.1, mem_Gpts k.1⟩ (singleCoset 1 v)).1 1 =
            sigmaHom (redMod2 k) v := by
          change (singleCoset 1 v).1 (1 * k.1) = _
          rw [one_mul, show k.1 = k.1 * 1 from (mul_one k.1).symm,
            singleCoset_of_mem 1 v ⟨k.1, ⟨0, k, by simp [zScalar_zero]⟩⟩, sigmaTilde_of_K0]
        rw [fixed_Km1_eq_singleCoset hfix_k, hev] at hact
        exact hact
      have hW0_top : W0 = ⊤ := sigma_irred W0 hW0_inv hW0_ne
      refine eq_top_iff.mpr fun f _ => ?_
      refine Submodule.span_le.mpr ?_ (vspace_eq_sum_singleCoset f)
      rintro _ ⟨s, v, rfl⟩
      have hvW : singleCoset 1 v ∈ W := by
        change v ∈ W0; rw [hW0_top]; exact Submodule.mem_top
      exact hW _ _ hvW

/-! ### Section 6: Contragredient, twisted Jacquet module, and countable rank bound -/

private lemma smoothSubmodule_map_le {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ H W) (h : H) :
    ∀ φ ∈ smoothSubmodule ρ, ρ h φ ∈ smoothSubmodule ρ := by
  intro φ hφ
  have hle : smoothSubmodule ρ ≤ (smoothSubmodule ρ).comap (ρ h) :=
    iSup_le fun K => iSup_le fun hK x hx => by
      let K' : Subgroup H := K.comap (MulAut.conj h⁻¹).toMonoidHom
      have hK' : IsOpen (K' : Set H) :=
        hK.preimage ((continuous_const.mul continuous_id).mul continuous_const)
      refine Submodule.mem_iSup_of_mem K' (Submodule.mem_iSup_of_mem hK' ?_)
      rw [mem_fixedSubmodule_iff]; intro k hk
      have hmem : h⁻¹ * k * h ∈ K := by
        have hk' : h⁻¹ * k * (h⁻¹)⁻¹ ∈ K := hk
        simpa only [inv_inv] using hk'
      rw [← Module.End.mul_apply, ← map_mul, show k * h = h * (h⁻¹ * k * h) by group,
        map_mul, Module.End.mul_apply, (mem_fixedSubmodule_iff _ _ _).mp hx _ hmem]
  exact hle hφ

private noncomputable def mkContragredient {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ H W) : Representation ℂ H (SmoothDual ρ) where
  toFun h :=
    { toFun := fun φ => ⟨ρ.dual h φ.1, smoothSubmodule_map_le ρ.dual h φ.1 φ.2⟩
      map_add' := fun _ _ => by ext v; simp
      map_smul' := fun _ _ => by ext v; simp }
  map_one' := by ext φ v; change φ.1 (ρ 1⁻¹ v) = φ.1 v; simp
  map_mul' g h := by
      ext φ v; change φ.1 (ρ (g * h)⁻¹ v) = φ.1 (ρ h⁻¹ (ρ g⁻¹ v)); rw [mul_inv_rev, map_mul]; rfl

private lemma mkContragredient_spec {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ H W) : IsContragredientRep ρ (mkContragredient ρ) :=
  fun _ _ _ => rfl

private lemma jacquetKernel_stable {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (groupG.pts F2) W) (ψ : groupU.pts F2 →* ℂˣ)
    (hstab : ∀ m : groupM.pts F2, m.1 ∈ charStabilizerSet (groupG.pts F2) (groupU.pts F2) ψ)
    (m : groupM.pts F2) :
    twistedJacquetKernel ρ (groupU.pts F2) ψ ≤
      (twistedJacquetKernel ρ (groupU.pts F2) ψ).comap (ρ ⟨m.1, mem_Gpts m.1⟩) := by
  rw [twistedJacquetKernel, Submodule.span_le]
  rintro _ ⟨u, hu, v, rfl⟩
  rcases hstab m with ⟨⟨_, hnorm⟩, hch⟩
  have hmu : m.1 * u.1 * m.1⁻¹ ∈ groupU.pts F2 := (hnorm u.1 u.2).1
  change ρ ⟨m.1, mem_Gpts m.1⟩ (ρ ⟨u.1, hu⟩ v - ((ψ u : ℂˣ) : ℂ) • v) ∈
    twistedJacquetKernel ρ (groupU.pts F2) ψ
  rw [map_sub, map_smul, ← hch u hmu, ← Module.End.mul_apply, ← map_mul,
    show (⟨m.1, mem_Gpts m.1⟩ : groupG.pts F2) * ⟨u.1, hu⟩ =
      ⟨m.1 * u.1 * m.1⁻¹, mem_Gpts _⟩ * ⟨m.1, mem_Gpts m.1⟩ from
      Subtype.ext (by change m.1 * u.1 = m.1 * u.1 * m.1⁻¹ * m.1; group),
    map_mul, Module.End.mul_apply]
  exact Submodule.subset_span ⟨⟨m.1 * u.1 * m.1⁻¹, hmu⟩, mem_Gpts _, ρ ⟨m.1, mem_Gpts m.1⟩ v, rfl⟩

private noncomputable def mkTwistedJacquet {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (groupG.pts F2) W) (ψ : groupU.pts F2 →* ℂˣ)
    (hstab : ∀ m : groupM.pts F2, m.1 ∈ charStabilizerSet (groupG.pts F2) (groupU.pts F2) ψ) :
    Representation ℂ (groupM.pts F2) (TwistedJacquet ρ (groupU.pts F2) ψ) where
  toFun m := Submodule.mapQ _ _ (ρ ⟨m.1, mem_Gpts m.1⟩) (jacquetKernel_stable ρ ψ hstab m)
  map_one' := by
    apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
    change Submodule.mkQ _ (ρ 1 v) = Submodule.mkQ _ v
    simp
  map_mul' m₁ m₂ := by
    apply LinearMap.ext; intro x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
    change Submodule.mkQ _ (ρ ⟨(m₁ * m₂).1, _⟩ v) =
      Submodule.mkQ _ (ρ ⟨m₁.1, _⟩ (ρ ⟨m₂.1, _⟩ v))
    rw [← Module.End.mul_apply, ← map_mul]; rfl

private lemma mkTwistedJacquet_spec {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (groupG.pts F2) W) (ψ : groupU.pts F2 →* ℂˣ)
    (hstab : ∀ m : groupM.pts F2, m.1 ∈ charStabilizerSet (groupG.pts F2) (groupU.pts F2) ψ) :
    IsTwistedJacquetRep ρ (groupU.pts F2) ψ (mkTwistedJacquet ρ ψ hstab) :=
  fun _ _ _ => rfl

private lemma m_stab_charPsi (m : groupM.pts F2) :
    m.1 ∈ charStabilizerSet (groupG.pts F2) (groupU.pts F2) charPsi :=
  groupM_eq_charStabilizer ▸ m.2

private lemma m_stab_invCharPsi (m : groupM.pts F2) :
    m.1 ∈ charStabilizerSet (groupG.pts F2) (groupU.pts F2) (invChar charPsi) := by
  rcases m_stab_charPsi m with ⟨hn, hc⟩
  exact ⟨hn, fun u hu => by simp [invChar, hc u hu]⟩

private noncomputable def piDual : Representation ℂ (groupG.pts F2) (SmoothDual piRep) :=
  mkContragredient piRep

private noncomputable def piJac :
    Representation ℂ (groupM.pts F2) (TwistedJacquet piRep (groupU.pts F2) charPsi) :=
  mkTwistedJacquet piRep charPsi m_stab_charPsi

private noncomputable def lhsRep :
    Representation ℂ (groupM.pts F2) (SmoothDual piJac) :=
  mkContragredient piJac

private noncomputable def rhsRep :
    Representation ℂ (groupM.pts F2)
      (TwistedJacquet piDual (groupU.pts F2) (invChar charPsi)) :=
  mkTwistedJacquet piDual (invChar charPsi) m_stab_invCharPsi

private lemma smoothDual_union_Km (φ : SmoothDual piRep) :
    ∃ m : ℕ, 1 ≤ m ∧ φ.1 ∈ fixedSubmodule piRep.dual (KmG m) := by
  have hP : smoothSubmodule piRep.dual ≤
      { carrier := {ψ | ∃ K : Subgroup (groupG.pts F2),
          IsOpen (K : Set (groupG.pts F2)) ∧ ψ ∈ fixedSubmodule piRep.dual K}
        zero_mem' := ⟨⊤, isOpen_univ, Submodule.zero_mem _⟩
        add_mem' := fun {a b} ⟨K₁, hK₁, ha⟩ ⟨K₂, hK₂, hb⟩ =>
          ⟨K₁ ⊓ K₂, hK₁.inter hK₂, Submodule.add_mem _
            ((mem_fixedSubmodule_iff _ _ _).mpr fun k hk =>
              (mem_fixedSubmodule_iff _ _ _).mp ha k hk.1)
            ((mem_fixedSubmodule_iff _ _ _).mpr fun k hk =>
              (mem_fixedSubmodule_iff _ _ _).mp hb k hk.2)⟩
        smul_mem' := fun c {a} ⟨K, hK, ha⟩ =>
          ⟨K, hK, Submodule.smul_mem _ c ha⟩ } :=
    iSup_le fun K => iSup_le fun hK _ hx => ⟨K, hK, hx⟩
  obtain ⟨K, hK, hφK⟩ := hP φ.2
  have htop : IsOpen (groupG.pts F2 : Set (GL3 F2)) := by rw [groupG_pts]; exact isOpen_univ
  obtain ⟨m, hm, hmK⟩ :=
    exists_Km_subset_open (htop.isOpenMap_subtype_val _ hK) ⟨1, K.one_mem, rfl⟩
  refine ⟨m, hm, (mem_fixedSubmodule_iff _ _ _).mpr fun k hk => ?_⟩
  rcases hmK hk with ⟨k', hk', heq⟩
  exact (show k = k' from Subtype.ext heq.symm) ▸ (mem_fixedSubmodule_iff _ _ _).mp hφK k' hk'

private lemma dual_fixed_Km_finite {m : ℕ} (hm : 1 ≤ m) :
    Module.Finite ℂ (fixedSubmodule piDual (KmG m)) := by
  have hF : Module.Finite ℂ (fixedSubmodule piRep (KmG m)) :=
    piRep_isAdmissible.2 (KmG m) ((Km_isOpen hm).preimage continuous_subtype_val)
  rcases hF.fg_top with ⟨B, hB⟩
  let res : fixedSubmodule piDual (KmG m) →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun φ b => φ.1.1 b.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective res fun φ₁ φ₂ heq => ?_
  have hφ : φ₁.1 - φ₂.1 ∈ fixedSubmodule piDual (KmG m) := Submodule.sub_mem _ φ₁.2 φ₂.2
  have hzero : ∀ f ∈ fixedSubmodule piRep (KmG m), (φ₁ - φ₂).1.1 f = 0 := fun f hf => by
    let kerL : Submodule ℂ (fixedSubmodule piRep (KmG m)) :=
      { carrier := {x | (φ₁ - φ₂).1.1 x.1 = 0}
        zero_mem' := map_zero _
        add_mem' := fun {x y} hx hy => by
          change (φ₁ - φ₂).1.1 (x.1 + y.1) = 0; rw [map_add, hx, hy, add_zero]
        smul_mem' := fun c {x} hx => by
          change (φ₁ - φ₂).1.1 (c • x.1) = 0; rw [map_smul, hx, smul_zero] }
    have hmem : (⟨f, hf⟩ : fixedSubmodule piRep (KmG m)) ∈ Submodule.span ℂ (B : Set _) := by
      rw [hB]; exact Submodule.mem_top
    exact (Submodule.span_le (p := kerL)).mpr (fun b hb => by
      have hb0 := congrFun (show res φ₁ = res φ₂ from heq) ⟨b, hb⟩
      change φ₁.1.1 b.1 - φ₂.1.1 b.1 = 0
      exact sub_eq_zero.mpr hb0) hmem
  suffices h0 : (φ₁ - φ₂).1.1 = 0 by
    apply Subtype.ext; apply Subtype.ext; exact sub_eq_zero.mp h0
  ext f
  obtain ⟨N, hmN, _, hfN⟩ := exists_Km_fixing f m
  obtain ⟨R, hRne, hRm, hRdisj, hRcov⟩ :=
    exists_finset_left_cosets (Km m) (fun _ h => h.1) N (Km_mono hmN)
  have havg_mem : avgOverCosets R f ∈ fixedSubmodule piRep (KmG m) :=
    avgOverCosets_fixed hmN hRm hRdisj hRcov hfN
  have h0 := hzero _ havg_mem
  have hinv : ∀ r ∈ R, (φ₁ - φ₂).1.1 (piRep ⟨r, mem_Gpts r⟩ f) = (φ₁ - φ₂).1.1 f := by
    intro r hr
    have hfix := (mem_fixedSubmodule_iff piDual (KmG m) (φ₁.1 - φ₂.1)).mp hφ
      ⟨r⁻¹, mem_Gpts r⁻¹⟩ ((Km m).inv_mem (hRm r hr))
    have h1 : (piDual ⟨r⁻¹, mem_Gpts r⁻¹⟩ (φ₁.1 - φ₂.1)).1 f = (φ₁.1 - φ₂.1).1 f :=
      LinearMap.congr_fun (congrArg Subtype.val hfix) f
    have h2 : (piDual ⟨r⁻¹, mem_Gpts r⁻¹⟩ (φ₁.1 - φ₂.1)).1 f =
        (φ₁.1 - φ₂.1).1 (piRep ⟨r, mem_Gpts r⟩ f) := by
      have hc := mkContragredient_spec piRep ⟨r⁻¹, mem_Gpts r⁻¹⟩ (φ₁.1 - φ₂.1) f
      have hri : (⟨r⁻¹, mem_Gpts r⁻¹⟩ : groupG.pts F2)⁻¹ = ⟨r, mem_Gpts r⟩ :=
        Subtype.ext (inv_inv r)
      rwa [hri] at hc
    rw [h2] at h1; exact h1
  simp only [avgOverCosets, map_smul, map_sum, smul_eq_mul] at h0
  rw [Finset.sum_congr rfl hinv, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hRne.card_pos.ne'), one_mul] at h0
  exact h0

private lemma rank_rhs_le_aleph0 :
    Module.rank ℂ (TwistedJacquet piDual (groupU.pts F2) (invChar charPsi)) ≤ Cardinal.aleph0 := by
  refine (LinearMap.rank_le_of_surjective _ (Submodule.mkQ_surjective _)).trans ?_
  have hfin : ∀ k : ℕ, ∃ S : Finset (SmoothDual piRep),
      fixedSubmodule piDual (KmG (k + 1)) ≤ Submodule.span ℂ (S : Set (SmoothDual piRep)) := by
    intro k
    have hF : Module.Finite ℂ (fixedSubmodule piDual (KmG (k + 1))) :=
      dual_fixed_Km_finite (Nat.succ_pos k)
    rcases hF.fg_top with ⟨T, hT⟩
    classical
    refine ⟨T.image Subtype.val, fun φ hφ => ?_⟩
    have hmem : (⟨φ, hφ⟩ : fixedSubmodule piDual (KmG (k + 1))) ∈ Submodule.span ℂ (T : Set _) := by
      rw [hT]; trivial
    have himg := Submodule.apply_mem_span_image_of_mem_span (Submodule.subtype _) hmem
    rwa [Finset.coe_image]
  choose S hS using hfin
  let U : Set (SmoothDual piRep) := ⋃ k : ℕ, (S k : Set (SmoothDual piRep))
  have hspan : Submodule.span ℂ U = ⊤ := eq_top_iff.mpr fun φ _ => by
    let M : Submodule ℂ (Module.Dual ℂ VSpace) :=
      (Submodule.span ℂ U).map (smoothSubmodule piRep.dual).subtype
    have hle : smoothSubmodule piRep.dual ≤ M :=
      iSup_le fun K => iSup_le fun hK ψ hψ => by
        have hKo : IsOpen ((K : Set (groupG.pts F2))) := hK
        let toG : GL3 F2 → groupG.pts F2 := fun g => ⟨g, mem_Gpts g⟩
        have htoG : Continuous toG := Continuous.subtype_mk continuous_id mem_Gpts
        have hUo : IsOpen (toG ⁻¹' (K : Set (groupG.pts F2))) := hKo.preimage htoG
        have h1U : (1 : GL3 F2) ∈ toG ⁻¹' (K : Set (groupG.pts F2)) := K.one_mem
        obtain ⟨m, hm, hKm⟩ := exists_Km_subset_open hUo h1U
        have hψs : ψ ∈ smoothSubmodule piRep.dual :=
          Submodule.mem_iSup_of_mem K (Submodule.mem_iSup_of_mem hKo hψ)
        have hfix : (⟨ψ, hψs⟩ : SmoothDual piRep) ∈ fixedSubmodule piDual (KmG m) := by
          rw [mem_fixedSubmodule_iff]; intro g hg
          apply Subtype.ext
          exact (mem_fixedSubmodule_iff _ _ _).mp hψ g (hKm hg)
        have hm_eq : m - 1 + 1 = m := by omega
        rw [← hm_eq] at hfix
        have hmemU : (⟨ψ, hψs⟩ : SmoothDual piRep) ∈ Submodule.span ℂ U :=
          Submodule.span_mono
            (Set.subset_iUnion (fun k => (S k : Set (SmoothDual piRep))) (m - 1))
            (hS (m - 1) hfix)
        exact ⟨⟨ψ, hψs⟩, hmemU, rfl⟩
    rcases hle φ.2 with ⟨ψ', hψ'U, heq⟩
    have : ψ' = φ := Subtype.ext heq
    exact this ▸ hψ'U
  have hcnt : U.Countable := Set.countable_iUnion fun k => (S k).countable_toSet
  have hcard : Cardinal.mk U ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  calc Module.rank ℂ (SmoothDual piRep) = Module.rank ℂ (Submodule.span ℂ U) := by
        rw [hspan, rank_top]
    _ ≤ Cardinal.mk U := rank_span_le U
    _ ≤ Cardinal.aleph0 := hcard

/-! ### Section 7: Uncountable rank of `(V_{U, ψ})^∨` -/

private def U0 : Subgroup (groupU.pts F2) where
  carrier := {u | ‖u.1.1 1 2‖ ≤ 1 ∧ ‖u.1.1 0 2‖ ≤ 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases (mem_groupU_iff a.1).mp a.2 with ⟨ya, za, ea⟩
    rcases (mem_groupU_iff b.1).mp b.2 with ⟨yb, zb, eb⟩
    have hy : (a * b).1.1 1 2 = ya + yb := by
      change (a.1 * b.1).1 1 2 = _; rw [ea, eb, uGL_mul]; rfl
    have hz : (a * b).1.1 0 2 = za + zb := by
      change (a.1 * b.1).1 0 2 = _; rw [ea, eb, uGL_mul]; rfl
    have hya : ‖ya‖ ≤ 1 := by simpa [ea, uGL, uMat] using ha.1
    have hza : ‖za‖ ≤ 1 := by simpa [ea, uGL, uMat] using ha.2
    have hyb : ‖yb‖ ≤ 1 := by simpa [eb, uGL, uMat] using hb.1
    have hzb : ‖zb‖ ≤ 1 := by simpa [eb, uGL, uMat] using hb.2
    exact ⟨hy ▸ (Padic.nonarchimedean _ _).trans (max_le hya hyb),
      hz ▸ (Padic.nonarchimedean _ _).trans (max_le hza hzb)⟩
  inv_mem' {a} ha := by
    rcases (mem_groupU_iff a.1).mp a.2 with ⟨y, z, ea⟩
    have hy : (a⁻¹).1.1 1 2 = -y := by change (a.1⁻¹).1 1 2 = _; rw [ea]; rfl
    have hz : (a⁻¹).1.1 0 2 = -z := by change (a.1⁻¹).1 0 2 = _; rw [ea]; rfl
    have hya : ‖y‖ ≤ 1 := by simpa [ea, uGL, uMat] using ha.1
    have hza : ‖z‖ ≤ 1 := by simpa [ea, uGL, uMat] using ha.2
    exact ⟨by rw [hy, norm_neg]; exact hya, by rw [hz, norm_neg]; exact hza⟩

private lemma groupU_mul_comm (a b : groupU.pts F2) : a * b = b * a := by
  rcases (mem_groupU_iff a.1).mp a.2 with ⟨ya, za, ea⟩
  rcases (mem_groupU_iff b.1).mp b.2 with ⟨yb, zb, eb⟩
  apply Subtype.ext
  change a.1 * b.1 = b.1 * a.1
  rw [ea, eb, uGL_mul, uGL_mul, add_comm ya yb, add_comm za zb]

private lemma u0Normal : U0.Normal :=
  ⟨fun u hu g => by rw [groupU_mul_comm g u, mul_inv_cancel_right]; exact hu⟩

private abbrev UQuot : Type := groupU.pts F2 ⧸ U0

private noncomputable def uqMk (u : groupU.pts F2) : UQuot := QuotientGroup.mk u

private noncomputable def phiRaw (n : ℕ) (f : VSpace) (u : groupU.pts F2) : ℂ :=
  (((charPsi u : ℂˣ) : ℂ))⁻¹ * f.1 (dMat n * u.1) 0

private lemma redMod2_uGL (a b : F2) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hk : uGL a b ∈ K0) :
    redMod2 ⟨uGL a b, hk⟩ = uGL (PadicInt.toZMod ⟨a, ha⟩) (PadicInt.toZMod ⟨b, hb⟩) := by
  apply Units.ext; ext i j; rw [redMod2_entry]
  rcases fin3_cases i with rfl | rfl | rfl
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact toZMod_val_eq _ (Or.inr ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
    · exact toZMod_eq_of_val _ hb rfl
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inr ⟨rfl, rfl⟩)
    · exact toZMod_eq_of_val _ ha rfl
  · rcases fin3_cases j with rfl | rfl | rfl
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inl ⟨rfl, rfl⟩)
    · exact toZMod_val_eq _ (Or.inr ⟨rfl, rfl⟩)

private lemma dMat_conj_uGL (n : ℕ) (y z : F2) :
    dMat n * uGL y z * (dMat n)⁻¹ = uGL y ((2 : F2) ^ n * z) := by
  have hn := pow_ne_zero n two_ne_zero_F2
  apply Units.ext; ext i j
  change (Matrix.diagonal ![(2 : F2) ^ n, 1, 1] * (uGL y z).1 *
    Matrix.diagonal ![((2 : F2) ^ n)⁻¹, 1⁻¹, 1⁻¹]) i j = (uGL y ((2 : F2) ^ n * z)).1 i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    (dsimp only [uGL, uMat, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, Matrix.head_cons]
     (first
      | (rw [mul_one, mul_inv_cancel₀ hn])
      | (simp only [mul_zero, zero_mul, mul_one, one_mul, inv_one])))

private lemma phiRaw_left_U0 (n : ℕ) (f : VSpace) {u₀ : groupU.pts F2} (hu₀ : u₀ ∈ U0)
    (u : groupU.pts F2) : phiRaw n f (u₀ * u) = phiRaw n f u := by
  rcases (mem_groupU_iff u₀.1).mp u₀.2 with ⟨y₀, z₀, e₀⟩
  have hy₀ : ‖y₀‖ ≤ 1 := by simpa [e₀, uGL, uMat] using hu₀.1
  have hz₀ : ‖z₀‖ ≤ 1 := by simpa [e₀, uGL, uMat] using hu₀.2
  have hzn : ‖(2 : F2) ^ n * z₀‖ ≤ 1 := by
    rw [norm_mul, norm_two_pow]
    exact mul_le_one₀ (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)) (norm_nonneg _) hz₀
  let c : GL3 F2 := uGL y₀ ((2 : F2) ^ n * z₀)
  have hcK : c ∈ K0 := by
    have hum : ∀ {p q : F2}, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → ∀ i j : Fin 3, ‖uMat p q i j‖ ≤ 1 := by
      intro p q hp hq i j
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        (dsimp only [uMat, Matrix.of_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, Matrix.head_cons]
         (first | exact hp | exact hq | (rw [norm_zero]; exact zero_le_one) | rw [norm_one]))
    exact ⟨hum hy₀ hzn,
      hum (by rwa [norm_neg]) (by rwa [norm_neg])⟩
  have hred : redMod2 ⟨c, hcK⟩ =
      uGL (PadicInt.toZMod ⟨y₀, hy₀⟩) (PadicInt.toZMod ⟨(2 : F2) ^ n * z₀, hzn⟩) :=
    redMod2_uGL y₀ ((2 : F2) ^ n * z₀) hy₀ hzn hcK
  have hrew : dMat n * (u₀ * u).1 = c * (dMat n * u.1) := by
    change dMat n * (u₀.1 * u.1) = _
    dsimp only [c]; rw [e₀, ← dMat_conj_uGL]; group
  have hf0 : f.1 (dMat n * (u₀ * u).1) 0 =
      ((charPsi u₀ : ℂˣ) : ℂ) * f.1 (dMat n * u.1) 0 := by
    rw [hrew, f.2.1 ⟨c, ⟨0, ⟨c, hcK⟩, by simp [zScalar_zero]⟩⟩, sigmaTilde_of_K0 ⟨c, hcK⟩, hred,
      sigmaHom_uGL_zero]
    have hpsi : ((charPsi u₀ : ℂˣ) : ℂ) =
        if PadicInt.toZMod ⟨y₀, hy₀⟩ = 0 then 1 else -1 := by
      have : charPsi u₀ = psi0 y₀ := by change psi0 (u₀.1.1 1 2) = _; rw [e₀]; rfl
      rw [this]; exact psi0_int_val ⟨y₀, hy₀⟩
    rw [hpsi]
  simp only [phiRaw, map_mul, Units.val_mul, mul_inv, hf0]
  have hne : ((charPsi u₀ : ℂˣ) : ℂ) ≠ 0 := (charPsi u₀).ne_zero
  field_simp

private noncomputable def phiFun (n : ℕ) (f : VSpace) : UQuot → ℂ :=
  Quotient.lift (phiRaw n f) fun a b hab => by
    have hmem : a⁻¹ * b ∈ U0 := QuotientGroup.leftRel_apply.mp hab
    have : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
    rw [← this, groupU_mul_comm a _, phiRaw_left_U0 n f hmem]

private lemma dMat_u_mem_coset_bounds {n : ℕ} {u : groupU.pts F2} {s : GL3 F2}
    (h : dMat n * u.1 * s⁻¹ ∈ ZK) :
    ∃ (N R : ℕ), (∀ (m : ℕ) (v : groupU.pts F2), dMat m * v.1 * s⁻¹ ∈ ZK → m ≤ N) ∧
      (∀ v : groupU.pts F2, dMat n * v.1 * s⁻¹ ∈ ZK →
        ‖v.1.1 1 2‖ ≤ (2 : ℝ) ^ (R : ℤ) ∧ ‖v.1.1 0 2‖ ≤ (2 : ℝ) ^ (R : ℤ)) := by
  let _ := h
  obtain ⟨ds, us, hus, hds⟩ := exists_zpow_unit (Matrix.det s.1) (gl_det_ne_zero s)
  have hdnorm : ‖Matrix.det s.1‖ = (2 : ℝ) ^ (-ds) := by
    rw [hds, norm_mul, norm_two_zpow, show ‖(us : F2)‖ = 1 from hus, mul_one]
  obtain ⟨⟨i₀, j₀⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun ij => ‖s.1 ij.1 ij.2‖) ⟨(0, 0), Finset.mem_univ _⟩
  let M : ℝ := ‖s.1 i₀ j₀‖
  have hM_pos : 0 < M := lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 =>
    (gl_det_ne_zero s) (by
      have : s.1 = 0 := by
        ext i j; exact norm_le_zero_iff.mp (by simpa [M, h0] using hmax (i, j) (Finset.mem_univ _))
      simp [this]))
  obtain ⟨K, hK⟩ : ∃ K : ℕ, M ≤ (2 : ℝ) ^ (K : ℤ) := by
    rcases norm_F2_eq_zero_or_zpow (s.1 i₀ j₀) with h0 | ⟨k, hk⟩
    · exact False.elim (hM_pos.ne' (by simp [M, h0]))
    · refine ⟨(-k).toNat, le_of_eq_of_le hk (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
  have hcore : ∀ (m : ℕ) (v : groupU.pts F2), dMat m * v.1 * s⁻¹ ∈ ZK →
      m ≤ (ds + 3 * (K : ℤ)).toNat ∧
      ‖v.1.1 1 2‖ ≤ (2 : ℝ) ^ (((m : ℤ) + ds.natAbs + (K : ℤ)).toNat : ℤ) ∧
      ‖v.1.1 0 2‖ ≤ (2 : ℝ) ^ (((2 * (m : ℤ)) + ds.natAbs + (K : ℤ)).toNat : ℤ) := by
    intro m v hmv
    rcases hmv with ⟨t, k, htk⟩
    have hprod : dMat m * v.1 = zScalar t * (k.1 * s) := by
      calc dMat m * v.1 = (dMat m * v.1 * s⁻¹) * s := by group
        _ = zScalar t * (k.1 * s) := by rw [htk]; simp [mul_assoc]
    rcases (mem_groupU_iff v.1).mp v.2 with ⟨y, z, ev⟩
    have hdet_eq : ‖Matrix.det (dMat m * v.1).1‖ = ‖Matrix.det (zScalar t * (k.1 * s)).1‖ := by
      rw [hprod]
    have hdet_u : Matrix.det v.1.1 = 1 := by
      rw [ev, Matrix.det_fin_three]; simp [uGL, uMat]
    have hdet_d : Matrix.det (dMat m).1 = (2 : F2) ^ m := by
      simp [dMat, diagPow, diagGL, Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Units.val_mul, Matrix.det_mul, norm_mul, hdet_u, mul_one, hdet_d,
      norm_two_pow, zScalar_det, norm_two_zpow, K0_norm_det, one_mul, hdnorm] at hdet_eq
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hdet_eq
    have hexp : -(m : ℤ) = -(3 * t) + -ds :=
      zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) hdet_eq
    have hent : ∀ i j, ‖(dMat m * v.1).1 i j‖ ≤ (2 : ℝ) ^ (K - t) := fun i j => by
      rw [hprod]
      have hks := norm_mat_mul_le k.1.1 s.1 zero_le_one hM_pos.le k.2.1
        (fun a b => hmax (a, b) (Finset.mem_univ _)) i j
      have hent : (zScalar t * (k.1 * s)).1 i j = (2 : F2) ^ t * (k.1.1 * s.1) i j := by
        change ((((2 : F2) ^ t) • (1 : Matrix (Fin 3) (Fin 3) F2)) * (k.1.1 * s.1)) i j = _
        rw [Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul]
      rw [hent]
      rw [one_mul] at hks; rw [norm_mul, norm_two_zpow]
      calc (2 : ℝ) ^ (-t) * ‖(k.1.1 * s.1) i j‖
          ≤ (2 : ℝ) ^ (-t) * (2 : ℝ) ^ (K : ℤ) :=
            mul_le_mul_of_nonneg_left (hks.trans hK) (by positivity)
        _ = (2 : ℝ) ^ ((K : ℤ) - t) := by
            rw [← zpow_add₀ (by norm_num)]; congr 1; omega
    have h22 : (dMat m * v.1).1 2 2 = 1 := by
      rw [ev]; simp [dMat, diagPow, diagGL, Matrix.diagonal, uGL, uMat, Matrix.mul_apply]
    have ht_le : t ≤ (K : ℤ) := by
      have := hent 2 2; rw [h22, norm_one] at this
      by_contra hgt
      have : (2 : ℝ) ^ ((K : ℤ) - t) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
      linarith
    have h12 : (dMat m * v.1).1 1 2 = y := by
      rw [ev]; simp [dMat, diagPow, diagGL, Matrix.diagonal, uGL, uMat, Matrix.mul_apply]
    have h02 : (dMat m * v.1).1 0 2 = (2 : F2) ^ m * z := by
      rw [ev]; simp [dMat, diagPow, diagGL, Matrix.diagonal, uGL, uMat, Matrix.mul_apply]
    have hy_eq : v.1.1 1 2 = y := by rw [ev]; rfl
    have hz_eq : v.1.1 0 2 = z := by rw [ev]; rfl
    refine ⟨by omega, ?_, ?_⟩
    · rw [hy_eq, ← h12]
      exact (hent 1 2).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · have h0 := hent 0 2
      rw [h02, norm_mul, norm_two_pow] at h0
      have hz_le : ‖z‖ ≤ (2 : ℝ) ^ ((m : ℤ) + ((K : ℤ) - t)) := by
        calc ‖z‖ = (2 : ℝ) ^ (m : ℤ) * ((2 : ℝ) ^ (-(m : ℤ)) * ‖z‖) := by
              rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; simp
          _ ≤ (2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ ((K : ℤ) - t) :=
              mul_le_mul_of_nonneg_left h0 (by positivity)
          _ = (2 : ℝ) ^ ((m : ℤ) + ((K : ℤ) - t)) := by rw [← zpow_add₀ (by norm_num)]
      rw [hz_eq]
      exact hz_le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  refine ⟨(ds + 3 * (K : ℤ)).toNat, ((2 * (n : ℤ)) + ds.natAbs + (K : ℤ)).toNat,
    fun m v hmv => (hcore m v hmv).1, fun v hnv => ⟨?_, (hcore n v hnv).2.2⟩⟩
  exact (hcore n v hnv).2.1.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))

private lemma uquot_ball_finite (R : ℕ) :
    {q : UQuot | ∃ u : groupU.pts F2, uqMk u = q ∧
      ‖u.1.1 1 2‖ ≤ (2 : ℝ) ^ (R : ℤ) ∧ ‖u.1.1 0 2‖ ≤ (2 : ℝ) ^ (R : ℤ)}.Finite := by
  set B := {q : UQuot | ∃ u : groupU.pts F2, uqMk u = q ∧
    ‖u.1.1 1 2‖ ≤ (2 : ℝ) ^ (R : ℤ) ∧ ‖u.1.1 0 2‖ ≤ (2 : ℝ) ^ (R : ℤ)}
  have hsc : ∀ {x : F2}, ‖x‖ ≤ (2 : ℝ) ^ (R : ℤ) → ‖(2 : F2) ^ R * x‖ ≤ 1 := by
    intro x hx; rw [norm_mul, norm_two_pow]
    calc (2 : ℝ) ^ (-(R : ℤ)) * ‖x‖ ≤ (2 : ℝ) ^ (-(R : ℤ)) * (2 : ℝ) ^ (R : ℤ) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  let enc : B → ZMod (2 ^ R) × ZMod (2 ^ R) := fun q =>
    let u := q.2.choose
    let hu := q.2.choose_spec
    (PadicInt.toZModPow R ⟨(2 : F2) ^ R * u.1.1 1 2, hsc hu.2.1⟩,
     PadicInt.toZModPow R ⟨(2 : F2) ^ R * u.1.1 0 2, hsc hu.2.2⟩)
  have hinj : Function.Injective enc := by
    intro q₁ q₂ heq
    set u₁ := q₁.2.choose; have hu₁ := q₁.2.choose_spec
    set u₂ := q₂.2.choose; have hu₂ := q₂.2.choose_spec
    apply Subtype.ext
    rw [← hu₁.1, ← hu₂.1]
    change QuotientGroup.mk u₁ = QuotientGroup.mk u₂
    rw [Quotient.eq'', QuotientGroup.leftRel_apply]
    have hcoord : ∀ {x₁ x₂ : F2} (h₁ : ‖x₁‖ ≤ (2 : ℝ) ^ (R : ℤ))
        (h₂ : ‖x₂‖ ≤ (2 : ℝ) ^ (R : ℤ)),
        PadicInt.toZModPow R ⟨(2 : F2) ^ R * x₁, hsc h₁⟩ =
          PadicInt.toZModPow R ⟨(2 : F2) ^ R * x₂, hsc h₂⟩ →
        ‖x₂ - x₁‖ ≤ 1 := by
      intro x₁ x₂ h₁ h₂ hc
      let z₁ : Z2 := ⟨(2 : F2) ^ R * x₁, hsc h₁⟩
      let z₂ : Z2 := ⟨(2 : F2) ^ R * x₂, hsc h₂⟩
      have hker : z₂ - z₁ ∈ Ideal.span {(2 : Z2) ^ R} := by
        have hm : z₂ - z₁ ∈ RingHom.ker (PadicInt.toZModPow R) := by
          rw [RingHom.mem_ker]
          exact (z2_toZModPow_sub R z₂ z₁).trans (sub_eq_zero.mpr hc.symm)
        rw [PadicInt.ker_toZModPow] at hm
        simpa using hm
      have hn : ‖(2 : F2) ^ R * (x₂ - x₁)‖ ≤ (2 : ℝ) ^ (-(R : ℤ)) := by
        have hzp : ‖z₂ - z₁‖ ≤ (2 : ℝ) ^ (-(R : ℤ)) :=
          (PadicInt.norm_le_pow_iff_mem_span_pow (z₂ - z₁) R).mpr hker
        rw [mul_sub]; exact hzp
      rw [norm_mul, norm_two_pow] at hn
      calc ‖x₂ - x₁‖ = (2 : ℝ) ^ (R : ℤ) * ((2 : ℝ) ^ (-(R : ℤ)) * ‖x₂ - x₁‖) := by
            rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; simp
        _ ≤ (2 : ℝ) ^ (R : ℤ) * (2 : ℝ) ^ (-(R : ℤ)) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
    rcases (mem_groupU_iff u₁.1).mp u₁.2 with ⟨y₁, z₁, e₁⟩
    rcases (mem_groupU_iff u₂.1).mp u₂.2 with ⟨y₂, z₂, e₂⟩
    have hd12 : (u₁⁻¹ * u₂).1.1 1 2 = u₂.1.1 1 2 - u₁.1.1 1 2 := by
      change (u₁.1⁻¹ * u₂.1).1 1 2 = _; rw [e₁, e₂]
      change (uGL (-y₁) (-z₁) * uGL y₂ z₂).1 1 2 = y₂ - y₁
      rw [uGL_mul]; change -y₁ + y₂ = y₂ - y₁; ring
    have hd02 : (u₁⁻¹ * u₂).1.1 0 2 = u₂.1.1 0 2 - u₁.1.1 0 2 := by
      change (u₁.1⁻¹ * u₂.1).1 0 2 = _; rw [e₁, e₂]
      change (uGL (-y₁) (-z₁) * uGL y₂ z₂).1 0 2 = z₂ - z₁
      rw [uGL_mul]; change -z₁ + z₂ = z₂ - z₁; ring
    exact ⟨hd12 ▸ hcoord hu₁.2.1 hu₂.2.1 (congrArg Prod.fst heq),
      hd02 ▸ hcoord hu₁.2.2 hu₂.2.2 (congrArg Prod.snd heq)⟩
  have _ : Finite B := Finite.of_injective enc hinj
  exact Set.toFinite B

private lemma phiFun_finiteSupport (n : ℕ) (f : VSpace) :
    (Function.support (phiFun n f)).Finite := by
  rcases f.2.2 with ⟨S, hS⟩
  have hcos : ∀ s : GL3 F2,
      {q : UQuot | ∃ u : groupU.pts F2, uqMk u = q ∧ dMat n * u.1 * s⁻¹ ∈ ZK}.Finite := by
    intro s
    by_cases hne : ∃ u : groupU.pts F2, dMat n * u.1 * s⁻¹ ∈ ZK
    · rcases hne with ⟨u₀, hu₀⟩
      obtain ⟨_, R, _, hR⟩ := dMat_u_mem_coset_bounds hu₀
      exact (uquot_ball_finite R).subset fun q ⟨u, hq, hu⟩ => ⟨u, hq, hR u hu⟩
    · convert Set.finite_empty
      refine Set.eq_empty_iff_forall_notMem.mpr fun q => ?_
      rintro ⟨u, _, hu⟩; exact hne ⟨u, hu⟩
  refine (S.finite_toSet.biUnion fun s _ => hcos s).subset fun q hq => ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hfu : f.1 (dMat n * u.1) ≠ 0 := fun h0 => hq (by simp [phiFun, phiRaw, h0])
  rcases hS _ hfu with ⟨s, hs, hus⟩
  exact Set.mem_biUnion hs ⟨u, rfl, hus⟩

private lemma phiFun_eventually_zero (f : VSpace) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → phiFun n f = 0 := by
  rcases f.2.2 with ⟨S, hS⟩
  have hbound : ∀ s : GL3 F2, ∃ N : ℕ, ∀ (n : ℕ) (u : groupU.pts F2),
      dMat n * u.1 * s⁻¹ ∈ ZK → n ≤ N := by
    intro s
    by_cases hne : ∃ (n : ℕ) (u : groupU.pts F2), dMat n * u.1 * s⁻¹ ∈ ZK
    · rcases hne with ⟨n₀, u₀, hu₀⟩
      obtain ⟨N, _, hN, _⟩ := dMat_u_mem_coset_bounds hu₀
      exact ⟨N, hN⟩
    · exact ⟨0, fun n u hu => False.elim (hne ⟨n, u, hu⟩)⟩
  choose N hN using hbound
  refine ⟨S.sup N, fun n hn => funext fun q => ?_⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  change phiRaw n f u = 0
  have hf0 : f.1 (dMat n * u.1) = 0 := Classical.not_not.mp fun hne => by
    rcases hS _ hne with ⟨s, hs, hus⟩
    exact absurd (hN s n u hus) (not_le.mpr (lt_of_le_of_lt (Finset.le_sup hs) hn))
  simp [phiRaw, hf0]

private noncomputable def lam (n : ℕ) : VSpace →ₗ[ℂ] ℂ where
  toFun f := ∑ᶠ q : UQuot, phiFun n f q
  map_add' f₁ f₂ := by
    have heq : phiFun n (f₁ + f₂) = phiFun n f₁ + phiFun n f₂ := by
      ext q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      change phiRaw n (f₁ + f₂) u = phiRaw n f₁ u + phiRaw n f₂ u
      simp [phiRaw, mul_add]
    change ∑ᶠ q, phiFun n (f₁ + f₂) q = (∑ᶠ q, phiFun n f₁ q) + ∑ᶠ q, phiFun n f₂ q
    rw [heq]; exact finsum_add_distrib (phiFun_finiteSupport n f₁) (phiFun_finiteSupport n f₂)
  map_smul' c f := by
    have heq : phiFun n (c • f) = fun q => c * phiFun n f q := by
      ext q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      change phiRaw n (c • f) u = c * phiRaw n f u
      simp [phiRaw]; ring
    simp [heq, ← mul_finsum]

private lemma lam_piRep_u (n : ℕ) (u₁ : groupU.pts F2) (f : VSpace) :
    lam n (piRep ⟨u₁.1, mem_Gpts u₁.1⟩ f) = ((charPsi u₁ : ℂˣ) : ℂ) * lam n f := by
  let tr : UQuot ≃ UQuot :=
    { toFun := Quotient.lift (fun u => uqMk (u * u₁)) fun a b hab => by
        change QuotientGroup.mk (a * u₁) = QuotientGroup.mk (b * u₁)
        rw [Quotient.eq'', QuotientGroup.leftRel_apply]
        have hm : a⁻¹ * b ∈ U0 := QuotientGroup.leftRel_apply.mp hab
        rwa [show (a * u₁)⁻¹ * (b * u₁) = u₁⁻¹ * (a⁻¹ * b) * u₁ by group,
          groupU_mul_comm u₁⁻¹, inv_mul_cancel_right]
      invFun := Quotient.lift (fun u => uqMk (u * u₁⁻¹)) fun a b hab => by
        change QuotientGroup.mk (a * u₁⁻¹) = QuotientGroup.mk (b * u₁⁻¹)
        rw [Quotient.eq'', QuotientGroup.leftRel_apply]
        have hm : a⁻¹ * b ∈ U0 := QuotientGroup.leftRel_apply.mp hab
        rwa [show (a * u₁⁻¹)⁻¹ * (b * u₁⁻¹) = u₁ * (a⁻¹ * b) * u₁⁻¹ by group,
          groupU_mul_comm u₁, mul_inv_cancel_right]
      left_inv := fun q => by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q; change uqMk _ = uqMk _; simp
      right_inv := fun q => by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q; change uqMk _ = uqMk _; simp }
  have hpt : ∀ q : UQuot, phiFun n (piRep ⟨u₁.1, mem_Gpts u₁.1⟩ f) q =
      ((charPsi u₁ : ℂˣ) : ℂ) * phiFun n f (tr q) := by
    intro q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    change phiRaw n (piRep ⟨u₁.1, mem_Gpts u₁.1⟩ f) u =
      ((charPsi u₁ : ℂˣ) : ℂ) * phiRaw n f (u * u₁)
    simp only [phiRaw, map_mul, Units.val_mul, mul_inv]
    have hne : ((charPsi u₁ : ℂˣ) : ℂ) ≠ 0 := (charPsi u₁).ne_zero
    have heq : f.1 (dMat n * u.1 * u₁.1) 0 = f.1 (dMat n * (u * u₁).1) 0 := by
      simp [mul_assoc]
    change ((charPsi u : ℂˣ) : ℂ)⁻¹ * f.1 (dMat n * u.1 * u₁.1) 0 = _
    rw [heq]; field_simp
  change ∑ᶠ q, phiFun n (piRep ⟨u₁.1, mem_Gpts u₁.1⟩ f) q = _
  simp_rw [hpt, ← mul_finsum]
  congr 1
  exact finsum_comp_equiv tr

private lemma jacquetKernel_le_ker_lam (n : ℕ) :
    twistedJacquetKernel piRep (groupU.pts F2) charPsi ≤ LinearMap.ker (lam n) := by
  rw [twistedJacquetKernel, Submodule.span_le]
  rintro _ ⟨u, hu, f, rfl⟩
  change lam n (piRep ⟨u.1, hu⟩ f - ((charPsi u : ℂˣ) : ℂ) • f) = 0
  rw [map_sub, map_smul, lam_piRep_u, smul_eq_mul, sub_self]

private noncomputable def lamBar (n : ℕ) :
    TwistedJacquet piRep (groupU.pts F2) charPsi →ₗ[ℂ] ℂ :=
  Submodule.liftQ _ (lam n) (jacquetKernel_le_ker_lam n)

private noncomputable def KM : Subgroup (groupM.pts F2) :=
  (Km 1).comap (groupM.pts F2).subtype

private lemma KM_isOpen : IsOpen (KM : Set (groupM.pts F2)) :=
  (Km_isOpen le_rfl).preimage continuous_subtype_val

private lemma lam_KM_invariant (n : ℕ) {m : groupM.pts F2} (hm : m ∈ KM) (f : VSpace) :
    lam n (piRep ⟨m.1, mem_Gpts m.1⟩ f) = lam n f := by
  have hm1 : m.1 ∈ Km 1 := hm
  rcases (mem_groupM_iff m.1).mp m.2 with ⟨m10, m20, m21, m11⟩
  let a := m.1.1 0 0; let b := m.1.1 0 1; let d := m.1.1 2 2
  let c₁ := m.1.1 0 2; let c₂ := m.1.1 1 2
  have ha1 : ‖a - 1‖ ≤ (2 : ℝ)⁻¹ := by simpa [a] using hm1.2 0 0
  have hd1 : ‖d - 1‖ ≤ (2 : ℝ)⁻¹ := by simpa [d] using hm1.2 2 2
  have hb1 : ‖b‖ ≤ (2 : ℝ)⁻¹ := by simpa [b] using hm1.2 0 1
  have hc1 : ‖c₁‖ ≤ (2 : ℝ)⁻¹ := by simpa [c₁] using hm1.2 0 2
  have hc2 : ‖c₂‖ ≤ (2 : ℝ)⁻¹ := by simpa [c₂] using hm1.2 1 2
  have ha_norm : ‖a‖ = 1 := by
    rw [show a = 1 + (a - 1) by ring,
      Padic.add_eq_max_of_ne (by rw [norm_one]; linarith), norm_one]
    exact max_eq_left (by linarith)
  have hd_norm : ‖d‖ = 1 := by
    rw [show d = 1 + (d - 1) by ring,
      Padic.add_eq_max_of_ne (by rw [norm_one]; linarith), norm_one]
    exact max_eq_left (by linarith)
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha_norm; norm_num at ha_norm
  have hd0 : d ≠ 0 := fun h => by rw [h, norm_zero] at hd_norm; norm_num at hd_norm
  let m0M : F2 → Matrix (Fin 3) (Fin 3) F2 := fun β => !![a, β, 0; 0, d, 0; 0, 0, d]
  let m0I : F2 → Matrix (Fin 3) (Fin 3) F2 :=
    fun β => !![a⁻¹, -a⁻¹ * β * d⁻¹, 0; 0, d⁻¹, 0; 0, 0, d⁻¹]
  have hm0_lr : ∀ β, m0M β * m0I β = 1 ∧ m0I β * m0M β = 1 := fun β => by
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      (first
        | (simp [m0M, m0I, Matrix.mul_apply, Fin.sum_univ_three,
             mul_inv_cancel₀ ha0, inv_mul_cancel₀ ha0, mul_inv_cancel₀ hd0, inv_mul_cancel₀ hd0];
           done)
        | (simp [m0M, m0I, Matrix.mul_apply, Fin.sum_univ_three]; field_simp; ring)))
  let m0 : GL3 F2 := ⟨m0M b, m0I b, (hm0_lr b).1, (hm0_lr b).2⟩
  let y₁ : F2 := d⁻¹ * c₂
  let z₁ : F2 := a⁻¹ * (c₁ - b * y₁)
  let u₁ : groupU.pts F2 := ⟨uGL y₁ z₁, (mem_groupU_iff _).mpr ⟨y₁, z₁, rfl⟩⟩
  have hfac : m.1 = m0 * u₁.1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [m0, m0M, u₁, uGL, uMat, Matrix.mul_apply, Fin.sum_univ_three,
        a, b, d, c₁, c₂, m10, m20, m21, m11, y₁, z₁,
        mul_inv_cancel_left₀ hd0, mul_inv_cancel_left₀ ha0]
  have hpsi_u1 : charPsi u₁ = 1 := by
    change psi0 y₁ = 1
    rw [psi0_eq_one_iff]; simp only [y₁, norm_mul, norm_inv, hd_norm, inv_one, one_mul]
    exact hc2
  have hm0_shape : m0.1 1 0 = 0 ∧ m0.1 2 0 = 0 ∧ m0.1 2 1 = 0 ∧ m0.1 1 1 = m0.1 2 2 := by
    simp [m0, m0M]
  have hm0_stab : m0 ∈ charStabilizerSet (groupG.pts F2) (groupU.pts F2) charPsi := by
    rw [← groupM_eq_charStabilizer]; exact (mem_groupM_iff m0).mpr hm0_shape
  have hconj_m0 : dMat n * m0 * (dMat n)⁻¹ ∈ Km 1 := by
    let mn : GL3 F2 := ⟨m0M ((2 : F2) ^ n * b), m0I ((2 : F2) ^ n * b),
      (hm0_lr _).1, (hm0_lr _).2⟩
    have heq : dMat n * m0 * (dMat n)⁻¹ = mn := by
      have hn := pow_ne_zero n two_ne_zero_F2
      apply Units.ext; ext i j
      change (Matrix.diagonal ![(2 : F2) ^ n, 1, 1] * m0.1 *
        Matrix.diagonal ![((2 : F2) ^ n)⁻¹, 1⁻¹, 1⁻¹]) i j = mn.1 i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        (dsimp only [m0, mn, m0M, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, Matrix.head_cons]
         (first
           | (rw [mul_comm ((2 : F2) ^ n) a, mul_assoc, mul_inv_cancel₀ hn, mul_one])
           | (simp only [mul_zero, zero_mul, mul_one, one_mul, inv_one])))
    rw [heq]
    refine mem_Km_of_close le_rfl mn fun i j => ?_
    have hnb : ‖(2 : F2) ^ n * b‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
      rw [zpow_neg_one, norm_mul, norm_two_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).trans hb1
    have ha1' : ‖a - 1‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by rwa [zpow_neg_one]
    have hd1' : ‖d - 1‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by rwa [zpow_neg_one]
    have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by positivity
    rw [Matrix.sub_apply]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      (dsimp only [mn, m0M, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, Matrix.head_cons]
       (first
         | (rw [if_pos rfl]; (first | exact ha1' | exact hd1'))
         | (rw [if_neg (by intro h; cases h), sub_zero];
            (first | exact hnb | (rw [norm_zero]; exact hpos1)))))
  have hstep_m0 : ∀ g : VSpace, lam n (piRep ⟨m0, mem_Gpts m0⟩ g) = lam n g := by
    intro g
    have conjU : ∀ u : groupU.pts F2, m0⁻¹ * u.1 * m0 ∈ groupU.pts F2 :=
      fun u => (hm0_stab.1.2 u.1 u.2).2
    have conjU' : ∀ u : groupU.pts F2, m0 * u.1 * m0⁻¹ ∈ groupU.pts F2 :=
      fun u => (hm0_stab.1.2 u.1 u.2).1
    have conjU0 : ∀ u ∈ U0, (⟨m0 * u.1 * m0⁻¹, conjU' u⟩ : groupU.pts F2) ∈ U0 := by
      intro u hu
      rcases (mem_groupU_iff u.1).mp u.2 with ⟨y, z, eu⟩
      have hy : ‖y‖ ≤ 1 := by simpa [eu, uGL, uMat] using hu.1
      have hz : ‖z‖ ≤ 1 := by simpa [eu, uGL, uMat] using hu.2
      have hce : m0 * u.1 * m0⁻¹ = uGL y (d⁻¹ * (a * z + b * y)) := by
        rw [eu]; exact m_conj_uGL m0 hm0_shape y z
      refine ⟨by simpa [hce, uGL, uMat] using hy, ?_⟩
      change ‖(m0 * u.1 * m0⁻¹).1 0 2‖ ≤ 1
      rw [hce]; change ‖d⁻¹ * (a * z + b * y)‖ ≤ 1
      rw [norm_mul, norm_inv, hd_norm, inv_one, one_mul]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, ha_norm, one_mul]; exact hz
      · rw [norm_mul]; exact mul_le_one₀ (by linarith) (norm_nonneg _) hy
    have conjU0_inv : ∀ u ∈ U0, (⟨m0⁻¹ * u.1 * m0, conjU u⟩ : groupU.pts F2) ∈ U0 := by
      intro u hu
      rcases (mem_groupU_iff u.1).mp u.2 with ⟨y, z, eu⟩
      have hy : ‖y‖ ≤ 1 := by simpa [eu, uGL, uMat] using hu.1
      have hz : ‖z‖ ≤ 1 := by simpa [eu, uGL, uMat] using hu.2
      have hce : m0⁻¹ * u.1 * m0 = uGL y (d * (a⁻¹ * z + (-a⁻¹ * b * d⁻¹) * y)) := by
        rw [eu]
        simpa [m0, m0I, inv_inv] using m_conj_uGL m0⁻¹ (isMShape_inv m0 hm0_shape) y z
      refine ⟨by simpa [hce, uGL, uMat] using hy, ?_⟩
      change ‖(m0⁻¹ * u.1 * m0).1 0 2‖ ≤ 1
      rw [hce]; change ‖d * (a⁻¹ * z + (-a⁻¹ * b * d⁻¹) * y)‖ ≤ 1
      rw [norm_mul, hd_norm, one_mul]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_inv, ha_norm, inv_one, one_mul]; exact hz
      · rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_inv, norm_inv, ha_norm, hd_norm]
        exact mul_le_one₀ (by linarith) (norm_nonneg _) hy
    let α : groupU.pts F2 →* groupU.pts F2 :=
      { toFun := fun u => ⟨m0⁻¹ * u.1 * m0, conjU u⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp [mul_assoc] }
    let β : groupU.pts F2 →* groupU.pts F2 :=
      { toFun := fun u => ⟨m0 * u.1 * m0⁻¹, conjU' u⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp [mul_assoc] }
    let eqQ : UQuot ≃ UQuot :=
      { toFun := Quotient.lift (fun u => uqMk (α u)) fun x y hxy => by
          change QuotientGroup.mk (α x) = QuotientGroup.mk (α y)
          rw [Quotient.eq'', QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
          exact conjU0_inv _ (QuotientGroup.leftRel_apply.mp hxy)
        invFun := Quotient.lift (fun u => uqMk (β u)) fun x y hxy => by
          change QuotientGroup.mk (β x) = QuotientGroup.mk (β y)
          rw [Quotient.eq'', QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
          exact conjU0 _ (QuotientGroup.leftRel_apply.mp hxy)
        left_inv := fun q => by
          obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
          change uqMk (β (α u)) = uqMk u; congr 1; apply Subtype.ext; change m0 * (m0⁻¹ * u.1 *
              m0) * m0⁻¹ = u.1; group
        right_inv := fun q => by
          obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
          change uqMk (α (β u)) = uqMk u; congr 1; apply Subtype.ext; change m0⁻¹ * (m0 * u.1 *
              m0⁻¹) * m0 = u.1; group }
    have hpt : ∀ q : UQuot, phiFun n (piRep ⟨m0, mem_Gpts m0⟩ g) q = phiFun n g (eqQ q) := by
      intro q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      change phiRaw n (piRep ⟨m0, mem_Gpts m0⟩ g) u = phiRaw n g (α u)
      have hpsi_eq : charPsi (α u) = charPsi u :=
        (hm0_stab.2 (α u) (by
            change m0 * (m0⁻¹ * u.1 * m0) * m0⁻¹ ∈ groupU.pts F2; convert u.2 using 1
            group)).symm.trans
          (by congr 1; apply Subtype.ext; change m0 * (m0⁻¹ * u.1 * m0) * m0⁻¹ = u.1; group)
      have hgf : g.1 (dMat n * u.1 * m0) = g.1 (dMat n * (α u).1) := by
        have hrew : dMat n * u.1 * m0 = (dMat n * m0 * (dMat n)⁻¹) * (dMat n * (α u).1) := by
          simp [α]; group
        rw [hrew, g.2.1 ⟨_, ⟨0, ⟨_, hconj_m0.1⟩, by simp [zScalar_zero]⟩⟩,
          sigmaTilde_of_Km1 hconj_m0, Module.End.one_apply]
      simp only [phiRaw, hpsi_eq]; exact congrArg (fun z => _ * z 0) hgf
    change ∑ᶠ q, phiFun n (piRep ⟨m0, mem_Gpts m0⟩ g) q = ∑ᶠ q, phiFun n g q
    simp_rw [hpt]
    exact finsum_comp_equiv eqQ
  have hmul : (⟨m.1, mem_Gpts m.1⟩ : groupG.pts F2) =
      ⟨m0, mem_Gpts m0⟩ * ⟨u₁.1, mem_Gpts u₁.1⟩ := Subtype.ext hfac
  rw [hmul, map_mul, Module.End.mul_apply, hstep_m0, lam_piRep_u, hpsi_u1, Units.val_one, one_mul]

private noncomputable def testF (r : ℕ) : VSpace :=
  singleCoset (dMat r) (Pi.single 0 1)

private lemma lam_testF_zero {n r : ℕ} (h : r < n) : lam n (testF r) = 0 := by
  suffices h0 : phiFun n (testF r) = 0 by
    change ∑ᶠ q, phiFun n (testF r) q = 0; simp [h0]
  ext q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  change phiRaw n (testF r) u = 0
  have hnot : dMat n * u.1 * (dMat r)⁻¹ ∉ ZK := by
    rintro ⟨t, k, htk⟩
    rcases (mem_groupU_iff u.1).mp u.2 with ⟨y, z, eu⟩
    have hdet : ‖Matrix.det (dMat n * u.1 * (dMat r)⁻¹).1‖ = ‖Matrix.det (zScalar t * k.1).1‖ := by
      rw [htk]
    have hdu : Matrix.det u.1.1 = 1 := by rw [eu, Matrix.det_fin_three]; simp [uGL, uMat]
    have hdd : ∀ j : ℕ, Matrix.det (dMat j).1 = (2 : F2) ^ j := fun j => by
      simp [dMat, diagPow, diagGL, Matrix.det_diagonal, Fin.prod_univ_three]
    have hdi : ‖Matrix.det (dMat r)⁻¹.1‖ = (2 : ℝ) ^ (r : ℤ) := by
      have h1 : ‖Matrix.det (dMat r).1‖ * ‖Matrix.det (dMat r)⁻¹.1‖ = 1 := by
        rw [← norm_mul, ← Matrix.det_mul, show (dMat r).1 * (dMat r)⁻¹.1 = 1 from (dMat r).val_inv,
          Matrix.det_one, norm_one]
      rw [hdd r, norm_two_pow] at h1
      calc ‖Matrix.det (dMat r)⁻¹.1‖
          = (2 : ℝ) ^ (r : ℤ) * ((2 : ℝ) ^ (-(r : ℤ)) * ‖Matrix.det (dMat r)⁻¹.1‖) := by
            rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
        _ = (2 : ℝ) ^ (r : ℤ) := by rw [h1, mul_one]
    simp only [Units.val_mul, Matrix.det_mul, norm_mul, hdu, mul_one, hdd, hdi,
      norm_two_pow, zScalar_det, norm_two_zpow, K0_norm_det] at hdet
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hdet
    have hexp : -(n : ℤ) + (r : ℤ) = -(3 * t) :=
      zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) hdet
    have ht1 : 1 ≤ t := by omega
    have h22 := congrArg (fun x : GL3 F2 => ‖x.1 2 2‖) htk
    have hlhs : (dMat n * u.1 * (dMat r)⁻¹).1 2 2 = 1 := by
      rw [eu]; simp [dMat, diagPow, diagGL, Matrix.diagonal, uGL, uMat, Matrix.mul_apply]
    have hrhs : ‖(zScalar t * k.1).1 2 2‖ ≤ (2 : ℝ) ^ (-t) := by
      have he2 : (zScalar t * k.1).1 2 2 = (2 : F2) ^ t * k.1.1 2 2 := by
        change ((((2 : F2) ^ t) • (1 : Matrix (Fin 3) (Fin 3) F2)) * k.1.1) 2 2 = _
        rw [Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul]
      rw [he2]
      rw [norm_mul, norm_two_zpow]
      exact mul_le_of_le_one_right (by positivity) (k.2.1 2 2)
    rw [hlhs, norm_one] at h22
    have hlt : (2 : ℝ) ^ (-t) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
    linarith
  simp [phiRaw, testF, singleCoset_of_not_mem (dMat r) _ hnot]

private lemma lam_testF_diag (r : ℕ) : lam r (testF r) ≠ 0 := by
  have hval : ∀ q : UQuot, phiFun r (testF r) q = 0 ∨ phiFun r (testF r) q = 1 := by
    intro q; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    change phiRaw r (testF r) u = 0 ∨ phiRaw r (testF r) u = 1
    by_cases hmem : dMat r * u.1 * (dMat r)⁻¹ ∈ ZK
    · right
      rcases (mem_groupU_iff u.1).mp u.2 with ⟨y, z, eu⟩
      have hce : dMat r * u.1 * (dMat r)⁻¹ = uGL y ((2 : F2) ^ r * z) := by
        rw [eu]; exact dMat_conj_uGL r y z
      rcases hmem with ⟨t, k, htk⟩
      have hdet := congrArg (fun x : GL3 F2 => ‖Matrix.det x.1‖) (hce.symm.trans htk)
      have hdu : Matrix.det (uGL y ((2 : F2) ^ r * z)).1 = 1 := by
        rw [Matrix.det_fin_three]; simp [uGL, uMat]
      simp only [hdu, norm_one, Units.val_mul, Matrix.det_mul, norm_mul, zScalar_det,
        norm_two_zpow, K0_norm_det, mul_one] at hdet
      have ht0 : t = 0 := by
        have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
          (show (2 : ℝ) ^ (0 : ℤ) = (2 : ℝ) ^ (-(3 * t)) by rw [zpow_zero]; exact hdet)
        omega
      subst ht0
      rw [zScalar_zero, one_mul] at htk
      have hk_eq : uGL y ((2 : F2) ^ r * z) = k.1 := hce.symm.trans htk
      have hy : ‖y‖ ≤ 1 := by
        have := k.2.1 1 2; rw [← hk_eq] at this; exact this
      have hzr : ‖(2 : F2) ^ r * z‖ ≤ 1 := by
        have := k.2.1 0 2; rw [← hk_eq] at this; exact this
      have hred : redMod2 k =
          uGL (PadicInt.toZMod ⟨y, hy⟩) (PadicInt.toZMod ⟨(2 : F2) ^ r * z, hzr⟩) := by
        have hsubk : k = ⟨uGL y ((2 : F2) ^ r * z), hk_eq.symm ▸ k.2⟩ := Subtype.ext hk_eq.symm
        rw [hsubk]; exact redMod2_uGL y ((2 : F2) ^ r * z) hy hzr _
      have hfeq : (testF r).1 (dMat r * u.1) 0 = ((charPsi u : ℂˣ) : ℂ) := by
        have h1 : dMat r * u.1 = k.1 * dMat r := by rw [← htk]; group
        rw [h1, testF, singleCoset_of_mem (dMat r) _ ⟨k.1, ⟨0, k, by simp [zScalar_zero]⟩⟩,
          sigmaTilde_of_K0, hred, sigmaHom_uGL_zero]
        have hpsi : ((charPsi u : ℂˣ) : ℂ) =
            if PadicInt.toZMod ⟨y, hy⟩ = 0 then 1 else -1 := by
          have : charPsi u = psi0 y := by change psi0 (u.1.1 1 2) = _; rw [eu]; rfl
          rw [this]; exact psi0_int_val ⟨y, hy⟩
        simp [hpsi]
      simp [phiRaw, hfeq]
    · left
      simp [phiRaw, testF, singleCoset_of_not_mem (dMat r) _ hmem]
  have hfin := phiFun_finiteSupport r (testF r)
  let S : Finset UQuot := hfin.toFinset
  have h1mem : uqMk 1 ∈ S := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    change phiRaw r (testF r) 1 ≠ 0
    simp [phiRaw, testF, singleCoset_self]
  have hsum : lam r (testF r) = (S.card : ℂ) := by
    change ∑ᶠ q, phiFun r (testF r) q = (S.card : ℂ)
    rw [finsum_eq_sum _ hfin]
    have hone : ∀ q ∈ S, phiFun r (testF r) q = 1 := fun q hq =>
      (hval q).resolve_left (hfin.mem_toFinset.mp hq)
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨uqMk 1, h1mem⟩).ne'

private lemma lamBar_eventually_zero
    (x : TwistedJacquet piRep (groupU.pts F2) charPsi) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → lamBar n x = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨N, hN⟩ := phiFun_eventually_zero f
  refine ⟨N, fun n hn => ?_⟩
  change ∑ᶠ q, phiFun n f q = 0
  simp [hN n hn]

private lemma lamBar_finSupport (c : ℕ → ℂ)
    (x : TwistedJacquet piRep (groupU.pts F2) charPsi) :
    (Function.support (fun n : ℕ => c n * lamBar n x)).Finite := by
  obtain ⟨N, hN⟩ := lamBar_eventually_zero x
  refine (Finset.range (N + 1)).finite_toSet.subset fun n hn => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hn (by simp [hN n (by omega)])

private noncomputable def rawBigPhi (c : ℕ → ℂ) :
    Module.Dual ℂ (TwistedJacquet piRep (groupU.pts F2) charPsi) where
  toFun x := ∑ᶠ n : ℕ, c n * lamBar n x
  map_add' x y := by
    simp_rw [map_add, mul_add]
    exact finsum_add_distrib (lamBar_finSupport c x) (lamBar_finSupport c y)
  map_smul' a x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    have : (fun n => c n * (a * lamBar n x)) = (fun n => a * (c n * lamBar n x)) := by
      ext n; ring
    rw [this, ← mul_finsum]

private lemma rawBigPhi_smooth (c : ℕ → ℂ) : rawBigPhi c ∈ smoothSubmodule piJac.dual := by
  have hfix : rawBigPhi c ∈ fixedSubmodule piJac.dual KM := by
    rw [mem_fixedSubmodule_iff]
    intro m hm
    apply LinearMap.ext; intro x
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    change ∑ᶠ n, c n * lam n (piRep ⟨(m⁻¹).1, mem_Gpts _⟩ f) = ∑ᶠ n, c n * lam n f
    have hinv : m⁻¹ ∈ KM := KM.inv_mem hm
    simp_rw [lam_KM_invariant _ hinv]
  exact Submodule.mem_iSup_of_mem KM (Submodule.mem_iSup_of_mem KM_isOpen hfix)

private noncomputable def bigPhi : (ℕ → ℂ) →ₗ[ℂ] SmoothDual piJac where
  toFun c := ⟨rawBigPhi c, rawBigPhi_smooth c⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    change ∑ᶠ n, (c₁ n + c₂ n) * lamBar n x =
      (∑ᶠ n, c₁ n * lamBar n x) + (∑ᶠ n, c₂ n * lamBar n x)
    simp_rw [add_mul]
    exact finsum_add_distrib (lamBar_finSupport c₁ x) (lamBar_finSupport c₂ x)
  map_smul' a c := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    change ∑ᶠ n, (a * c n) * lamBar n x = a * ∑ᶠ n, c n * lamBar n x
    simp_rw [mul_assoc, ← mul_finsum]

private lemma bigPhi_injective : Function.Injective bigPhi := by
  intro c₁ c₂ heq
  have h0 : bigPhi (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
  suffices hsub : ∀ r : ℕ, (c₁ - c₂) r = 0 by
    ext r; exact sub_eq_zero.mp (hsub r)
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hev : (rawBigPhi (c₁ - c₂)) (Submodule.mkQ _ (testF r)) = 0 :=
      LinearMap.congr_fun (congrArg Subtype.val h0) (Submodule.mkQ _ (testF r))
    change ∑ᶠ n : ℕ, (c₁ - c₂) n * lam n (testF r) = 0 at hev
    rw [finsum_eq_single _ r] at hev
    · exact (mul_eq_zero.mp hev).resolve_right (lam_testF_diag r)
    · intro n hnr
      rcases lt_or_gt_of_ne hnr with hlt | hgt
      · simp [ih n hlt]
      · simp [lam_testF_zero hgt]

private lemma vandermonde_linearIndependent :
    LinearIndependent ℂ (fun t : ℝ => (fun n : ℕ => (t : ℂ) ^ n)) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  let P : Polynomial ℂ := ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (j : ℂ))
  have heval_sum : ∑ j ∈ s, g j * Polynomial.eval (j : ℂ) P = 0 := by
    have hcoeff : ∀ n : ℕ, ∑ j ∈ s, g j * (j : ℂ) ^ n = 0 := fun n => by
      simpa using congrFun hsum n
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    have : (∑ j ∈ s, g j * (P.coeff n * (j : ℂ) ^ n)) =
        P.coeff n * ∑ j ∈ s, g j * (j : ℂ) ^ n := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hcoeff n, mul_zero]
  rw [Finset.sum_eq_single i] at heval_sum
  · have hPne : Polynomial.eval (i : ℂ) P ≠ 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact sub_ne_zero.mpr fun h => hij (Complex.ofReal_injective h)
    exact (mul_eq_zero.mp heval_sum).resolve_right hPne
  · intro j hjs hji
    have hmem : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hji, hjs⟩
    have h0 : Polynomial.eval (j : ℂ) P = 0 := by
      simp only [P, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    rw [h0, mul_zero]
  · intro hni; exact False.elim (hni hi)

private lemma aleph0_lt_rank_lhs : Cardinal.aleph0 < Module.rank ℂ (SmoothDual piJac) := by
  have hli : LinearIndependent ℂ (bigPhi ∘ fun t : ℝ => fun n : ℕ => (t : ℂ) ^ n) :=
    vandermonde_linearIndependent.map' bigPhi (LinearMap.ker_eq_bot.mpr bigPhi_injective)
  calc Cardinal.aleph0 < Cardinal.continuum := Cardinal.aleph0_lt_continuum
    _ = Cardinal.mk ℝ := Cardinal.mk_real.symm
    _ ≤ Module.rank ℂ (SmoothDual piJac) := hli.cardinal_le_rank

private theorem not_mainStmt : ¬ (type_of% @OMA.S_mo_255683.main) := by
  intro hmain
  have hiso := hmain F2 isNonArchimedeanLocalField_F2
    3 groupG groupU groupM
    groupG_isConnectedReductive
    groupU_closedSub
    groupU_isConnected
    groupU_isUnipotent
    charPsi
    charPsi_smoothNontrivial
    groupM_isConnectedCharStabilizer
    VSpace piRep
    piRep_isIrreducible
    piRep_isAdmissible
    piDual (mkContragredient_spec piRep)
    piJac
    (mkTwistedJacquet_spec piRep charPsi
      m_stab_charPsi)
    lhsRep (mkContragredient_spec piJac)
    rhsRep
    (mkTwistedJacquet_spec piDual
      (OMA.S_mo_255683.invChar charPsi) m_stab_invCharPsi)
  rcases hiso with ⟨e, _⟩
  have hlt : Module.rank ℂ (OMA.S_mo_255683.SmoothDual piJac) <
      Module.rank ℂ (OMA.S_mo_255683.SmoothDual piJac) :=
    calc Module.rank ℂ (OMA.S_mo_255683.SmoothDual piJac)
        = Module.rank ℂ (OMA.S_mo_255683.TwistedJacquet piDual
            (groupU.pts F2)
            (OMA.S_mo_255683.invChar charPsi)) := e.rank_eq
      _ ≤ Cardinal.aleph0 := rank_rhs_le_aleph0
      _ < Module.rank ℂ (OMA.S_mo_255683.SmoothDual piJac) :=
          aleph0_lt_rank_lhs
  exact lt_irrefl _ hlt

end Mo255683Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255683.main) :=
  Mo255683Proof.not_mainStmt
