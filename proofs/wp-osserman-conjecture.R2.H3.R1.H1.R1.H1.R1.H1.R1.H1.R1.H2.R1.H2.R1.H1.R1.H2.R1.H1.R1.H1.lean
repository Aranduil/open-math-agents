import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-
Common unit kernel vector or isometric point for the Ozeki-Takeuchi data of type (21, 10), for one pair (y, z) with
f = V(y,y) not zero. Let V+ (dimension 6) be the 1-eigenspace of M(y), V0 the kernel, w the adjoint of V(y, .).
* The cubic q_y vanishes on V+ + V0 and on V+ + V-. Thus w is conformal on V+ and V-, and w(J u) = w(M(z) u) for a complex
  structure J on V+. The vectors u + M(z) J u are multiples of M(w u) f.
* If the null form <x, M(w u)(u' - M(z) J u')> is zero, then u + M(z) J u is an isometric point.
* If not, the isotropy of the vectors M(a) x (x in V0) gives commuting families: a J-linear symmetric one and a J-antilinear
  skew one on C^3. The quadratic map E(u) in V0 of unit length is then constant, and its value is the common kernel vector.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1

open Module
open scoped RealInnerProductSpace

section alg
variable {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup X] [Module ℝ X]

theorem perp_ex {n : ℕ} (hW : n < finrank ℝ W) (e : Fin n → W) : ∃ u : W, ⟪u, u⟫ = 1 ∧ ∀ i, ⟪e i, u⟫ = 0 := by
  have h1 : finrank ℝ (Submodule.span ℝ (Set.range e)) ≤ n := by
    simpa [Set.finrank] using finrank_range_le_card (R := ℝ) (b := e)
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range e))
  have hpos : 0 < finrank ℝ ((Submodule.span ℝ (Set.range e))ᗮ : Submodule ℝ W) := by omega
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : ((Submodule.span ℝ (Set.range e))ᗮ : Submodule ℝ W))
  have hu0' : u ≠ 0 := fun h => hu0 (Subtype.ext h)
  have hn : ‖u‖ ≠ 0 := by simpa using hu0'
  refine ⟨‖u‖⁻¹ • u, ?_, fun i => ?_⟩
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; field_simp
  · rw [inner_smul_right, (Submodule.mem_orthogonal _ _).1 hu _ (Submodule.subset_span ⟨i, rfl⟩), mul_zero]

/-- An orthonormal basis adapted to J from three vectors, with the Parseval identity. -/
theorem parseval (hW : finrank ℝ W = 6) (J : W →ₗ[ℝ] W) (J2 : ∀ u, J (J u) = -u) (JJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (a b c : W) (aa : ⟪a, a⟫ = 1) (bb : ⟪b, b⟫ = 1) (cc : ⟪c, c⟫ = 1) (ab : ⟪a, b⟫ = 0) (ac : ⟪a, c⟫ = 0) (bc : ⟪b, c⟫ = 0)
    (ab' : ⟪a, J b⟫ = 0) (ac' : ⟪a, J c⟫ = 0) (bc' : ⟪b, J c⟫ = 0) (u v : W) :
    ⟪u, v⟫ = ⟪u, a⟫ * ⟪v, a⟫ + ⟪u, J a⟫ * ⟪v, J a⟫ + ⟪u, b⟫ * ⟪v, b⟫ + ⟪u, J b⟫ * ⟪v, J b⟫ +
      ⟪u, c⟫ * ⟪v, c⟫ + ⟪u, J c⟫ * ⟪v, J c⟫ := by
  have sk : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫ := by
    intro u v; rw [← JJ u (J v), J2, inner_neg_right, neg_neg]
  have sk0 : ∀ u, ⟪u, J u⟫ = 0 := by
    intro u; have := sk u u; rw [real_inner_comm] at this; linarith
  have tP : ∀ u v, ⟪u, J v⟫ = -⟪J u, v⟫ := fun u v => by rw [sk, neg_neg]
  have cm0 : ∀ {u v : W}, ⟪u, v⟫ = 0 → ⟪v, u⟫ = 0 := fun h => by rw [real_inner_comm]; exact h
  have q1 : ∀ {u v : W}, ⟪u, J v⟫ = 0 → ⟪J u, v⟫ = 0 := fun h => by rw [sk, h, neg_zero]
  have sk0' : ∀ u, ⟪J u, u⟫ = 0 := fun u => cm0 (sk0 u)
  have nn : ∀ {u : W}, ⟪u, u⟫ = 1 → ‖u‖ = 1 := fun h => by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have nJ : ∀ {u : W}, ⟪u, u⟫ = 1 → ‖J u‖ = 1 := fun h => nn (by rw [JJ, h])
  have o : Orthonormal ℝ ![a, J a, b, J b, c, J c] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      exacts [nn aa, nJ aa, nn bb, nJ bb, nn cc, nJ cc]
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, JJ, ab, ac, bc, ab', ac', bc', sk0, sk0', cm0 ab, cm0 ac, cm0 bc,
            cm0 ab', cm0 ac', cm0 bc', q1 ab', q1 ac', q1 bc', cm0 (q1 ab'), cm0 (q1 ac'), cm0 (q1 bc')])
  let B : Basis (Fin 6) ℝ W := basisOfOrthonormalOfCardEqFinrank o (by simp [hW])
  have hB : ⇑B = ![a, J a, b, J b, c, J c] := coe_basisOfOrthonormalOfCardEqFinrank o (by simp [hW])
  let B' := B.toOrthonormalBasis (by rw [hB]; exact o)
  have hB' : ⇑B' = ![a, J a, b, J b, c, J c] := by simp [B', hB]
  have := B'.sum_inner_mul_inner u v
  rw [hB'] at this
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
  rw [← this]
  simp only [real_inner_comm v]

set_option maxHeartbeats 1600000 in
/-- Commuting families D_x (symmetric, J-linear) and K_x (skew, J-antilinear): if some K_x is not zero, all D_x are scalar
on a fixed four-dimensional J-invariant space and on its complement. -/
theorem fam (hW : finrank ℝ W = 6) (J : W →ₗ[ℝ] W) (J2 : ∀ u, J (J u) = -u) (JJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (D K : X →ₗ[ℝ] W →ₗ[ℝ] W) (Ds : ∀ x u v, ⟪D x u, v⟫ = ⟪u, D x v⟫) (DJ : ∀ x u, D x (J u) = J (D x u))
    (Ks : ∀ x u v, ⟪K x u, v⟫ = -⟪u, K x v⟫) (KJ : ∀ x u, K x (J u) = -J (K x u))
    (cm : ∀ x u, D x (K x u) = K x (D x u)) (x0 : X) (h0 : K x0 ≠ 0) :
    ∃ e : W, ⟪e, e⟫ = 1 ∧ ∀ x, ∃ s t : ℝ, ∀ u, ⟪D x u, u⟫ =
      s * (⟪u, u⟫ - ⟪u, e⟫ ^ 2 - ⟪u, J e⟫ ^ 2) + t * (⟪u, e⟫ ^ 2 + ⟪u, J e⟫ ^ 2) := by
  have sk : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫ := by
    intro u v; rw [← JJ u (J v), J2, inner_neg_right, neg_neg]
  have sk0 : ∀ u, ⟪u, J u⟫ = 0 := by
    intro u; have := sk u u; rw [real_inner_comm] at this; linarith
  have k0 : ∀ x u, ⟪K x u, u⟫ = 0 := by
    intro x u; have := Ks x u u; have h2 := real_inner_comm u (K x u); linarith
  have k0' : ∀ x u, ⟪K x u, J u⟫ = 0 := by
    intro x u
    have h := Ks x u (J u)
    rw [KJ, inner_neg_right, neg_neg] at h
    have h2 := sk u (K x u)
    have h5 := real_inner_comm (J u) (K x u)
    linarith
  -- polarized commutation in weak form
  have pol : ∀ x x' u v, ⟪K x' u, D x v⟫ + ⟪K x u, D x' v⟫ + ⟪D x' u, K x v⟫ + ⟪D x u, K x' v⟫ = 0 := by
    intro x x' u v
    have q : ∀ x, ⟪K x u, D x v⟫ + ⟪D x u, K x v⟫ = 0 := by
      intro x
      rw [← Ds, cm, Ks]; ring
    have h := q (x + x')
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right] at h
    linarith [q x, q x']
  -- kernel vector
  obtain ⟨u1, hu1⟩ : ∃ u, K x0 u ≠ 0 := by
    by_contra h; exact h0 (LinearMap.ext fun u => by_contra fun hu => h ⟨u, hu⟩)
  obtain ⟨n, nn, hn⟩ : ∃ n : W, ⟪n, n⟫ = 1 ∧ K x0 n = 0 := by
    have key : ∃ n : W, n ≠ 0 ∧ K x0 n = 0 := by
      obtain ⟨μ, hμ⟩ : ∃ μ, μ = ‖K x0 u1‖ := ⟨_, rfl⟩
      have u1n : ‖u1‖ ≠ 0 := by rintro h; exact hu1 (by rw [norm_eq_zero.1 h, map_zero])
      have μ0 : μ ≠ 0 := by rw [hμ]; simpa using hu1
      have μ2 : ⟪K x0 u1, K x0 u1⟫ = μ * μ := by rw [real_inner_self_eq_norm_sq, hμ, sq]
      have uu : ⟪u1, u1⟫ = ‖u1‖ * ‖u1‖ := by rw [real_inner_self_eq_norm_sq, sq]
      obtain ⟨c, cc, hc⟩ := perp_ex (n := 4) (by omega) ![u1, J u1, K x0 u1, J (K x0 u1)]
      have c1 : ⟪u1, c⟫ = 0 := hc 0
      have c2 : ⟪J u1, c⟫ = 0 := hc 1
      have c3 : ⟪K x0 u1, c⟫ = 0 := hc 2
      have c4 : ⟪J (K x0 u1), c⟫ = 0 := hc 3
      have P := parseval hW J J2 JJ (‖u1‖⁻¹ • u1) (μ⁻¹ • K x0 u1) c
        (by rw [inner_smul_left, inner_smul_right, uu]; simp; field_simp)
        (by rw [inner_smul_left, inner_smul_right, μ2]; simp; field_simp) cc
        (by rw [inner_smul_left, inner_smul_right, real_inner_comm, k0]; simp)
        (by rw [inner_smul_left, c1]; simp) (by rw [inner_smul_left, c3]; simp)
        (by rw [map_smul, inner_smul_left, inner_smul_right, ← neg_neg ⟪u1, _⟫, ← sk, real_inner_comm, k0']; simp)
        (by rw [inner_smul_left, ← neg_neg ⟪u1, _⟫, ← sk, c2]; simp)
        (by rw [inner_smul_left, ← neg_neg ⟪K x0 u1, _⟫, ← sk, c4]; simp)
      refine ⟨c - (⟪K x0 c, K x0 u1⟫ / μ ^ 2) • u1 + (⟪K x0 c, J (K x0 u1)⟫ / μ ^ 2) • J u1, ?_, ?_⟩
      · intro h
        have := congrArg (fun w => ⟪w, c⟫) h
        simp only [inner_add_left, inner_sub_left, inner_smul_left, c1, c2, cc, inner_zero_left] at this
        simp at this
      · rw [← inner_self_eq_zero (𝕜 := ℝ)]
        obtain ⟨w, hw⟩ : ∃ w, w = K x0 (c - (⟪K x0 c, K x0 u1⟫ / μ ^ 2) • u1 + (⟪K x0 c, J (K x0 u1)⟫ / μ ^ 2) • J u1) := ⟨_, rfl⟩
        have w1 : ∀ v, ⟪w, v⟫ = ⟪K x0 c, v⟫ - (⟪K x0 c, K x0 u1⟫ / μ ^ 2) * ⟪K x0 u1, v⟫ -
            (⟪K x0 c, J (K x0 u1)⟫ / μ ^ 2) * ⟪J (K x0 u1), v⟫ := by
          intro v
          rw [hw]
          simp only [map_add, map_sub, map_smul, KJ, inner_add_left, inner_sub_left, inner_smul_left, inner_neg_left]
          simp; ring
        rw [← hw, P]
        have z1 : ⟪w, u1⟫ = 0 := by
          rw [w1, Ks, real_inner_comm, c3, k0, sk, ← neg_neg ⟪K x0 u1, J u1⟫, neg_neg, k0']; simp
        have z2 : ⟪w, J u1⟫ = 0 := by
          rw [w1, Ks, KJ, inner_neg_right, real_inner_comm, c4, k0', JJ, k0]; simp
        have z3 : ⟪w, K x0 u1⟫ = 0 := by
          rw [w1, μ2, sk, sk0]; field_simp; ring
        have z4 : ⟪w, J (K x0 u1)⟫ = 0 := by
          rw [w1, JJ, μ2, sk0]; field_simp; ring
        have z5 : ⟪w, c⟫ = 0 := by rw [w1, k0, c3, c4]; simp
        have z6 : ⟪w, J c⟫ = 0 := by
          rw [w1, k0', JJ, c3, ← neg_neg ⟪K x0 u1, J c⟫, ← sk, c4]; simp
        simp [inner_smul_right, z1, z2, z3, z4, z5, z6]
    obtain ⟨n, n0, h⟩ := key
    have hn : ‖n‖ ≠ 0 := by simpa using n0
    refine ⟨‖n‖⁻¹ • n, ?_, by rw [map_smul, h, smul_zero]⟩
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; field_simp
  have tP : ∀ a b, ⟪a, J b⟫ = -⟪J a, b⟫ := fun a b => by rw [sk, neg_neg]
  obtain ⟨a, aa, ha⟩ := perp_ex (n := 2) (by omega) ![n, J n]
  have na : ⟪n, a⟫ = 0 := ha 0
  have na' : ⟪J n, a⟫ = 0 := ha 1
  have an : ⟪a, n⟫ = 0 := by rw [real_inner_comm]; exact na
  have an' : ⟪a, J n⟫ = 0 := by rw [real_inner_comm]; exact na'
  have hnv : ∀ v, ⟪K x0 v, n⟫ = 0 := by intro v; rw [Ks, hn]; simp
  have hnv' : ∀ v, ⟪K x0 v, J n⟫ = 0 := by intro v; rw [Ks, KJ, hn]; simp
  have Ka : K x0 a ≠ 0 := by
    intro h
    obtain ⟨b, bb, hb⟩ := perp_ex (n := 4) (by omega) ![n, J n, a, J a]
    have b1 : ⟪n, b⟫ = 0 := hb 0
    have b2 : ⟪J n, b⟫ = 0 := hb 1
    have b3 : ⟪a, b⟫ = 0 := hb 2
    have b4 : ⟪J a, b⟫ = 0 := hb 3
    have P := parseval hW J J2 JJ a b n aa bb nn b3 an (by rw [real_inner_comm]; exact b1) (by rw [tP, b4, neg_zero]) an'
      (by rw [real_inner_comm]; exact b2)
    have hav : ∀ v, ⟪K x0 v, a⟫ = 0 := by intro v; rw [Ks, h]; simp
    have hav' : ∀ v, ⟪K x0 v, J a⟫ = 0 := by intro v; rw [Ks, KJ, h]; simp
    have Kb : K x0 b = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), P]
      simp [hav, hav', hnv, hnv', k0, k0']
    apply h0
    ext1 v
    show K x0 v = 0
    rw [← inner_self_eq_zero (𝕜 := ℝ), P]
    have hbv : ⟪K x0 v, b⟫ = 0 := by rw [Ks, Kb]; simp
    have hbv' : ⟪K x0 v, J b⟫ = 0 := by rw [Ks, KJ, Kb]; simp
    simp [hav, hav', hnv, hnv', hbv, hbv']
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ‖K x0 a‖ := ⟨_, rfl⟩
  have μ0 : μ ≠ 0 := by rw [hμ]; simpa using Ka
  have μ2 : ⟪K x0 a, K x0 a⟫ = μ * μ := by rw [real_inner_self_eq_norm_sq, hμ, sq]
  obtain ⟨b, hb⟩ : ∃ b, b = μ⁻¹ • K x0 a := ⟨_, rfl⟩
  have bb : ⟪b, b⟫ = 1 := by rw [hb, inner_smul_left, inner_smul_right, μ2]; simp; field_simp
  have ab : ⟪a, b⟫ = 0 := by rw [hb, inner_smul_right, real_inner_comm, k0]; simp
  have ab' : ⟪a, J b⟫ = 0 := by rw [tP, hb, inner_smul_right, real_inner_comm, k0']; simp
  have bn : ⟪b, n⟫ = 0 := by rw [hb, inner_smul_left, hnv]; simp
  have bn' : ⟪b, J n⟫ = 0 := by rw [hb, inner_smul_left, hnv']; simp
  have P := parseval hW J J2 JJ a b n aa bb nn ab an bn ab' an' bn'
  have κ1 : ⟪K x0 a, b⟫ = μ := by rw [hb, inner_smul_right, μ2]; field_simp
  have κ2 : ⟪K x0 a, J b⟫ = 0 := by rw [hb, map_smul, inner_smul_right, sk0]; simp
  have Dsw : ∀ x u v, ⟪D x u, v⟫ = ⟪D x v, u⟫ := fun x u v => by rw [Ds, real_inner_comm]
  have Dsw' : ∀ x u v, ⟪D x u, J v⟫ = -⟪D x v, J u⟫ := fun x u v => by rw [Dsw, DJ, sk]
  have D0 : ∀ x u, ⟪D x u, J u⟫ = 0 := fun x u => by linarith [Dsw' x u u]
  have Ksw : ∀ x u v, ⟪K x u, v⟫ = -⟪K x v, u⟫ := fun x u v => by rw [Ks, real_inner_comm]
  have Ksw' : ∀ x u v, ⟪K x u, J v⟫ = -⟪K x v, J u⟫ := fun x u v => by rw [Ksw, KJ, inner_neg_left, sk]; ring
  have PD : ∀ x x' u v, (⟪K x' u, a⟫ * ⟪D x v, a⟫ + ⟪K x' u, J a⟫ * ⟪D x v, J a⟫ + ⟪K x' u, b⟫ * ⟪D x v, b⟫ + ⟪K x' u, J b⟫ * ⟪D x v, J b⟫ + ⟪K x' u, n⟫ * ⟪D x v, n⟫ + ⟪K x' u, J n⟫ * ⟪D x v, J n⟫) + (⟪K x u, a⟫ * ⟪D x' v, a⟫ + ⟪K x u, J a⟫ * ⟪D x' v, J a⟫ + ⟪K x u, b⟫ * ⟪D x' v, b⟫ + ⟪K x u, J b⟫ * ⟪D x' v, J b⟫ + ⟪K x u, n⟫ * ⟪D x' v, n⟫ + ⟪K x u, J n⟫ * ⟪D x' v, J n⟫) +
      (⟪D x' u, a⟫ * ⟪K x v, a⟫ + ⟪D x' u, J a⟫ * ⟪K x v, J a⟫ + ⟪D x' u, b⟫ * ⟪K x v, b⟫ + ⟪D x' u, J b⟫ * ⟪K x v, J b⟫ + ⟪D x' u, n⟫ * ⟪K x v, n⟫ + ⟪D x' u, J n⟫ * ⟪K x v, J n⟫) + (⟪D x u, a⟫ * ⟪K x' v, a⟫ + ⟪D x u, J a⟫ * ⟪K x' v, J a⟫ + ⟪D x u, b⟫ * ⟪K x' v, b⟫ + ⟪D x u, J b⟫ * ⟪K x' v, J b⟫ + ⟪D x u, n⟫ * ⟪K x' v, n⟫ + ⟪D x u, J n⟫ * ⟪K x' v, J n⟫) = 0 := by
    intro x x' u v; rw [← P, ← P, ← P, ← P]; exact pol x x' u v
  have PJ : ∀ x x' u v, (⟪K x' u, a⟫ * ⟪J (D x v), a⟫ + ⟪K x' u, J a⟫ * ⟪J (D x v), J a⟫ + ⟪K x' u, b⟫ * ⟪J (D x v), b⟫ + ⟪K x' u, J b⟫ * ⟪J (D x v), J b⟫ + ⟪K x' u, n⟫ * ⟪J (D x v), n⟫ + ⟪K x' u, J n⟫ * ⟪J (D x v), J n⟫) + (⟪K x u, a⟫ * ⟪J (D x' v), a⟫ + ⟪K x u, J a⟫ * ⟪J (D x' v), J a⟫ + ⟪K x u, b⟫ * ⟪J (D x' v), b⟫ + ⟪K x u, J b⟫ * ⟪J (D x' v), J b⟫ + ⟪K x u, n⟫ * ⟪J (D x' v), n⟫ + ⟪K x u, J n⟫ * ⟪J (D x' v), J n⟫) -
      (⟪D x' u, a⟫ * ⟪J (K x v), a⟫ + ⟪D x' u, J a⟫ * ⟪J (K x v), J a⟫ + ⟪D x' u, b⟫ * ⟪J (K x v), b⟫ + ⟪D x' u, J b⟫ * ⟪J (K x v), J b⟫ + ⟪D x' u, n⟫ * ⟪J (K x v), n⟫ + ⟪D x' u, J n⟫ * ⟪J (K x v), J n⟫) - (⟪D x u, a⟫ * ⟪J (K x' v), a⟫ + ⟪D x u, J a⟫ * ⟪J (K x' v), J a⟫ + ⟪D x u, b⟫ * ⟪J (K x' v), b⟫ + ⟪D x u, J b⟫ * ⟪J (K x' v), J b⟫ + ⟪D x u, n⟫ * ⟪J (K x' v), n⟫ + ⟪D x u, J n⟫ * ⟪J (K x' v), J n⟫) = 0 := by
    intro x x' u v
    rw [← P, ← P, ← P, ← P]
    have := pol x x' u (J v)
    simp only [DJ, KJ, inner_neg_right] at this
    linarith
  have s1 : ∀ x, ⟪D x b, a⟫ = ⟪D x a, b⟫ := fun x => Dsw _ _ _
  have s2 : ∀ x, ⟪D x n, a⟫ = ⟪D x a, n⟫ := fun x => Dsw _ _ _
  have s3 : ∀ x, ⟪D x n, b⟫ = ⟪D x b, n⟫ := fun x => Dsw _ _ _
  have s1' : ∀ x, ⟪D x b, J a⟫ = -⟪D x a, J b⟫ := fun x => Dsw' _ _ _
  have s2' : ∀ x, ⟪D x n, J a⟫ = -⟪D x a, J n⟫ := fun x => Dsw' _ _ _
  have s3' : ∀ x, ⟪D x n, J b⟫ = -⟪D x b, J n⟫ := fun x => Dsw' _ _ _
  have t1 : ∀ x, ⟪K x b, a⟫ = -⟪K x a, b⟫ := fun x => Ksw _ _ _
  have t2 : ∀ x, ⟪K x n, a⟫ = -⟪K x a, n⟫ := fun x => Ksw _ _ _
  have t3 : ∀ x, ⟪K x n, b⟫ = -⟪K x b, n⟫ := fun x => Ksw _ _ _
  have t1' : ∀ x, ⟪K x b, J a⟫ = -⟪K x a, J b⟫ := fun x => Ksw' _ _ _
  have t2' : ∀ x, ⟪K x n, J a⟫ = -⟪K x a, J n⟫ := fun x => Ksw' _ _ _
  have t3' : ∀ x, ⟪K x n, J b⟫ = -⟪K x b, J n⟫ := fun x => Ksw' _ _ _
  refine ⟨n, nn, fun x => ?_⟩
  have x1 := PD x0 x a a
  have x2 := PD x0 x a b
  have x3 := PD x0 x a n
  have x4 := PD x0 x b b
  have x5 := PD x0 x b n
  have x6 := PD x0 x n n
  have x7 := PJ x0 x a a
  have x8 := PJ x0 x a b
  have x9 := PJ x0 x a n
  have x10 := PJ x0 x b b
  have x11 := PJ x0 x b n
  have x12 := PJ x0 x n n
  have y1 := PD x x a a
  have y2 := PD x x a b
  have y3 := PD x x b b
  have y7 := PJ x x a a
  have y8 := PJ x x a b
  have y9 := PJ x x b b
  have z1 := PD x0 x0 a a
  have z2 := PD x0 x0 a b
  have z3 := PD x0 x0 a n
  have z4 := PD x0 x0 b b
  have z5 := PD x0 x0 b n
  have z7 := PJ x0 x0 a a
  have z8 := PJ x0 x0 a b
  have z9 := PJ x0 x0 a n
  have z10 := PJ x0 x0 b b
  have z11 := PJ x0 x0 b n
  simp only [JJ, sk (D _ _), sk (K _ _)] at x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y1 y2 y3 y7 y8 y9 z1 z2 z3 z4 z5 z7 z8 z9 z10 z11
  simp only [s1, s2, s3, s1', s2', s3', t1, t2, t3, t1', t2', t3', κ1, κ2, hnv, hnv', D0, k0, k0', J2, inner_neg_right,
    neg_neg, neg_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y1 y2 y3 y7 y8 y9 z1 z2 z3 z4 z5 z7 z8 z9 z10 z11
  have w1 : ⟪D x0 a, b⟫ = 0 := by have : μ * ⟪D x0 a, b⟫ = 0 := by linarith only [z1]
                                  exact (mul_eq_zero.1 this).resolve_left μ0
  have w2 : ⟪D x0 a, J b⟫ = 0 := by have : μ * ⟪D x0 a, J b⟫ = 0 := by linarith only [z7]
                                    exact (mul_eq_zero.1 this).resolve_left μ0
  have w3 : ⟪D x0 b, b⟫ = ⟪D x0 a, a⟫ := by
    have : μ * (⟪D x0 b, b⟫ - ⟪D x0 a, a⟫) = 0 := by linarith only [z2]
    linarith only [(mul_eq_zero.1 this).resolve_left μ0]
  have w4 : ⟪D x0 b, n⟫ = 0 := by have : μ * ⟪D x0 b, n⟫ = 0 := by linarith only [z3]
                                  exact (mul_eq_zero.1 this).resolve_left μ0
  have w5 : ⟪D x0 b, J n⟫ = 0 := by have : μ * ⟪D x0 b, J n⟫ = 0 := by linarith only [z9]
                                    exact (mul_eq_zero.1 this).resolve_left μ0
  have w6 : ⟪D x0 a, n⟫ = 0 := by have : μ * ⟪D x0 a, n⟫ = 0 := by linarith only [z5]
                                  exact (mul_eq_zero.1 this).resolve_left μ0
  have w7 : ⟪D x0 a, J n⟫ = 0 := by have : μ * ⟪D x0 a, J n⟫ = 0 := by linarith only [z11]
                                    exact (mul_eq_zero.1 this).resolve_left μ0
  simp only [w1, w2, w3, w4, w5, w6, w7, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] at x1 x2 x3 x5 x7 x9 x11
  have v1 : ⟪D x a, b⟫ = 0 := by have : μ * ⟪D x a, b⟫ = 0 := by linarith only [x1]
                                 exact (mul_eq_zero.1 this).resolve_left μ0
  have v2 : ⟪D x a, J b⟫ = 0 := by have : μ * ⟪D x a, J b⟫ = 0 := by linarith only [x7]
                                   exact (mul_eq_zero.1 this).resolve_left μ0
  have v3 : ⟪D x b, b⟫ = ⟪D x a, a⟫ := by
    have : μ * (⟪D x b, b⟫ - ⟪D x a, a⟫) = 0 := by linarith only [x2]
    linarith only [(mul_eq_zero.1 this).resolve_left μ0]
  simp only [v1, v2, v3, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] at y1 y2 y3 y7 y8 y9
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪D x0 n, n⟫ - ⟪D x0 a, a⟫ := ⟨_, rfl⟩
  have r1 : c * ⟪K x a, n⟫ = -μ * ⟪D x b, n⟫ := by rw [hc]; linarith only [x3]
  have r2 : c * ⟪K x a, J n⟫ = -μ * ⟪D x b, J n⟫ := by rw [hc]; linarith only [x9]
  have r3 : c * ⟪K x b, n⟫ = μ * ⟪D x a, n⟫ := by rw [hc]; linarith only [x5]
  have r4 : c * ⟪K x b, J n⟫ = μ * ⟪D x a, J n⟫ := by rw [hc]; linarith only [x11]
  have j1 : ⟪D x b, n⟫ * ⟪D x a, n⟫ + ⟪D x b, J n⟫ * ⟪D x a, J n⟫ = 0 := by
    have : μ * (⟪D x b, n⟫ * ⟪D x a, n⟫ + ⟪D x b, J n⟫ * ⟪D x a, J n⟫) = 0 := by
      linear_combination (-c / 4) * y1 + ⟪D x a, n⟫ * r1 + ⟪D x a, J n⟫ * r2
    exact (mul_eq_zero.1 this).resolve_left μ0
  have j2 : ⟪D x b, J n⟫ * ⟪D x a, n⟫ - ⟪D x b, n⟫ * ⟪D x a, J n⟫ = 0 := by
    have : μ * (⟪D x b, J n⟫ * ⟪D x a, n⟫ - ⟪D x b, n⟫ * ⟪D x a, J n⟫) = 0 := by
      linear_combination (-c / 4) * y7 + ⟪D x a, n⟫ * r2 - ⟪D x a, J n⟫ * r1
    exact (mul_eq_zero.1 this).resolve_left μ0
  have j3 : ⟪D x a, n⟫ ^ 2 + ⟪D x a, J n⟫ ^ 2 - ⟪D x b, n⟫ ^ 2 - ⟪D x b, J n⟫ ^ 2 = 0 := by
    have : μ * (⟪D x a, n⟫ ^ 2 + ⟪D x a, J n⟫ ^ 2 - ⟪D x b, n⟫ ^ 2 - ⟪D x b, J n⟫ ^ 2) = 0 := by
      linear_combination (c / 2) * y2 - ⟪D x b, n⟫ * r1 - ⟪D x b, J n⟫ * r2 - ⟪D x a, n⟫ * r3 - ⟪D x a, J n⟫ * r4
    exact (mul_eq_zero.1 this).resolve_left μ0
  have j4 : ⟪D x a, n⟫ ^ 2 + ⟪D x a, J n⟫ ^ 2 = 0 := by
    have : (⟪D x a, n⟫ ^ 2 + ⟪D x a, J n⟫ ^ 2) ^ 2 = 0 := by
      linear_combination (⟪D x a, n⟫ ^ 2 + ⟪D x a, J n⟫ ^ 2) * j3 +
        (⟪D x b, n⟫ * ⟪D x a, n⟫ + ⟪D x b, J n⟫ * ⟪D x a, J n⟫) * j1 +
        (⟪D x b, J n⟫ * ⟪D x a, n⟫ - ⟪D x b, n⟫ * ⟪D x a, J n⟫) * j2
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have g1 : ⟪D x a, n⟫ = 0 := by nlinarith only [j4, sq_nonneg ⟪D x a, n⟫, sq_nonneg ⟪D x a, J n⟫]
  have g2 : ⟪D x a, J n⟫ = 0 := by nlinarith only [j4, sq_nonneg ⟪D x a, n⟫, sq_nonneg ⟪D x a, J n⟫]
  have g3 : ⟪D x b, n⟫ = 0 := by nlinarith only [j4, j3, sq_nonneg ⟪D x b, n⟫, sq_nonneg ⟪D x b, J n⟫]
  have g4 : ⟪D x b, J n⟫ = 0 := by nlinarith only [j4, j3, sq_nonneg ⟪D x b, n⟫, sq_nonneg ⟪D x b, J n⟫]
  refine ⟨⟪D x a, a⟫, ⟪D x n, n⟫, fun u => ?_⟩
  have f1 : ∀ u, ⟪D x u, a⟫ = ⟪D x a, a⟫ * ⟪u, a⟫ := by
    intro u; rw [Dsw, P, D0, v1, v2, g1, g2]; ring
  have f2 : ∀ u, ⟪D x u, b⟫ = ⟪D x a, a⟫ * ⟪u, b⟫ := by
    intro u; rw [Dsw, P, D0, s1, s1', v1, v2, g3, g4, v3]; ring
  have f3 : ∀ u, ⟪D x u, n⟫ = ⟪D x n, n⟫ * ⟪u, n⟫ := by
    intro u; rw [Dsw, P, D0, s2, s2', s3, s3', g1, g2, g3, g4]; ring
  have f4 : ∀ u v t, (∀ u, ⟪D x u, v⟫ = t * ⟪u, v⟫) → ⟪D x u, J v⟫ = t * ⟪u, J v⟫ := by
    intro u v t h
    rw [tP, ← DJ, h, tP]; ring
  rw [P (D x u) u, P u u, f4 u a _ f1, f4 u b _ f2, f4 u n _ f3, f1, f2, f3]
  ring
end alg

section comb
variable {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup X] [Module ℝ X]

/-- The isotropy relations for a pair of operator families give the hypotheses of `fam`. -/
theorem comb (hW : finrank ℝ W = 6) (J : W →ₗ[ℝ] W) (J2 : ∀ u, J (J u) = -u) (JJ : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫)
    (α β : X →ₗ[ℝ] W →ₗ[ℝ] W) (l : X →ₗ[ℝ] ℝ) (h1 : ∀ x u, ⟪α x u, u⟫ = l x / 2 * ⟪u, u⟫)
    (h2 : ∀ x u, ⟪α x u, u⟫ = ⟪β x u, J u⟫) (h3 : ∀ x u, ⟪α x u, J u⟫ + ⟪β x u, u⟫ = 0)
    (h4 : ∀ x u, ⟪α x u, α x u⟫ = ⟪β x u, β x u⟫) (h5 : ∀ x u, ⟪α x u, β x u⟫ = 0) :
    (∀ x u v, ⟪α x u, v⟫ = ⟪β x u, J v⟫) ∨ ∃ e : W, ⟪e, e⟫ = 1 ∧ ∀ x, ∃ s t : ℝ, ∀ u, ⟪β x u, u⟫ =
      s * (⟪u, u⟫ - ⟪u, e⟫ ^ 2 - ⟪u, J e⟫ ^ 2) + t * (⟪u, e⟫ ^ 2 + ⟪u, J e⟫ ^ 2) := by
  have sk : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫ := by
    intro u v; rw [← JJ u (J v), J2, inner_neg_right, neg_neg]
  have sk0 : ∀ u, ⟪u, J u⟫ = 0 := by
    intro u; have := sk u u; rw [real_inner_comm] at this; linarith
  have tP : ∀ u v, ⟪u, J v⟫ = -⟪J u, v⟫ := fun u v => by rw [sk, neg_neg]
  let K : X →ₗ[ℝ] W →ₗ[ℝ] W := LinearMap.mk₂ ℝ (fun x u => α x u + J (β x u))
    (fun a b c => by simp only [map_add, LinearMap.add_apply]; abel)
    (fun a b c => by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun a b c => by simp only [map_add]; abel)
    (fun a b c => by simp only [map_smul, smul_add])
  let D : X →ₗ[ℝ] W →ₗ[ℝ] W := LinearMap.mk₂ ℝ (fun x u => (1 / 2 : ℝ) • (J (α x u) + α x (J u) - l x • J u))
    (fun a b c => by simp only [map_add, LinearMap.add_apply]; module)
    (fun a b c => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; module)
    (fun a b c => by simp only [map_add]; module)
    (fun a b c => by simp only [map_smul]; module)
  have Kd : ∀ x u, K x u = α x u + J (β x u) := fun _ _ => rfl
  have Dd : ∀ x u, D x u = (1 / 2 : ℝ) • (J (α x u) + α x (J u) - l x • J u) := fun _ _ => rfl
  have βd : ∀ x u, β x u = J (α x u) - J (K x u) := by
    intro x u; rw [Kd, map_add, J2]; abel
  have k0 : ∀ x u, ⟪K x u, u⟫ = 0 := by
    intro x u; rw [Kd, inner_add_left, h2, sk]; ring
  have k0' : ∀ x u, ⟪K x u, J u⟫ = 0 := by
    intro x u; rw [Kd, inner_add_left, JJ]; exact h3 x u
  have Ks : ∀ x u v, ⟪K x u, v⟫ = -⟪u, K x v⟫ := by
    intro x u v
    have := k0 x (u + v)
    simp only [map_add, inner_add_left, inner_add_right, k0] at this
    have c := real_inner_comm u (K x v); linarith
  have KJ : ∀ x u, K x (J u) = -J (K x u) := by
    intro x u
    refine ext_inner_right ℝ fun v => ?_
    have := k0' x (u + v)
    simp only [map_add, inner_add_left, inner_add_right, k0'] at this
    have e1 : ⟪K x (J u), v⟫ = -⟪K x v, J u⟫ := by rw [Ks, real_inner_comm]
    rw [e1, inner_neg_left, sk]; linarith
  have αs : ∀ x u v, ⟪α x u, v⟫ = l x * ⟪u, v⟫ - ⟪u, α x v⟫ := by
    intro x u v
    have := h1 x (u + v)
    simp only [map_add, inner_add_left, inner_add_right, h1] at this
    have e1 := real_inner_comm u (α x v)
    have e2 := real_inner_comm u v
    rw [e2] at this
    linarith
  have i1 : ∀ x u, ⟪K x u, K x u⟫ = 2 * ⟪α x u, K x u⟫ := by
    intro x u
    have := h4 x u
    rw [βd, ← map_sub, JJ] at this
    simp only [inner_sub_left, inner_sub_right] at this
    linarith [real_inner_comm (α x u) (K x u)]
  have i2 : ∀ x u, ⟪α x u, J (K x u)⟫ = 0 := by
    intro x u
    have := h5 x u
    rw [βd, inner_sub_right, sk0] at this; linarith
  have KK : ∀ x u, K x (K x u) = α x (K x u) + K x (α x u) - l x • K x u := by
    intro x u
    refine ext_inner_right ℝ fun v => ?_
    have := i1 x (u + v)
    simp only [map_add, inner_add_left, inner_add_right, i1] at this
    have e0 := real_inner_comm (K x u) (K x v)
    have e1 := αs x v (K x u)
    have e2 := Ks x (K x u) v
    have e3 := Ks x (α x u) v
    have e4 := real_inner_comm v (K x u)
    have e5 := real_inner_comm v (α x (K x u))
    simp only [inner_sub_left, inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    rw [← e4, ← e5] at e1
    linarith
  have AJ : ∀ x u, α x (J (K x u)) = l x • J (K x u) - J (K x (α x u)) := by
    intro x u
    refine ext_inner_right ℝ fun v => ?_
    have := i2 x (u + v)
    simp only [map_add, inner_add_left, inner_add_right, i2] at this
    have e1 := αs x v (J (K x u))
    have e2 := Ks x (J (α x u)) v
    have e3 := sk (α x u) (K x v)
    have e4 := real_inner_comm v (J (K x u))
    have e5 := real_inner_comm v (α x (J (K x u)))
    rw [KJ, inner_neg_left] at e2
    simp only [inner_sub_left, inner_smul_left]
    simp only [conj_trivial]
    rw [← e4, ← e5] at e1
    linarith
  have DJ : ∀ x u, D x (J u) = J (D x u) := by
    intro x u; simp only [Dd, map_smul, map_add, map_sub, J2, map_neg]; module
  have Dq : ∀ x u, ⟪D x u, u⟫ = ⟪β x u, u⟫ := by
    intro x u
    have e1 := αs x (J u) u
    have e2 := sk (α x u) u
    have e3 := real_inner_comm (α x u) (J u)
    have e4 : ⟪J u, u⟫ = 0 := by rw [sk, sk0, neg_zero]
    rw [βd, ← map_sub, sk, inner_sub_left, k0', Dd, inner_smul_left, inner_sub_left, inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    rw [e4] at e1 ⊢
    linarith
  have Ds : ∀ x u v, ⟪D x u, v⟫ = ⟪u, D x v⟫ := by
    intro x u v
    have e1 := αs x u (J v)
    have e2 := αs x (J u) v
    have e3 := sk (α x u) v
    have e4 := sk u (α x v)
    have e5 := sk u v
    simp only [Dd, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
    simp only [conj_trivial]
    linear_combination (1/2) * e3 + (1/2) * e2 - (1/2) * e1 - (1/2) * e4 
  have cm : ∀ x u, D x (K x u) = K x (D x u) := by
    intro x u
    have e1 : α x (K x u) = K x (K x u) - K x (α x u) + l x • K x u := by rw [KK]; abel
    have e2 : K x (α x (J u)) = K x (K x (J u)) - α x (K x (J u)) + l x • K x (J u) := by rw [KK]; abel
    simp only [Dd, map_smul, map_add, map_sub]
    rw [e1, e2, AJ]
    simp only [KJ, map_neg, AJ, map_add, map_sub, map_smul]
    module
  by_cases h : ∀ x, K x = 0
  · left
    intro x u v
    have := congrArg (fun T : W →ₗ[ℝ] W => ⟪T u, v⟫) (h x)
    simp only [Kd, inner_add_left, LinearMap.zero_apply, inner_zero_left, sk] at this
    linarith
  · right
    push Not at h
    obtain ⟨x0, h0⟩ := h
    obtain ⟨e, ee, he⟩ := fam hW J J2 JJ D K Ds DJ Ks KJ cm x0 h0
    refine ⟨e, ee, fun x => ?_⟩
    obtain ⟨s, t, h⟩ := he x
    exact ⟨s, t, fun u => by rw [← Dq, h]⟩
end comb

section geo
variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Shape operators M a, the moment map R, the vectors v b = V(y, b) for the fixed normal y, and their adjoint w. -/
structure Dat (M : U →ₗ[ℝ] V →ₗ[ℝ] V) (R : V →ₗ[ℝ] V →ₗ[ℝ] U) (v : U →ₗ[ℝ] V) (w : V →ₗ[ℝ] U) (y z : U) : Prop where
  hs : ∀ a x x', ⟪M a x, x'⟫ = ⟪x, M a x'⟫
  hc : ∀ a x, M a (M a (M a x)) = ⟪a, a⟫ • M a x
  hv : ∀ a, M a (v a) = 0
  hR : ∀ x x' a, ⟪R x x', a⟫ = ⟪M a x, x'⟫
  hw : ∀ x a, ⟪w x, a⟫ = ⟪x, v a⟫
  yy : ⟪y, y⟫ = 1
  zz : ⟪z, z⟫ = 1
  yz : ⟪y, z⟫ = 0
  ac : ∀ x, M y (M z x) = -M z (M y x)
  sq : ∀ x, M z (M z x) = M y (M y x)
  o1 : ∀ x, ⟪M y x, v (R x x) + (2 : ℝ) • M (w x) x⟫ = 0
  o2 : ∀ x, ⟪M y (M y x), v (R x x) + (2 : ℝ) • M (w x) x⟫ = 2 * ⟪M (w x) x, x⟫
  o3 : ∀ x, ⟪y, R x x⟫ ^ 2 + ⟪v (R x x) + (2 : ℝ) • M (w x) x, v (R x x) + (2 : ℝ) • M (w x) x⟫ + 3 * ⟪R x x, R x x⟫ -
    4 * ⟪M (R x x) x, M y (M y x)⟫ - 4 * ⟪x, x⟫ * ⟪M y x, M y x⟫ + 4 * ⟪R x (M y x), R x (M y x)⟫ = 0

variable {M : U →ₗ[ℝ] V →ₗ[ℝ] V} {R : V →ₗ[ℝ] V →ₗ[ℝ] U} {v : U →ₗ[ℝ] V} {w : V →ₗ[ℝ] U} {y z : U}

theorem Dat.neg (d : Dat M R v w y z) : Dat M R (-v) (-w) (-y) z where
  hs := d.hs
  hc := d.hc
  hv := fun a => by simp [d.hv]
  hR := d.hR
  hw := fun x a => by simp [d.hw]
  yy := by simpa using d.yy
  zz := d.zz
  yz := by simp [d.yz]
  ac := fun x => by simp [d.ac]
  sq := fun x => by simp [d.sq]
  o1 := fun x => by
    have := d.o1 x
    simp only [map_neg, LinearMap.neg_apply, inner_neg_left, inner_neg_right, inner_add_right, smul_neg] at this ⊢; linarith
  o2 := fun x => by
    have := d.o2 x
    simp only [map_neg, LinearMap.neg_apply, inner_neg_left, inner_neg_right, inner_add_right, smul_neg, neg_neg] at this ⊢; linarith
  o3 := fun x => by
    have := d.o3 x
    simp only [map_neg, LinearMap.neg_apply, inner_neg_left, inner_neg_right, inner_add_right, inner_add_left, smul_neg, neg_neg,
      neg_sq] at this ⊢; linarith

theorem Dat.pol (d : Dat M R v w y z) (a b : U) (x : V) :
    M a (M a (M b x)) + M a (M b (M a x)) + M b (M a (M a x)) = (2 * ⟪a, b⟫) • M a x + ⟪a, a⟫ • M b x := by
  have h1 := d.hc (a + b) x
  have h2 := d.hc (a - b) x
  have h3 := d.hc b x
  have c := real_inner_comm a b
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, c] at h1 h2
  linear_combination (norm := module) (1 / 2 : ℝ) • h1 - (1 / 2 : ℝ) • h2 - h3

theorem Dat.z0 (d : Dat M R v w y z) {x : V} (h : M y x = 0) : M z x = 0 := by
  have := d.hc z x
  rw [d.zz, one_smul, d.sq x, h, map_zero, map_zero] at this; exact this.symm

theorem Dat.y0 (d : Dat M R v w y z) {x : V} (h : M z x = 0) : M y x = 0 := by
  have := d.hc y x
  rw [d.yy, one_smul, ← d.sq x, h, map_zero, map_zero] at this; exact this.symm

theorem Dat.zz' (d : Dat M R v w y z) {u : V} (h : M y u = u) : M z (M z u) = u := by rw [d.sq, h, h]

theorem Dat.yzu (d : Dat M R v w y z) {u : V} (h : M y u = u) : M y (M z u) = -M z u := by rw [d.ac, h]

theorem Dat.pp (d : Dat M R v w y z) {u u' : V} (h : M y u = u) (h' : M y u' = u') (a : U) : ⟪M a u, u'⟫ = ⟪a, y⟫ * ⟪u, u'⟫ := by
  have := congrArg (fun t => ⟪t, u'⟫) (d.pol y a u)
  simp only [inner_add_left, inner_smul_left, d.hs y, h, h', d.yy, conj_trivial, real_inner_comm a y] at this
  linarith [real_inner_comm a y]

theorem Dat.mm (d : Dat M R v w y z) {u u' : V} (h : M y u = -u) (h' : M y u' = -u') (a : U) : ⟪M a u, u'⟫ = -⟪a, y⟫ * ⟪u, u'⟫ := by
  have := d.neg.pp (u := u) (u' := u') (by simp [h]) (by simp [h']) a
  rw [this, inner_neg_right]

theorem Dat.oo (d : Dat M R v w y z) {x x' : V} (h : M y x = 0) (h' : M y x' = 0) (a : U) : ⟪M a x, x'⟫ = 0 := by
  have := congrArg (fun t => ⟪t, x'⟫) (d.pol y a x)
  simp only [inner_add_left, inner_smul_left, d.hs y, h, h', d.yy, conj_trivial, map_zero, inner_zero_right, inner_zero_left] at this
  linarith

theorem Dat.zsk (d : Dat M R v w y z) {u u' : V} (h : M y u = u) (h' : M y u' = u') (a : U) :
    ⟪M a u, M z u'⟫ + ⟪M a (M z u), u'⟫ = 2 * ⟪a, z⟫ * ⟪u, u'⟫ := by
  have := congrArg (fun t => ⟪t, M z u'⟫) (d.pol z a u)
  simp only [inner_add_left, inner_smul_left, d.hs z, d.zz' h, d.zz' h', d.zz, conj_trivial] at this
  rw [real_inner_comm a z] at this
  linarith

theorem Dat.f0 (d : Dat M R v w y z) : M y (v y) = 0 := d.hv y
theorem Dat.h0 (d : Dat M R v w y z) : M y (v z) = 0 := d.y0 (d.hv z)

theorem Dat.mv (d : Dat M R v w y z) (a b : U) : M a (v b) = -M b (v a) := by
  have := d.hv (a + b)
  simp only [map_add, LinearMap.add_apply, d.hv] at this
  rw [zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_right this

theorem Dat.wp (d : Dat M R v w y z) {u : V} (h : M y u = u) (a : U) : ⟪w u, a⟫ = -⟪M a u, v y⟫ := by
  rw [d.hw, d.hs, d.mv, inner_neg_right, neg_neg, ← d.hs, h]

theorem Dat.wm (d : Dat M R v w y z) {t : V} (h : M y t = -t) (a : U) : ⟪w t, a⟫ = ⟪M a t, v y⟫ := by
  have := d.neg.wp (u := t) (by simp [h]) a
  simpa using this

theorem Dat.wpy (d : Dat M R v w y z) {u : V} (h : M y u = u) : ⟪w u, y⟫ = 0 := by
  rw [d.wp h, d.hs, d.hv]; simp
theorem Dat.wmy (d : Dat M R v w y z) {u : V} (h : M y u = -u) : ⟪w u, y⟫ = 0 := by
  rw [d.wm h, d.hs, d.hv]; simp
theorem Dat.wpz (d : Dat M R v w y z) {u : V} (h : M y u = u) : ⟪w u, z⟫ = 0 := by
  rw [d.wp h, d.hs, d.z0 d.f0]; simp
theorem Dat.wmz (d : Dat M R v w y z) {u : V} (h : M y u = -u) : ⟪w u, z⟫ = 0 := by
  rw [d.wm h, d.hs, d.z0 d.f0]; simp

theorem Dat.po (d : Dat M R v w y z) {u x : V} (h : M y u = u) (h' : M y x = 0) : ⟪u, x⟫ = 0 := by
  rw [← h, d.hs, h', inner_zero_right]
theorem Dat.mo (d : Dat M R v w y z) {u x : V} (h : M y u = -u) (h' : M y x = 0) : ⟪u, x⟫ = 0 := by
  have := d.neg.po (u := u) (x := x) (by simp [h]) (by simp [h']); exact this
theorem Dat.pm (d : Dat M R v w y z) {u x : V} (h : M y u = u) (h' : M y x = -x) : ⟪u, x⟫ = 0 := by
  have := d.hs y u x; rw [h, h', inner_neg_right] at this; linarith

/-- The cubic form q vanishes on V+ + V0 and on V+ + V-. -/
theorem Dat.q0 (d : Dat M R v w y z) {x : V} (h : M y (M y x) = M y x ∨ M y (M y x) = x) : ⟪M (w x) x, x⟫ = 0 := by
  have h1 := d.o1 x
  have h2 := d.o2 x
  rcases h with h | h
  · rw [h, h1] at h2; linarith
  · rw [h, inner_add_right, inner_smul_right, ← d.hw, real_inner_comm, d.hR, real_inner_comm x] at h2
    linarith [real_inner_comm x (M (w x) x)]

/-- extensionality through the three eigenspaces -/
theorem Dat.ext (d : Dat M R v w y z) {p q : V} (h1 : ∀ u, M y u = u → ⟪p, u⟫ = ⟪q, u⟫) (h2 : ∀ u, M y u = -u → ⟪p, u⟫ = ⟪q, u⟫)
    (h3 : ∀ u, M y u = 0 → ⟪p, u⟫ = ⟪q, u⟫) : p = q := by
  refine ext_inner_right ℝ fun T => ?_
  have e3 : M y (M y (M y T)) = M y T := by rw [d.hc, d.yy, one_smul]
  have a1 := h1 (M y (M y T) + M y T) (by rw [map_add, e3]; abel)
  have a2 := h2 (M y (M y T) - M y T) (by rw [map_sub, e3]; abel)
  have a3 := h3 (T - M y (M y T)) (by rw [map_sub, e3]; abel)
  simp only [inner_add_right, inner_sub_right] at a1 a2 a3
  linarith

theorem Dat.G (d : Dat M R v w y z) {u t : V} (h : M y u = u) (ht : M y t = -t) :
    ⟪M (w u) u, t⟫ = 0 ∧ ⟪M (w t) u, t⟫ = 0 := by
  have q : ∀ s : ℝ, ⟪M (w (u + s • t)) (u + s • t), u + s • t⟫ = 0 := fun s => d.q0 (Or.inr (by simp [h, ht]))
  have a := q 1
  have b := q (-1)
  have c1 : ⟪M (w u) t, u⟫ = ⟪M (w u) u, t⟫ := by rw [d.hs, real_inner_comm]
  have c2 : ⟪M (w t) t, u⟫ = ⟪M (w t) u, t⟫ := by rw [d.hs, real_inner_comm]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    d.pp h h, d.mm ht ht, d.wpy h, d.wmy ht, c1, c2, conj_trivial] at a b
  constructor <;> linarith

theorem Dat.G0 (d : Dat M R v w y z) {u x : V} (h : M y u = u) (hx : M y x = 0) :
    ⟪M (w u) u, x⟫ = -(⟪u, u⟫ / 2) * ⟪v y, x⟫ ∧ ⟪M (w x) u, x⟫ = 0 := by
  have q : ∀ s : ℝ, ⟪M (w (u + s • x)) (u + s • x), u + s • x⟫ = 0 := fun s => d.q0 (Or.inl (by simp [h, hx]))
  have a := q 1
  have b := q (-1)
  have c1 : ⟪M (w u) x, u⟫ = ⟪M (w u) u, x⟫ := by rw [d.hs, real_inner_comm]
  have c2 : ⟪M (w x) x, u⟫ = ⟪M (w x) u, x⟫ := by rw [d.hs, real_inner_comm]
  have c3 : ⟪w x, y⟫ = ⟪v y, x⟫ := by rw [d.hw, real_inner_comm]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    d.pp h h, d.oo hx hx, d.wpy h, c1, c2, c3, conj_trivial] at a b
  constructor <;> linarith

theorem Dat.F1 (d : Dat M R v w y z) {u : V} (h : M y u = u) : M (w u) u = -(⟪u, u⟫ / 2) • v y := by
  refine d.ext (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · rw [d.pp h ht, d.wpy h, inner_smul_left, real_inner_comm t (v y), d.po ht d.f0]; simp
  · rw [(d.G h ht).1, inner_smul_left, real_inner_comm t (v y), d.mo ht d.f0]; simp
  · rw [(d.G0 h ht).1, inner_smul_left]; simp

theorem Dat.F2 (d : Dat M R v w y z) {t : V} (h : M y t = -t) : M (w t) t = (⟪t, t⟫ / 2) • v y := by
  have := d.neg.F1 (u := t) (by simp [h])
  simp only [LinearMap.neg_apply, map_neg, neg_neg] at this
  rw [← neg_neg (M (w t) t), this, neg_smul, neg_neg]

theorem Dat.F1p (d : Dat M R v w y z) {u u' : V} (h : M y u = u) (h' : M y u' = u') :
    M (w u) u' + M (w u') u = -⟪u, u'⟫ • v y := by
  have a := d.F1 (u := u + u') (by rw [map_add, h, h'])
  have b := d.F1 h
  have c := d.F1 h'
  simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, real_inner_comm u u'] at a
  linear_combination (norm := module) a - b - c

theorem Dat.F2p (d : Dat M R v w y z) {u u' : V} (h : M y u = -u) (h' : M y u' = -u') :
    M (w u) u' + M (w u') u = ⟪u, u'⟫ • v y := by
  have a := d.F2 (t := u + u') (by rw [map_add, h, h']; abel)
  have b := d.F2 h
  have c := d.F2 h'
  simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, real_inner_comm u u'] at a
  linear_combination (norm := module) a - b - c

/-- conformality of w on V+ and on V- -/
theorem Dat.C1 (d : Dat M R v w y z) {u u' : V} (h : M y u = u) (h' : M y u' = u') :
    ⟪w u, w u'⟫ = ⟪v y, v y⟫ / 2 * ⟪u, u'⟫ := by
  have a := congrArg (fun t => ⟪t, v y⟫) (d.F1p h h')
  simp only [inner_add_left, inner_smul_left, conj_trivial] at a
  have b := d.wp h (w u')
  have c := d.wp h' (w u)
  rw [real_inner_comm] at c
  linarith

theorem Dat.C2 (d : Dat M R v w y z) {u u' : V} (h : M y u = -u) (h' : M y u' = -u') :
    ⟪w u, w u'⟫ = ⟪v y, v y⟫ / 2 * ⟪u, u'⟫ := by
  have a := congrArg (fun t => ⟪t, v y⟫) (d.F2p h h')
  simp only [inner_add_left, inner_smul_left, conj_trivial] at a
  have b := d.wm h (w u')
  have c := d.wm h' (w u)
  rw [real_inner_comm] at c
  linarith

/-- isotropy of the vectors M a x for x in V0 -/
theorem Dat.I (d : Dat M R v w y z) {x x' : V} (h : M y x = 0) (h' : M y x' = 0) (a : U) :
    ⟪M y (M a x), M a x'⟫ = 0 ∧ ⟪M z (M a x), M a x'⟫ = 0 := by
  constructor
  · have := congrArg (fun t => ⟪t, x'⟫) (d.pol a y x)
    simp only [inner_add_left, inner_smul_left, h, d.oo h h', d.hs y _ x', h', map_zero, inner_zero_right, inner_zero_left, d.hs a _ x'] at this
    linarith
  · have := congrArg (fun t => ⟪t, x'⟫) (d.pol a z x)
    simp only [inner_add_left, inner_smul_left, d.z0 h, d.oo h h', d.hs z _ x', d.z0 h', map_zero, inner_zero_right, inner_zero_left, d.hs a _ x'] at this
    linarith

theorem Dat.yyf (d : Dat M R v w y z) {x : V} (h : M y x = 0) (a : U) : M y (M y (M a x)) = M a x := by
  have := d.pol y a x
  rw [h, d.yy] at this; simpa [h] using this

end geo

section geo2
variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {M : U →ₗ[ℝ] V →ₗ[ℝ] V} {R : V →ₗ[ℝ] V →ₗ[ℝ] U} {v : U →ₗ[ℝ] V} {w : V →ₗ[ℝ] U} {y z : U}

theorem Dat.Ys (d : Dat M R v w y z) (a b : U) : ⟪M y (M a (v y)), M b (v y)⟫ = 0 := by
  have h := (d.I d.f0 d.f0 (a + b)).1
  simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, (d.I d.f0 d.f0 _).1] at h
  have e : ⟪M y (M b (v y)), M a (v y)⟫ = ⟪M y (M a (v y)), M b (v y)⟫ := by rw [d.hs, real_inner_comm]
  rw [e] at h; linarith

/-- the V- part of M(w t) f -/
theorem Dat.X1 (d : Dat M R v w y z) {t : V} (h : M y t = -t) :
    M (w t) (v y) - M y (M (w t) (v y)) = ⟪v y, v y⟫ • t := by
  refine d.ext (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
  · rw [inner_sub_left, d.hs y, hu, inner_smul_left, real_inner_comm u t, d.pm hu h]; simp
  · have e := d.wm hu (w t)
    rw [d.C2 hu h, d.hs, real_inner_comm] at e
    rw [inner_sub_left, d.hs y, hu, inner_smul_left, inner_neg_right, real_inner_comm u (M (w t) (v y)), real_inner_comm u t]
    simp only [conj_trivial]; linarith
  · rw [inner_sub_left, d.hs y, hu, inner_smul_left, d.oo d.f0 hu, d.mo h hu]; simp

/-- the complex structure on V+ -/
theorem Dat.Jex (d : Dat M R v w y z) (hf : ⟪v y, v y⟫ ≠ 0) :
    ∃ J : V →ₗ[ℝ] V, (∀ x, M y (J x) = J x) ∧ ∀ u, M y u = u → w (J u) = w (M z u) := by
  let P : V →ₗ[ℝ] V := (1 / 2 : ℝ) • (M y ∘ₗ M y + M y)
  have Pd : ∀ x, P x = (1 / 2 : ℝ) • (M y (M y x) + M y x) := fun _ => rfl
  let J : V →ₗ[ℝ] V := (-(2 / ⟪v y, v y⟫)) • (P ∘ₗ (M.flip (v y)) ∘ₗ w ∘ₗ M z)
  have Jd : ∀ x, J x = (-(2 / ⟪v y, v y⟫)) • P (M (w (M z x)) (v y)) := fun _ => rfl
  have PY : ∀ x, M y (P x) = P x := by
    intro x
    have e3 : M y (M y (M y x)) = M y x := by rw [d.hc, d.yy, one_smul]
    rw [Pd, map_smul, map_add, e3, add_comm]
  have JY : ∀ x, M y (J x) = J x := fun x => by rw [Jd, map_smul, PY]
  refine ⟨J, JY, fun u hu => ?_⟩
  refine ext_inner_right ℝ fun a => ?_
  have ht := d.yzu hu
  rw [d.wp (JY u), d.wm ht, d.hs, Jd, inner_smul_left, Pd, inner_smul_left, inner_add_left, d.yyf d.f0, d.Ys]
  have e := congrArg (fun t => ⟪t, M a (v y)⟫) (d.X1 ht)
  simp only [inner_sub_left, d.Ys, inner_smul_left, conj_trivial] at e
  rw [sub_zero] at e
  simp only [conj_trivial]
  rw [e, d.hs a, add_zero]; field_simp

/-- properties of the complex structure -/
structure JS (M : U →ₗ[ℝ] V →ₗ[ℝ] V) (v : U →ₗ[ℝ] V) (w : V →ₗ[ℝ] U) (y z : U) (J : V →ₗ[ℝ] V) : Prop where
  jp : ∀ x, M y (J x) = J x
  jw : ∀ u, M y u = u → w (J u) = w (M z u)
  jj : ∀ u u', M y u = u → M y u' = u' → ⟪J u, J u'⟫ = ⟪u, u'⟫
  js : ∀ u u', M y u = u → M y u' = u' → ⟪J u, u'⟫ = -⟪u, J u'⟫
  j2 : ∀ u, M y u = u → J (J u) = -u
  hf : ∀ a, ∃ t, M y t = t ∧ M a (v y) = t + M z (J t)
  hu : ∀ u, M y u = u → M (w u) (v y) = (-(⟪v y, v y⟫ / 2)) • (u + M z (J u))

theorem Dat.JSex (d : Dat M R v w y z) (hf : ⟪v y, v y⟫ ≠ 0) : ∃ J : V →ₗ[ℝ] V, JS M v w y z J := by
  obtain ⟨J, jp, jw⟩ := d.Jex hf
  have ZZ : ∀ u u', M y u = u → M y u' = u' → ⟪M z u, M z u'⟫ = ⟪u, u'⟫ := by
    intro u u' h h'; rw [d.hs, d.zz' h']
  have jj : ∀ u u', M y u = u → M y u' = u' → ⟪J u, J u'⟫ = ⟪u, u'⟫ := by
    intro u u' h h'
    have a := d.C1 (jp u) (jp u')
    rw [jw u h, jw u' h', d.C2 (d.yzu h) (d.yzu h'), ZZ u u' h h'] at a
    exact (mul_left_cancel₀ (div_ne_zero hf two_ne_zero) a).symm
  have j0 : ∀ u, M y u = u → ⟪J u, u⟫ = 0 := by
    intro u h
    have a := d.C1 (jp u) h
    have b := d.wp h (w (M z u))
    rw [jw u h, real_inner_comm, b, d.hs] at a
    obtain ⟨X, hX⟩ : ∃ X, X = M (w (M z u)) (v y) := ⟨_, rfl⟩
    have e1 := d.X1 (d.yzu h)
    have e2 := (d.I d.f0 d.f0 (w (M z u))).2
    rw [← hX] at e1 e2 a
    have e3 := congrArg (fun t => ⟪M z t, X⟫) e1
    simp only [map_sub, map_smul, inner_sub_left, inner_smul_left, e2, d.zz' h, conj_trivial] at e3
    have e4 : ⟪M z (M y X), X⟫ = -⟪M y X, M z X⟫ := by
      rw [← neg_neg (M z (M y X)), ← d.ac, inner_neg_left, d.hs, real_inner_comm]
    have e5 : ⟪M z (M y X), X⟫ = ⟪M y X, M z X⟫ := d.hs _ _ _
    have e6 : ⟪v y, v y⟫ * ⟪u, X⟫ = 0 := by linarith
    rw [(mul_eq_zero.1 e6).resolve_left hf, neg_zero] at a
    exact (mul_eq_zero.1 a.symm).resolve_left (div_ne_zero hf two_ne_zero)
  have js : ∀ u u', M y u = u → M y u' = u' → ⟪J u, u'⟫ = -⟪u, J u'⟫ := by
    intro u u' h h'
    have := j0 (u + u') (by rw [map_add, h, h'])
    simp only [map_add, inner_add_left, inner_add_right, j0 u h, j0 u' h'] at this
    rw [real_inner_comm (J u') u]; linarith
  have j2 : ∀ u, M y u = u → J (J u) = -u := by
    intro u h
    refine d.ext (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · rw [js _ _ (jp u) ht, jj _ _ h ht, inner_neg_left]
    · rw [d.pm (jp _) ht, inner_neg_left, d.pm h ht, neg_zero]
    · rw [d.po (jp _) ht, inner_neg_left, d.po h ht, neg_zero]
  have hF : ∀ a t, M y t = t → (∀ u, M y u = u → ⟪M a (v y), u⟫ = ⟪t, u⟫) → M a (v y) = t + M z (J t) := by
    intro a t ht h
    refine d.ext (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
    · rw [h u hu, inner_add_left, real_inner_comm u (M z (J t)), d.pm hu (d.yzu (jp t)), add_zero]
    · have h1 : M y (M z u) = M z u := by rw [d.ac, hu, map_neg, neg_neg]
      have h2 : M z (M z u) = u := by rw [d.sq, hu, map_neg, hu, neg_neg]
      have a1 := d.wm hu a
      have a2 := d.wp (jp (M z u)) a
      rw [jw _ h1, h2, a1, d.hs, d.hs, real_inner_comm, real_inner_comm (M a (v y)) (J (M z u)), h _ (jp _)] at a2
      rw [inner_add_left, d.pm ht hu, a2, ← js _ _ ht h1, zero_add, ← d.hs]
    · rw [d.oo d.f0 hu, inner_add_left, d.po ht hu, d.mo (d.yzu (jp t)) hu, add_zero]
  refine ⟨J, jp, jw, jj, js, j2, fun a => ?_, fun u h => ?_⟩
  · have e3 : M y (M y (M y (M a (v y)))) = M y (M a (v y)) := by rw [d.hc, d.yy, one_smul]
    refine ⟨(1 / 2 : ℝ) • (M y (M y (M a (v y))) + M y (M a (v y))), ?_, hF _ _ ?_ fun u hu => ?_⟩
    · rw [map_smul, map_add, e3, add_comm]
    · rw [map_smul, map_add, e3, add_comm]
    · rw [inner_smul_left, inner_add_left, d.yyf d.f0, d.hs y, hu]; simp only [conj_trivial]; ring
  · have := hF (w u) ((-(⟪v y, v y⟫ / 2)) • u) (by rw [map_smul, h]) fun u' h' => by
      have a := d.wp h' (w u)
      rw [d.C1 h' h, d.hs, real_inner_comm] at a
      rw [inner_smul_left, real_inner_comm u' u, real_inner_comm u' (M (w u) (v y))]; simp only [conj_trivial]; linarith
    rw [this]; simp only [map_smul, smul_add]

/-- the null form is skew, and it controls all M a (u - Z J u) -/
theorem Dat.nul (d : Dat M R v w y z) {J : V →ₗ[ℝ] V} (j : JS M v w y z J) (hf : ⟪v y, v y⟫ ≠ 0) {x : V} (hx : M y x = 0) :
    (∀ u, M y u = u → ⟪x, M (w u) (u - M z (J u))⟫ = 0 ∧ ⟪x, M (w u) (J u + M z u)⟫ = 0) ∧
    ∀ u, M y u = u → (∀ u', M y u' = u' → ⟪x, M (w u) (u' - M z (J u'))⟫ = 0) → ∀ a, ⟪x, M a (u - M z (J u))⟫ = 0 := by
  have s0 : (-(⟪v y, v y⟫ / 2)) ≠ 0 := neg_ne_zero.2 (div_ne_zero hf two_ne_zero)
  have Yh : ∀ t, M y t = t → M y (t + M z (J t)) = t - M z (J t) := by
    intro t h; rw [map_add, h, d.yzu (j.jp t)]; abel
  refine ⟨fun u h => ⟨?_, ?_⟩, fun u h hk a => ?_⟩
  · have := (d.I d.f0 hx (w u)).1
    rw [j.hu u h, map_smul, Yh u h, inner_smul_left] at this
    rw [← d.hs, real_inner_comm]
    exact (mul_eq_zero.1 this).resolve_left (by simpa using s0)
  · have := (d.I d.f0 hx (w u)).2
    rw [j.hu u h, map_smul, map_add, d.zz' (j.jp u), inner_smul_left] at this
    rw [← d.hs, real_inner_comm, add_comm]
    exact (mul_eq_zero.1 this).resolve_left (by simpa using s0)
  · have h1 := (d.I d.f0 hx (a + w u)).1
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, (d.I d.f0 hx _).1] at h1
    obtain ⟨t, ht, e⟩ := j.hf a
    have h2 := hk t ht
    rw [← d.hs, real_inner_comm] at h2
    rw [e, j.hu u h, Yh t ht, h2, map_smul, Yh u h, inner_smul_left] at h1
    rw [← d.hs, real_inner_comm]
    have h3 : (-(⟪v y, v y⟫ / 2)) * ⟪u - M z (J u), M a x⟫ = 0 := by simpa using h1
    exact (mul_eq_zero.1 h3).resolve_left s0

/-- a null vector gives an isometric point -/
theorem Dat.iso (d : Dat M R v w y z) {J : V →ₗ[ℝ] V} (j : JS M v w y z J) (hf : ⟪v y, v y⟫ ≠ 0) {u : V} (h : M y u = u)
    (uu : ⟪u, u⟫ = 1) (hn : ∀ x, M y x = 0 → ∀ a, ⟪x, M a (u - M z (J u))⟫ = 0) :
    ∃ X : V, ⟪X, X⟫ = 2 ∧ ∀ a, ⟪M a X, X⟫ = 0 ∧ ⟪M a X, M a X⟫ = ⟪a, a⟫ * 2 := by
  have hj := d.yzu (j.jp u)
  have JJ : ⟪J u, J u⟫ = 1 := by rw [j.jj u u h h, uu]
  have ZZ : ⟪M z (J u), M z (J u)⟫ = 1 := by rw [d.hs, d.zz' (j.jp u), JJ]
  obtain ⟨X, hX⟩ : ∃ X, X = u + M z (J u) := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X', X' = u - M z (J u) := ⟨_, rfl⟩
  have YX : M y X = X' := by rw [hX, hX', map_add, h, hj]; abel
  have YX' : M y X' = X := by rw [hX, hX', map_sub, h, hj]; abel
  have N : ⟪X, X⟫ = 2 := by
    rw [hX]; simp only [inner_add_left, inner_add_right]
    rw [uu, ZZ, d.pm h hj, real_inner_comm, d.pm h hj]; norm_num
  refine ⟨X, N, fun a => ⟨?_, ?_⟩⟩
  · have w1 : w (M z (J u)) = -w u := by rw [← j.jw _ (j.jp u), j.j2 u h, map_neg]
    have c1 : M (w u) X = -v y := by
      have e := d.F2 hj
      rw [w1, map_neg, LinearMap.neg_apply, ZZ] at e
      rw [hX, map_add, d.F1 h, uu, ← neg_neg (M (w u) (M z (J u))), e]; module
    have c2 : M (w u) (v y) = (-(⟪v y, v y⟫ / 2)) • X := by rw [j.hu u h, hX]
    have c3 := d.C1 h h
    have e := congrArg (fun t => ⟪t, X⟫) (d.pol (w u) a X)
    have fX : ⟪v y, X⟫ = 0 := by
      rw [real_inner_comm, hX, inner_add_left, d.po h d.f0, d.mo hj d.f0, add_zero]
    simp only [inner_add_left, inner_smul_left, d.hs (w u), c1, c2, map_neg, inner_neg_left, inner_neg_right, map_smul, inner_smul_right, fX, d.oo d.f0 d.f0, c3, uu,
      conj_trivial] at e
    have : ⟪v y, v y⟫ * ⟪M a X, X⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hf
  · obtain ⟨k, hk⟩ : ∃ k, k = ⟪y, a⟫ := ⟨_, rfl⟩
    have yy : M y (M y (M a X')) = M a X' := by
      have e3 : M y (M y (M y (M a X'))) = M y (M a X') := by rw [d.hc, d.yy, one_smul]
      have p0 : M y (M a X' - M y (M y (M a X'))) = 0 := by rw [map_sub, e3, sub_self]
      have p1 := hn _ p0 a
      rw [← hX'] at p1
      have : ⟪M a X' - M y (M y (M a X')), M a X' - M y (M y (M a X'))⟫ = 0 := by
        rw [inner_sub_right, p1, ← d.hs, p0, inner_zero_left, sub_zero]
      exact (sub_eq_zero.1 (inner_self_eq_zero.1 this)).symm
    have e1 := d.pol y a X'
    rw [yy, YX', YX, d.yy, ← hk] at e1
    have e1' : M a X' = (2 * k) • X - M y (M a X) := by
      linear_combination (norm := module) e1
    have e2 := congrArg (fun t => ⟪t, X⟫) (d.pol a y X')
    simp only [inner_add_left, inner_smul_left, YX', d.hs a (M a _) X, d.hs a (M y _) X, d.hs y (M a _) X, YX, conj_trivial, real_inner_comm y a] at e2
    rw [d.hs a (M a X') X', N, ← hk] at e2
    have g : ⟪M y (M a X), X⟫ = ⟪M a X', X⟫ := by rw [d.hs, YX, d.hs, real_inner_comm]
    have g1 : ⟪M a X', X⟫ = 2 * k * 2 - ⟪M a X', X⟫ := by
      conv_lhs => rw [e1']
      rw [inner_sub_left, inner_smul_left, g, N]; simp
    have c1 : ⟪X, M y (M a X)⟫ = ⟪M a X', X⟫ := by rw [real_inner_comm, g]
    have g2' : ⟪M a X', M y (M a X)⟫ = 2 * k * ⟪M a X', X⟫ - ⟪M y (M a X), M y (M a X)⟫ := by
      have := congrArg (fun t => ⟪t, M y (M a X)⟫) e1'
      simp only [inner_sub_left, inner_smul_left, c1, conj_trivial] at this; exact this
    have g2 : ⟪M y (M a X'), M a X⟫ = 2 * k * ⟪M a X', X⟫ - ⟪M y (M a X), M y (M a X)⟫ := by rw [d.hs, g2']
    have g3 : ⟪M a X', M a X'⟫ = 4 * k ^ 2 * 2 - 4 * k * ⟪M a X', X⟫ + ⟪M y (M a X), M y (M a X)⟫ := by
      have := congrArg (fun t => ⟪M a X', t⟫) e1'
      simp only [inner_sub_right, inner_smul_right, g2'] at this
      have g4 : ⟪M a X', X⟫ = 2 * k := by linarith
      rw [this, g4]; ring
    rw [g2, g3] at e2
    have g4 : ⟪M a X', X⟫ = 2 * k := by linarith
    rw [g4] at e2
    linarith
end geo2

section geo3
variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {M : U →ₗ[ℝ] V →ₗ[ℝ] V} {R : V →ₗ[ℝ] V →ₗ[ℝ] U} {v : U →ₗ[ℝ] V} {w : V →ₗ[ℝ] U} {y z : U}

theorem Dat.E0 (d : Dat M R v w y z) {u : V} (h : M y u = u) : M y (v z + M (w u) (M z u) + M (w (M z u)) u) = 0 := by
  have ht := d.yzu h
  refine d.ext (fun t k => ?_) (fun t k => ?_) (fun t k => ?_)
  · have a := d.zsk h k (w u)
    rw [(d.G h (d.yzu k)).1, d.wpz h] at a
    have b : ⟪v z, t⟫ = 0 := by rw [real_inner_comm, d.po k d.h0]
    rw [d.hs, k, inner_add_left, inner_add_left, b, d.pp h k, d.wmy ht, inner_zero_left]; linarith
  · have k' : M y (M z t) = M z t := by rw [d.ac, k, map_neg, neg_neg]
    have a := d.zsk h k' (w (M z u))
    have k2 : M z (M z t) = t := by rw [d.sq, k, map_neg, k, neg_neg]
    have b : ⟪v z, t⟫ = 0 := by rw [real_inner_comm, d.mo k d.h0]
    have c : ⟪v y, M z t⟫ = 0 := by rw [real_inner_comm, d.po k' d.f0]
    rw [k2, d.F2 ht, d.wmz ht, inner_smul_left, c] at a
    rw [d.hs, k, inner_neg_right, inner_add_left, inner_add_left, b, d.mm ht k, d.wpy h, inner_zero_left]; linarith
  · rw [d.hs, k, inner_zero_right, inner_zero_left]

theorem Dat.T1 (d : Dat M R v w y z) {u : V} (h : M y u = u) (uu : ⟪u, u⟫ = 1) :
    ⟪v z + M (w u) (M z u) + M (w (M z u)) u, v z + M (w u) (M z u) + M (w (M z u)) u⟫ = 1 := by
  have ht := d.yzu h
  have ZZ : ⟪M z u, M z u⟫ = 1 := by rw [d.hs, d.zz' h, uu]
  have zu : ⟪M z u, u⟫ = 0 := by rw [real_inner_comm, d.pm h ht]
  obtain ⟨E, hE⟩ : ∃ E, E = v z + M (w u) (M z u) + M (w (M z u)) u := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = u + M z u := ⟨_, rfl⟩
  have YX : M y X = u - M z u := by rw [hX, map_add, h, ht]; abel
  have YYX : M y (M y X) = X := by rw [YX, hX, map_sub, h, ht]; abel
  have sm : ∀ a, ⟪M a (M z u), u⟫ = ⟪a, z⟫ := by
    intro a
    have := d.zsk h h a
    rw [show ⟪M a u, M z u⟫ = ⟪M a (M z u), u⟫ by rw [d.hs, real_inner_comm], uu] at this; linarith
  have sm' : ∀ a, ⟪M a u, M z u⟫ = ⟪a, z⟫ := by
    intro a; rw [d.hs, real_inner_comm, sm]
  have r1 : R X X = (2 : ℝ) • z := by
    refine ext_inner_right ℝ fun a => ?_
    rw [d.hR, hX]
    simp only [map_add, inner_add_left, inner_add_right, sm, sm', d.pp h h, d.mm ht ht, uu, ZZ, d.zz, inner_smul_left, conj_trivial]
    rw [real_inner_comm a z]; ring
  have r2 : R X (M y X) = (2 : ℝ) • y := by
    refine ext_inner_right ℝ fun a => ?_
    rw [d.hR, YX, hX]
    simp only [map_add, inner_add_left, inner_sub_right, sm, sm', d.pp h h, d.mm ht ht, uu, ZZ, d.zz, inner_smul_left, conj_trivial]
    rw [real_inner_comm a y]; ring
  have g : v (R X X) + (2 : ℝ) • M (w X) X = (2 : ℝ) • E := by
    rw [r1, map_smul, hX, hE]
    simp only [map_add, LinearMap.add_apply]
    rw [d.F1 h, d.F2 ht, uu, ZZ]; module
  have N : ⟪X, X⟫ = 2 := by
    rw [hX]; simp only [inner_add_left, inner_add_right, uu, ZZ, d.pm h ht, zu]; norm_num
  have NY : ⟪M y X, M y X⟫ = 2 := by rw [d.hs, YYX, N]
  have o := d.o3 X
  rw [g, YYX, ← d.hR X X, r2, r1, N, NY] at o
  simp only [inner_smul_left, inner_smul_right, d.yy, d.zz, d.yz, conj_trivial] at o
  rw [← hE]; linarith

theorem Dat.T2 (d : Dat M R v w y z) {u : V} (h : M y u = u) (uu : ⟪u, u⟫ = 1) (a : U) :
    ⟪M a u, v z + M (w u) (M z u) + M (w (M z u)) u⟫ = 0 := by
  have ht := d.yzu h
  have ZZ : ⟪M z u, M z u⟫ = 1 := by rw [d.hs, d.zz' h, uu]
  have e1 := d.T1 h uu
  have e0 := d.E0 h
  obtain ⟨x, hE⟩ : ∃ E, E = v z + M (w u) (M z u) + M (w (M z u)) u := ⟨_, rfl⟩
  rw [← hE] at e1 e0 ⊢
  have ux : ⟪u, x⟫ = 0 := d.po h e0
  have xu : ⟪x, u⟫ = 0 := by rw [real_inner_comm, ux]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R u x := ⟨_, rfl⟩
  have ρa : ∀ a, ⟪ρ, a⟫ = ⟪M a u, x⟫ := fun a => by rw [hρ, d.hR]
  have ρa' : ∀ a, ⟪M a x, u⟫ = ⟪ρ, a⟫ := fun a => by rw [ρa, d.hs, real_inner_comm]
  have ρy : ⟪y, ρ⟫ = 0 := by rw [real_inner_comm, ρa, h, ux]
  have ρy' : ⟪ρ, y⟫ = 0 := by rw [real_inner_comm, ρy]
  obtain ⟨X, hX⟩ : ∃ X, X = u + x := ⟨_, rfl⟩
  have YX : M y X = u := by rw [hX, map_add, h, e0, add_zero]
  have r1 : R X X = y + (2 : ℝ) • ρ := by
    refine ext_inner_right ℝ fun a => ?_
    rw [d.hR, hX]
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, d.pp h h, d.oo e0 e0, uu, inner_smul_left, conj_trivial, ρa', ← ρa]
    rw [real_inner_comm a y]; ring
  have r2 : R X u = y + ρ := by
    refine ext_inner_right ℝ fun a => ?_
    rw [d.hR, hX]
    simp only [map_add, LinearMap.add_apply, inner_add_left, d.pp h h, uu, ρa']
    rw [real_inner_comm a y]; ring
  have N : ⟪X, X⟫ = 2 := by
    rw [hX]; simp only [inner_add_left, inner_add_right, uu, e1, ux, xu]; norm_num
  have o := d.o3 X
  obtain ⟨g, hg⟩ : ∃ g, g = v (R X X) + (2 : ℝ) • M (w X) X := ⟨_, rfl⟩
  rw [← hg, YX, h, ← d.hR X u, r2, r1, N, uu] at o
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, d.yy, ρy, ρy', conj_trivial] at o
  have gz : ⟪g, M z u⟫ = 2 := by
    have q1 : ⟪v (R X X), M z u⟫ = 2 * ⟪x, M (w (M z u)) u⟫ := by
      rw [real_inner_comm, ← d.hw, r1, inner_add_right, d.wmy ht, inner_smul_right, real_inner_comm, ρa, real_inner_comm]; ring
    have q2 : ⟪M (w u) u, M z u⟫ = 0 := (d.G h ht).1
    have q3 : ⟪M (w x) x, M z u⟫ = 0 := by
      have := (d.neg.G0 (u := M z u) (x := x) (by simp [ht]) (by simp [e0])).2
      rw [d.hs, real_inner_comm]; simpa using this
    have q4 : ⟪M (w x) u, M z u⟫ = ⟪x, v z⟫ := by
      have := d.zsk h h (w x)
      rw [show ⟪M (w x) (M z u), u⟫ = ⟪M (w x) u, M z u⟫ by rw [d.hs, real_inner_comm], uu, d.hw] at this; linarith
    have q5 : ⟪M (w u) x, M z u⟫ = ⟪x, M (w u) (M z u)⟫ := d.hs _ _ _
    have q6 := e1
    nth_rw 2 [hE] at q6
    simp only [inner_add_right] at q6
    rw [hg, inner_add_left, q1, inner_smul_left, hX]
    simp only [map_add, LinearMap.add_apply, inner_add_left, q2, q3, q4, q5, conj_trivial]
    linarith
  have cs : 0 ≤ ⟪g - (2 : ℝ) • M z u, g - (2 : ℝ) • M z u⟫ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, gz, ZZ, real_inner_comm g (M z u), conj_trivial] at cs
  have ρ0 : ⟪ρ, ρ⟫ = 0 := le_antisymm (by linarith) real_inner_self_nonneg
  rw [← ρa, inner_self_eq_zero.1 ρ0, inner_zero_left]

theorem Dat.T3 (d : Dat M R v w y z) {u : V} (h : M y u = u) (uu : ⟪u, u⟫ = 1) (a : U) :
    ⟪M a (M z u), v z + M (w u) (M z u) + M (w (M z u)) u⟫ = 0 := by
  have := d.neg.T2 (u := M z u) (by simp [d.yzu h]) (by rw [d.hs, d.zz' h, uu]) a
  simp only [d.zz' h, LinearMap.neg_apply, map_neg] at this
  rw [← neg_eq_zero, ← inner_neg_right, ← this]
  congr 1; abel
end geo3

section last
variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {M : U →ₗ[ℝ] V →ₗ[ℝ] V} {R : V →ₗ[ℝ] V →ₗ[ℝ] U} {v : U →ₗ[ℝ] V} {w : V →ₗ[ℝ] U} {y z : U}

/-- If E is constant on the unit sphere of V+, its value is a common kernel vector. -/
theorem Dat.ker (d : Dat M R v w y z) {e : V} (he : M y e = 0)
    (h : ∀ u, M y u = u → ⟪u, u⟫ = 1 → v z + M (w u) (M z u) + M (w (M z u)) u = e) (a : U) : M a e = 0 := by
  have hn : ∀ u, M y u = u → ⟪M a u, e⟫ = 0 ∧ ⟪M a (M z u), e⟫ = 0 := by
    intro u hu
    by_cases u0 : u = 0
    · simp [u0]
    have nu : ‖u‖ ≠ 0 := by simpa using u0
    have h1 : M y (‖u‖⁻¹ • u) = ‖u‖⁻¹ • u := by rw [map_smul, hu]
    have h2 : ⟪‖u‖⁻¹ • u, ‖u‖⁻¹ • u⟫ = 1 := by
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; field_simp
    have a1 := d.T2 h1 h2 a
    have a2 := d.T3 h1 h2 a
    rw [h _ h1 h2, map_smul, inner_smul_left] at a1
    rw [h _ h1 h2, map_smul, map_smul, inner_smul_left] at a2
    exact ⟨(mul_eq_zero.1 a1).resolve_left (by simpa using u0), (mul_eq_zero.1 a2).resolve_left (by simpa using u0)⟩
  refine d.ext (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
  · rw [d.hs, real_inner_comm, (hn u hu).1, inner_zero_left]
  · have h1 : M y (M z u) = M z u := by rw [d.ac, hu, map_neg, neg_neg]
    have h2 : M z (M z u) = u := by rw [d.sq, hu, map_neg, hu, neg_neg]
    have := (hn _ h1).2
    rw [h2] at this
    rw [d.hs, real_inner_comm, this, inner_zero_left]
  · rw [d.oo he hu, inner_zero_left]

theorem Dat.fin (d : Dat M R v w y z) (hf : v y ≠ 0) (hW : finrank ℝ (LinearMap.ker (M y - LinearMap.id)) = 6) :
    (∃ e : V, ⟪e, e⟫ = 1 ∧ ∀ a, M a e = 0) ∨ ∃ X : V, ⟪X, X⟫ = 1 ∧ ∀ a, ⟪M a X, X⟫ = 0 ∧ ⟪M a X, M a X⟫ = ⟪a, a⟫ := by
  have hf' : ⟪v y, v y⟫ ≠ 0 := fun h => hf (inner_self_eq_zero.1 h)
  obtain ⟨J, j⟩ := d.JSex hf'
  obtain ⟨W, hWd⟩ : ∃ W, W = LinearMap.ker (M y - LinearMap.id) := ⟨_, rfl⟩
  rw [← hWd] at hW
  have mW : ∀ u, u ∈ W ↔ M y u = u := by
    intro u; rw [hWd, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  have m : ∀ u : W, M y u = u := fun u => (mW _).1 u.2
  have e3 : ∀ x, M y (M y (M y x)) = M y x := fun x => by rw [d.hc, d.yy, one_smul]
  let P0 : V →ₗ[ℝ] V := (1 / 2 : ℝ) • (M y ∘ₗ M y + M y)
  have P0d : ∀ x, P0 x = (1 / 2 : ℝ) • (M y (M y x) + M y x) := fun _ => rfl
  let P : V →ₗ[ℝ] W := P0.codRestrict W (fun x => (mW _).2 (by rw [P0d, map_smul, map_add, e3, add_comm]))
  have Pd : ∀ x, ((P x : W) : V) = (1 / 2 : ℝ) • (M y (M y x) + M y x) := fun _ => rfl
  have Pi : ∀ x (u : W), ⟪P x, u⟫ = ⟪x, (u : V)⟫ := by
    intro x u
    rw [Submodule.coe_inner, Pd, inner_smul_left, inner_add_left, d.hs y, d.hs y, d.hs y, m, m]; simp only [conj_trivial]; ring
  let O : V →ₗ[ℝ] V := LinearMap.id - M y ∘ₗ M y
  have Od : ∀ x, O x = x - M y (M y x) := fun _ => rfl
  have YO : ∀ x, M y (O x) = 0 := fun x => by rw [Od, map_sub, e3, sub_self]
  have O0 : ∀ x, M y x = 0 → O x = x := fun x h => by rw [Od, h, map_zero, sub_zero]
  have Oi : ∀ x x', M y x' = 0 → ⟪O x, x'⟫ = ⟪x, x'⟫ := by
    intro x x' h; rw [Od, inner_sub_left, d.hs y, h, inner_zero_right, sub_zero]
  let JW : W →ₗ[ℝ] W := J.restrict (fun x _ => (mW _).2 (j.jp x))
  have JWd : ∀ u : W, ((JW u : W) : V) = J u := fun _ => rfl
  let α : V →ₗ[ℝ] W →ₗ[ℝ] W := LinearMap.mk₂ ℝ (fun x u => P (M (w u) (O x)))
    (fun a b c => by simp only [map_add])
    (fun a b c => by simp only [map_smul])
    (fun a b c => by simp only [map_add, LinearMap.add_apply, Submodule.coe_add])
    (fun a b c => by simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul])
  let β : V →ₗ[ℝ] W →ₗ[ℝ] W := LinearMap.mk₂ ℝ (fun x u => P (M z (M (w u) (O x))))
    (fun a b c => by simp only [map_add])
    (fun a b c => by simp only [map_smul])
    (fun a b c => by simp only [map_add, LinearMap.add_apply, Submodule.coe_add])
    (fun a b c => by simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul])
  have αi : ∀ x (u u' : W), ⟪α x u, u'⟫ = ⟪O x, M (w u) (u' : V)⟫ := by
    intro x u u'; rw [← d.hs]; exact Pi _ _
  have βi : ∀ x (u u' : W), ⟪β x u, u'⟫ = ⟪O x, M (w u) (M z (u' : V))⟫ := by
    intro x u u'; rw [← d.hs, ← d.hs z]; exact Pi _ _
  let l : V →ₗ[ℝ] ℝ := -((innerₛₗ ℝ (v y)) ∘ₗ O)
  have ld : ∀ x, l x = -⟪v y, O x⟫ := fun _ => rfl
  have PP : ∀ S T : V, ⟪P S, P T⟫ = (1 / 2) * (⟪S, M y (M y T)⟫ + ⟪S, M y T⟫) := by
    intro S T; rw [Pi, Pd, inner_smul_right, inner_add_right]
  have uJ : ∀ u : W, ⟪(u : V), J u⟫ = 0 := by
    intro u; have := j.js u u (m u) (m u); rw [real_inner_comm] at this; linarith
  rcases comb hW JW (fun u => Subtype.ext (j.j2 u (m u))) (fun u u' => j.jj u u' (m u) (m u')) α β l
    (fun x u => by
      rw [αi, d.F1 (m u), inner_smul_right, ld, real_inner_comm (O x) (v y), ← Submodule.coe_inner]; ring)
    (fun x u => by
      have := ((d.nul j hf' (YO x)).1 u (m u)).1
      rw [map_sub, inner_sub_right] at this
      rw [αi, βi, JWd]; linarith)
    (fun x u => by
      have := ((d.nul j hf' (YO x)).1 u (m u)).2
      rw [map_add, inner_add_right] at this
      rw [αi, βi, JWd]; exact this)
    (fun x u => by
      show ⟪P (M (w u) (O x)), P (M (w u) (O x))⟫ = ⟪P (M z (M (w u) (O x))), P (M z (M (w u) (O x)))⟫
      obtain ⟨S, hS⟩ : ∃ S, S = M (w u) (O x) := ⟨_, rfl⟩
      have i1 := (d.I (YO x) (YO x) (w u)).1
      have i3 := d.yyf (YO x) (w u)
      rw [← hS] at i1 i3 ⊢
      have i4 : ⟪M z S, M y (M y (M z S))⟫ = ⟪S, S⟫ := by
        rw [d.ac, map_neg, d.ac, neg_neg, i3, d.hs, d.sq, i3]
      have i5 : ⟪M z S, M y (M z S)⟫ = 0 := by
        rw [d.ac, inner_neg_right, d.hs, d.sq, ← d.hs, ← d.hs, i3, real_inner_comm, i1, neg_zero]
      rw [PP, PP, i4, i5, i3, ← d.hs y S S, i1])
    (fun x u => by
      show ⟪P (M (w u) (O x)), P (M z (M (w u) (O x)))⟫ = 0
      obtain ⟨S, hS⟩ : ∃ S, S = M (w u) (O x) := ⟨_, rfl⟩
      have i2 := (d.I (YO x) (YO x) (w u)).2
      have i3 := d.yyf (YO x) (w u)
      rw [← hS] at i2 i3 ⊢
      have i4 : ⟪S, M y (M z S)⟫ = 0 := by
        have a1 : ⟪S, M y (M z S)⟫ = ⟪M y S, M z S⟫ := (d.hs _ _ _).symm
        have a2 : ⟪S, M y (M z S)⟫ = -⟪M y S, M z S⟫ := by
          rw [d.ac, inner_neg_right, ← d.hs, real_inner_comm]
        linarith
      rw [PP, i4, ← d.hs, ← d.hs, i3, real_inner_comm, i2]; ring) with hc | hc
  · right
    obtain ⟨u, uu, -⟩ := perp_ex (n := 0) (W := W) (by omega) ![]
    obtain ⟨X, X1, X2⟩ := d.iso j hf' (m u) uu (fun x hx => (d.nul j hf' hx).2 u (m u) fun u' h' => by
      have := hc x u ⟨u', (mW _).2 h'⟩
      rw [αi, βi, O0 x hx] at this
      rw [map_sub, inner_sub_right, this]; exact sub_self _)
    have s2 : (√2)⁻¹ * ((√2)⁻¹ * 2) = 1 := by
      have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      field_simp; nlinarith
    refine ⟨(√2)⁻¹ • X, ?_, fun a => ⟨?_, ?_⟩⟩
    · rw [inner_smul_left, inner_smul_right, X1]; exact s2
    · rw [map_smul, inner_smul_left, inner_smul_right, (X2 a).1]; simp
    · rw [map_smul, inner_smul_left, inner_smul_right, (X2 a).2]
      simp only [conj_trivial]
      linear_combination ⟪a, a⟫ * s2
  · left
    obtain ⟨e, ee, he⟩ := hc
    obtain ⟨E, Ed⟩ : ∃ E : V → V, ∀ u, E u = v z + M (w u) (M z u) + M (w (M z u)) u := ⟨_, fun _ => rfl⟩
    have Ei : ∀ (u : W) x, ⟪x, E u⟫ = ⟪O x, v z⟫ + 2 * ⟪β x u, u⟫ := by
      intro u x
      have n1 := ((d.nul j hf' (YO x)).1 u (m u)).2
      have n2 := d.F1p (m u) (j.jp u)
      rw [j.jw u (m u), uJ, neg_zero, zero_smul] at n2
      rw [map_add, inner_add_right] at n1
      rw [Ed, ← Oi x _ (d.E0 (m u)), inner_add_right, inner_add_right, eq_neg_of_add_eq_zero_right n2, inner_neg_right, βi]
      linarith
    obtain ⟨u1, u11, hu1⟩ := perp_ex (n := 2) (W := W) (by omega) ![e, JW e]
    have a1 : ⟪u1, e⟫ = 0 := by rw [real_inner_comm]; exact hu1 0
    have a2 : ⟪u1, JW e⟫ = 0 := by rw [real_inner_comm]; exact hu1 1
    have a3 : ⟪e, JW e⟫ = 0 := uJ e
    have comb : ∀ u : W, ⟪u, u⟫ = 1 → E u = (1 - ⟪u, e⟫ ^ 2 - ⟪u, JW e⟫ ^ 2) • E u1 + (⟪u, e⟫ ^ 2 + ⟪u, JW e⟫ ^ 2) • E e := by
      intro u uu
      refine ext_inner_left ℝ fun x => ?_
      obtain ⟨s, t, h⟩ := he x
      rw [inner_add_right, inner_smul_right, inner_smul_right, Ei u x, Ei u1 x, Ei e x, h, h, h, uu, u11, ee, a1, a2, a3]; ring
    have n1 : ⟪E u1, E u1⟫ = 1 := by rw [Ed]; exact d.T1 (m u1) u11
    have n2 : ⟪E e, E e⟫ = 1 := by rw [Ed]; exact d.T1 (m e) ee
    obtain ⟨u2, hu2⟩ : ∃ u2 : W, u2 = (3 / 5 : ℝ) • u1 + (4 / 5 : ℝ) • e := ⟨_, rfl⟩
    have b1 : ⟪u2, u2⟫ = 1 := by
      rw [hu2]; simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, u11, ee, a1, real_inner_comm u1 e, conj_trivial]
      norm_num
    have b2 : ⟪u2, e⟫ = 4 / 5 := by
      rw [hu2]; simp only [inner_add_left, inner_smul_left, ee, a1, conj_trivial]; norm_num
    have b3 : ⟪u2, JW e⟫ = 0 := by
      rw [hu2]; simp only [inner_add_left, inner_smul_left, a2, a3, conj_trivial]; norm_num
    have n3 : ⟪E u2, E u2⟫ = 1 := by rw [Ed]; exact d.T1 (m u2) b1
    rw [comb u2 b1, b2, b3] at n3
    have eq : E u1 = E e := by
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, n1, n2,
        real_inner_comm (E u1) (E e), conj_trivial] at n3 ⊢
      linarith
    refine ⟨E e, n2, d.ker (by rw [Ed]; exact d.E0 (m e)) fun u hu uu => ?_⟩
    have := comb ⟨u, (mW _).2 hu⟩ uu
    rw [eq] at this
    rw [← Ed]
    refine this.trans ?_
    module
end last

section fin
open scoped Matrix

section
variable {n : Type} [Fintype n] [DecidableEq n]
theorem mv_sym {S : Matrix n n ℝ} (hS : S.transpose = S) (x y : n → ℝ) :
    (S *ᵥ x) ⬝ᵥ y = x ⬝ᵥ S *ᵥ y := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]
end

/-- the symmetric trilinear form of a cubic -/
theorem trilin (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (hQ : ∀ a i j k, Q a i j k = Q a j i k ∧ Q a i j k = Q a i k j) :
    ∃ T : (Fin 10 → ℝ) → (Fin 21 → ℝ) → (Fin 21 → ℝ) → (Fin 21 → ℝ) → ℝ,
      (∀ y a b c d, T y (a + d) b c = T y a b c + T y d b c) ∧
      (∀ y a b c, T y a b c = T y b a c) ∧ (∀ y a b c, T y a b c = T y a c b) ∧
      (∀ y (x d : Fin 21 → ℝ), ∑ i, d i * (∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)) = 3 * T y d x x) ∧
      (∀ y (x : Fin 21 → ℝ), ∑ a, y a * ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k = T y x x x) := by
  refine ⟨fun y a b c => ∑ s, y s * ∑ i, ∑ j, ∑ k, Q s i j k * a i * b j * c k, ?_, ?_, ?_, ?_, ?_⟩
  · intro y a b c d
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · intro y a b c
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [(hQ s j i k).1]; ring
  · intro y a b c
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [(hQ s i k j).2]; ring
  · intro y x d
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  · intro y x; rfl

theorem grad (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (v : Fin 10 → Fin 10 → Fin 21 → ℝ) (hA : ∀ s, (A s).transpose = A s)
    (hQ : ∀ a i j k, Q a i j k = Q a j i k ∧ Q a i j k = Q a i k j)
    (hq : ∀ a (x : Fin 21 → ℝ), ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k = ∑ s, (v a s ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x))
    (y : Fin 10 → ℝ) (x : Fin 21 → ℝ) :
    (fun i => ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)) =
      ∑ s, ((x ⬝ᵥ A s *ᵥ x) • (∑ a, y a • v a s) + (2 * ((∑ a, y a • v a s) ⬝ᵥ x)) • A s *ᵥ x) := by
  obtain ⟨T, Tadd, T12, T23, Tg, Tq⟩ := trilin Q hQ
  obtain ⟨w, hw⟩ : ∃ w : Fin 10 → Fin 21 → ℝ, ∀ s, w s = ∑ a, y a • v a s := ⟨_, fun _ => rfl⟩
  simp only [← hw]
  have cub : ∀ x, T y x x x = ∑ s, (w s ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x) := by
    intro x
    rw [← Tq]
    simp only [hq, hw, Finset.mul_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
  have Tadd2 : ∀ y a b c d, T y a (b + d) c = T y a b c + T y a d c := by
    intro y a b c d; rw [T12, Tadd, T12 y b, T12 y d]
  have Tadd3 : ∀ y a b c d, T y a b (c + d) = T y a b c + T y a b d := by
    intro y a b c d; rw [T23, Tadd2, T23 y a c, T23 y a d]
  have key : ∀ d, 3 * T y d x x = ∑ s, ((x ⬝ᵥ A s *ᵥ x) * (w s ⬝ᵥ d) + 2 * (w s ⬝ᵥ x) * (d ⬝ᵥ A s *ᵥ x)) := by
    intro d
    have c1 := cub (x + d)
    have c2 := cub (x + d + d)
    have c3 := cub x
    have c4 := cub d
    have sy : ∀ s, d ⬝ᵥ A s *ᵥ x = x ⬝ᵥ A s *ᵥ d := by intro s; rw [← mv_sym (hA s), dotProduct_comm]
    have t1 : T y x d x = T y d x x := T12 _ _ _ _
    have t2 : T y x x d = T y d x x := by rw [T23, T12]
    have t3 : T y d x d = T y x d d := T12 _ _ _ _
    have t4 : T y d d x = T y x d d := by rw [T23, T12]
    have u : ∑ s, ((x ⬝ᵥ A s *ᵥ x) * (w s ⬝ᵥ d) + 2 * (w s ⬝ᵥ x) * (d ⬝ᵥ A s *ᵥ x)) =
        (1/2) * (4 * ∑ s, (w s ⬝ᵥ (x + d)) * ((x + d) ⬝ᵥ A s *ᵥ (x + d)) -
          ∑ s, (w s ⬝ᵥ (x + d + d)) * ((x + d + d) ⬝ᵥ A s *ᵥ (x + d + d)) -
          3 * ∑ s, (w s ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x) + 4 * ∑ s, (w s ⬝ᵥ d) * (d ⬝ᵥ A s *ᵥ d)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, sy]
      ring
    rw [u, ← c1, ← c2, ← c3, ← c4]
    simp only [Tadd, Tadd2, Tadd3, t1, t2, t3, t4]
    ring
  ext i
  have h := Tg y x (Pi.single i 1)
  rw [key] at h
  have h' : ∑ j, (Pi.single i 1 : Fin 21 → ℝ) j * (∑ a, y a * (3 * ∑ k, ∑ l, Q a j k l * x k * x l)) =
      ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k) := by
    rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply]
  rw [h'] at h
  rw [h, Finset.sum_apply]
  exact Finset.sum_congr rfl fun s _ => by simp

theorem ip {n : ℕ} (x y : Fin n → ℝ) : ⟪(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 y⟫ = x ⬝ᵥ y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

set_option maxHeartbeats 1600000 in
theorem conn (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (v : Fin 10 → Fin 10 → Fin 21 → ℝ) (y z : Fin 10 → ℝ)
    (g : (Fin 21 → ℝ) → Fin 21 → ℝ)
    (M : (Fin 10 → ℝ) → Matrix (Fin 21) (Fin 21) ℝ) (hM : ∀ y, M y = ∑ s, y s • A s)
    (hA : ∀ s, (A s).transpose = A s)
    (hg : ∀ x, g x = ∑ s, ((x ⬝ᵥ A s *ᵥ x) • (∑ a, y a • v a s) + (2 * ((∑ a, y a • v a s) ⬝ᵥ x)) • A s *ᵥ x))
    (M3 : ∀ y, M y * M y * M y = (y ⬝ᵥ y) • M y) (tr1 : ∀ s, (A s).trace = 0) (tr2 : (M y * M y).trace = 12)
    (g6 : ∀ x, (M y *ᵥ x) ⬝ᵥ g x = 0)
    (g7 : ∀ x, ((M y * M y) *ᵥ x) ⬝ᵥ g x = 2 * ∑ s, ((∑ a, y a • v a s) ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x))
    (g8 : ∀ x, (∑ s, y s * (x ⬝ᵥ A s *ᵥ x)) ^ 2 + (∑ i, g x i ^ 2) + 3 * (∑ s, (x ⬝ᵥ A s *ᵥ x) ^ 2) -
      4 * (∑ s, (x ⬝ᵥ A s *ᵥ x) * ((A s *ᵥ x) ⬝ᵥ ((M y * M y) *ᵥ x))) - 4 * (x ⬝ᵥ x) * (∑ i, (M y *ᵥ x) i ^ 2) +
      4 * (∑ s, ((A s *ᵥ x) ⬝ᵥ (M y *ᵥ x)) ^ 2) = 0)
    (hv : ∀ a s t, A s *ᵥ v a t + A t *ᵥ v a s = 0)
    (yy : y ⬝ᵥ y = 1) (zz : z ⬝ᵥ z = 1) (yz : y ⬝ᵥ z = 0) (ac : M y * M z + M z * M y = 0) (sq' : M z * M z = M y * M y)
    (h0 : ∑ s, y s • ∑ a, y a • v a s ≠ 0) :
    (∃ e : Fin 21 → ℝ, e ⬝ᵥ e = 1 ∧ ∀ s, A s *ᵥ e = 0) ∨
    ∃ x : Fin 21 → ℝ, x ⬝ᵥ x = 1 ∧ (∀ s, (A s *ᵥ x) ⬝ᵥ x = 0) ∧ ∀ s t, (A s *ᵥ x) ⬝ᵥ (A t *ᵥ x) = if s = t then 1 else 0 := by
  have sq : ∀ {m : ℕ} (w : Fin m → ℝ), ∑ i, w i ^ 2 = w ⬝ᵥ w := fun w => Finset.sum_congr rfl fun i _ => by ring
  have single : ∀ s, M (Pi.single s 1) = A s := by
    intro s; rw [hM, Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
  have Madd : ∀ y z, M (y + z) = M y + M z := by
    intro y z; simp only [hM, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have Msm : ∀ (c : ℝ) y, M (c • y) = c • M y := by
    intro c y; simp only [hM, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have MT : ∀ y, (M y).transpose = M y := by
    intro y; rw [hM, Matrix.transpose_sum]; exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, hA]
  let Me : EuclideanSpace ℝ (Fin 10) →ₗ[ℝ] EuclideanSpace ℝ (Fin 21) →ₗ[ℝ] EuclideanSpace ℝ (Fin 21) :=
    LinearMap.mk₂ ℝ (fun y x => WithLp.toLp 2 (M y.ofLp *ᵥ x.ofLp))
      (fun a b c => by rw [WithLp.ofLp_add, Madd, Matrix.add_mulVec, WithLp.toLp_add])
      (fun c a b => by rw [WithLp.ofLp_smul, Msm, Matrix.smul_mulVec, WithLp.toLp_smul])
      (fun a b c => by rw [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add])
      (fun c a b => by rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul])
  let w : (Fin 10 → ℝ) → (Fin 10 → ℝ) → Fin 21 → ℝ := fun y z => ∑ s, z s • ∑ a, y a • v a s
  have w1 : ∀ a b c, w (a + b) c = w a c + w b c := by
    intro a b c
    simp only [w, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  have w2 : ∀ (c : ℝ) a b, w (c • a) b = c • w a b := by
    intro c a b
    simp only [w, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by congr 1; ring
  have w3 : ∀ a b c, w a (b + c) = w a b + w a c := by
    intro a b c
    simp only [w, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have w4 : ∀ (c : ℝ) a b, w a (c • b) = c • w a b := by
    intro c a b
    simp only [w, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by congr 1; ring
  let Ve0 : EuclideanSpace ℝ (Fin 10) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10) →ₗ[ℝ] EuclideanSpace ℝ (Fin 21) :=
    LinearMap.mk₂ ℝ (fun y z => WithLp.toLp 2 (w y.ofLp z.ofLp))
      (fun a b c => by rw [WithLp.ofLp_add, w1, WithLp.toLp_add])
      (fun c a b => by rw [WithLp.ofLp_smul, w2, WithLp.toLp_smul])
      (fun a b c => by rw [WithLp.ofLp_add, w3, WithLp.toLp_add])
      (fun c a b => by rw [WithLp.ofLp_smul, w4, WithLp.toLp_smul])
  let Ve := Ve0 (WithLp.toLp 2 y)
  have Med : ∀ y x, Me y x = WithLp.toLp 2 (M y.ofLp *ᵥ x.ofLp) := fun _ _ => rfl
  have Ved : ∀ x, Ve x = WithLp.toLp 2 (w y x.ofLp) := fun _ => rfl
  let b := EuclideanSpace.basisFun (Fin 10) ℝ
  have bd : ∀ s, (b s).ofLp = Pi.single s 1 := by intro s; simp [b]
  have ip' : ∀ {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)), ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := fun x y => ip x.ofLp y.ofLp
  have symm : ∀ y (a c : Fin 21 → ℝ), (M y *ᵥ a) ⬝ᵥ c = a ⬝ᵥ (M y *ᵥ c) := by
    intro y a c
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, MT, dotProduct_comm]
  let Re : EuclideanSpace ℝ (Fin 21) →ₗ[ℝ] EuclideanSpace ℝ (Fin 21) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10) :=
    LinearMap.mk₂ ℝ (fun x x' => WithLp.toLp 2 (fun s => (A s *ᵥ x.ofLp) ⬝ᵥ x'.ofLp))
      (fun a b c => by ext s; simp [Matrix.mulVec_add, add_dotProduct])
      (fun c a b => by ext s; simp [Matrix.mulVec_smul, smul_dotProduct])
      (fun a b c => by ext s; simp [dotProduct_add])
      (fun c a b => by ext s; simp [dotProduct_smul])
  have Red : ∀ x x', Re x x' = WithLp.toLp 2 (fun s => (A s *ᵥ x.ofLp) ⬝ᵥ x'.ofLp) := fun _ _ => rfl
  let we : EuclideanSpace ℝ (Fin 21) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10) :=
    { toFun := fun x => WithLp.toLp 2 (fun s => (∑ a, y a • v a s) ⬝ᵥ x.ofLp)
      map_add' := fun a b => by ext s; simp [dotProduct_add]
      map_smul' := fun a b => by ext s; simp [dotProduct_smul] }
  have wed : ∀ x, we x = WithLp.toLp 2 (fun s => (∑ a, y a • v a s) ⬝ᵥ x.ofLp) := fun _ => rfl
  have Mdot : ∀ (c : Fin 10 → ℝ) (p q : Fin 21 → ℝ), (M c *ᵥ p) ⬝ᵥ q = ∑ s, c s * ((A s *ᵥ p) ⬝ᵥ q) := by
    intro c p q
    rw [hM, Matrix.sum_mulVec, sum_dotProduct]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mulVec, smul_dotProduct]; rfl
  have ge : ∀ x : EuclideanSpace ℝ (Fin 21), Ve (Re x x) + (2 : ℝ) • Me (we x) x = WithLp.toLp 2 (g x.ofLp) := by
    intro x
    rw [Ved, Med, Red, wed, ← WithLp.toLp_smul, ← WithLp.toLp_add, hg]
    congr 1
    show ∑ s, ((A s *ᵥ x.ofLp) ⬝ᵥ x.ofLp) • ∑ a, y a • v a s + (2 : ℝ) • (M (fun s => (∑ a, y a • v a s) ⬝ᵥ x.ofLp) *ᵥ x.ofLp) = _
    rw [hM, Matrix.sum_mulVec, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mulVec, smul_smul, dotProduct_comm x.ofLp]
  have d : Dat Me Re Ve we (WithLp.toLp 2 y) (WithLp.toLp 2 z) :=
    { hs := by intro y a c; rw [ip', ip']; exact symm _ _ _
      hc := by
        intro y z
        simp only [Med, ip', Matrix.mulVec_mulVec]
        rw [← mul_assoc, M3, Matrix.smul_mulVec, WithLp.toLp_smul]
      hv := by
        have key : ∀ a z : EuclideanSpace ℝ (Fin 10), M z.ofLp *ᵥ w a.ofLp z.ofLp = 0 := by
          intro a z
          have h : M z.ofLp *ᵥ w a.ofLp z.ofLp = 0 := by
            have h1 : ∀ c, ∑ s, ∑ t, (z.ofLp s * z.ofLp t) • (A s *ᵥ v c t) = 0 := by
              intro c
              have h2 : ∑ s, ∑ t, (z.ofLp s * z.ofLp t) • (A s *ᵥ v c t) = - ∑ s, ∑ t, (z.ofLp s * z.ofLp t) • (A s *ᵥ v c t) := by
                conv_lhs => rw [Finset.sum_comm]
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [eq_neg_of_add_eq_zero_left (hv c t s), smul_neg, mul_comm]
              funext i
              have := congrFun h2 i
              simp only [Pi.neg_apply] at this
              simp only [Pi.zero_apply]; linarith
            have h3 : M z.ofLp *ᵥ w a.ofLp z.ofLp = ∑ c, a.ofLp c • ∑ s, ∑ t, (z.ofLp s * z.ofLp t) • (A s *ᵥ v c t) := by
              have h4 : M z.ofLp *ᵥ w a.ofLp z.ofLp = ∑ t, z.ofLp t • ∑ c, a.ofLp c • ∑ s, z.ofLp s • (A s *ᵥ v c t) := by
                simp only [w, Matrix.mulVec_sum, Matrix.mulVec_smul]
                refine Finset.sum_congr rfl fun t _ => ?_
                refine congrArg _ (Finset.sum_congr rfl fun c _ => congrArg _ ?_)
                rw [hM, Matrix.sum_mulVec]
                exact Finset.sum_congr rfl fun s _ => Matrix.smul_mulVec _ _ _
              rw [h4]
              simp only [Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by congr 1; ring
            rw [h3]
            exact Finset.sum_eq_zero fun c _ => by rw [h1, smul_zero]
          exact h
        intro z
        rw [Med, Ved]
        show WithLp.toLp 2 (M z.ofLp *ᵥ w y z.ofLp) = 0
        rw [key (WithLp.toLp 2 y) z]; rfl
      hR := by
        intro x x' a
        rw [Red, Med, ip', ip', Mdot]
        exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      hw := by
        intro x a
        rw [wed, Ved, ip', ip']
        show ∑ s, ((∑ a, y a • v a s) ⬝ᵥ x.ofLp) * a.ofLp s = x.ofLp ⬝ᵥ ∑ s, a.ofLp s • ∑ c, y c • v c s
        rw [dotProduct_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_smul, dotProduct_comm x.ofLp, mul_comm]; rfl
      yy := by rw [ip, yy]
      zz := by rw [ip, zz]
      yz := by rw [ip, yz]
      ac := by
        intro x
        simp only [Med, Matrix.mulVec_mulVec]
        rw [eq_neg_of_add_eq_zero_left ac, Matrix.neg_mulVec]; rfl
      sq := by
        intro x
        simp only [Med, Matrix.mulVec_mulVec]
        rw [sq']
      o1 := by intro x; rw [ge, Med, ip]; exact g6 _
      o2 := by
        intro x
        have a1 : Me (WithLp.toLp 2 y) (Me (WithLp.toLp 2 y) x) = WithLp.toLp 2 ((M y * M y) *ᵥ x.ofLp) := by
          simp only [Med, Matrix.mulVec_mulVec]
        have a2 : ⟪Me (we x) x, x⟫ = ∑ s, ((∑ a, y a • v a s) ⬝ᵥ x.ofLp) * (x.ofLp ⬝ᵥ A s *ᵥ x.ofLp) := by
          rw [Med, ip', Mdot]
          exact Finset.sum_congr rfl fun s _ => by rw [wed, dotProduct_comm x.ofLp]
        rw [ge, a1, a2, ip]; exact g7 _
      o3 := by
        intro x
        have h := g8 x.ofLp
        rw [sq (g x.ofLp), sq (M y *ᵥ x.ofLp)] at h
        rw [ge]
        simp only [Med, Red, ip', Mdot, Matrix.mulVec_mulVec]
        have e1 : ∀ s, x.ofLp ⬝ᵥ A s *ᵥ x.ofLp = (A s *ᵥ x.ofLp) ⬝ᵥ x.ofLp := fun s => dotProduct_comm _ _
        simp only [e1, sq (fun s => (A s *ᵥ x.ofLp) ⬝ᵥ x.ofLp), sq (fun s => (A s *ᵥ x.ofLp) ⬝ᵥ M y *ᵥ x.ofLp)] at h
        rw [← Mdot y (x.ofLp) (M y *ᵥ x.ofLp)]
        exact h }
  have f0 : Ve (WithLp.toLp 2 y) ≠ 0 := by
    rw [Ved]; intro h
    exact h0 (congrArg WithLp.ofLp h)
  have dim : finrank ℝ (LinearMap.ker (Me (WithLp.toLp 2 y) - LinearMap.id)) = 6 := by
    let Y := Me (WithLp.toLp 2 y)
    have Yd : ∀ x, Y x = WithLp.toLp 2 (M y *ᵥ x.ofLp) := fun _ => rfl
    have Y3 : ∀ x, Y (Y (Y x)) = Y x := fun x => by rw [d.hc, d.yy, one_smul]
    have mm : ∀ x, x ∈ LinearMap.ker (Y - LinearMap.id) ↔ Y x = x := by
      intro x; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
    have pr : LinearMap.IsProj (LinearMap.ker (Y - LinearMap.id)) ((1 / 2 : ℝ) • (Y ∘ₗ Y + Y)) := by
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · rw [mm]
        show Y ((1 / 2 : ℝ) • (Y (Y x) + Y x)) = (1 / 2 : ℝ) • (Y (Y x) + Y x)
        rw [map_smul, map_add, Y3, add_comm]
      · show (1 / 2 : ℝ) • (Y (Y x) + Y x) = x
        rw [mm] at hx; rw [hx, hx]; module
    have t := pr.trace
    have tY : ∀ (T : EuclideanSpace ℝ (Fin 21) →ₗ[ℝ] EuclideanSpace ℝ (Fin 21)) (N : Matrix (Fin 21) (Fin 21) ℝ),
        (∀ x, T x = WithLp.toLp 2 (N *ᵥ x.ofLp)) → LinearMap.trace ℝ _ T = N.trace := by
      intro T N h
      rw [LinearMap.trace_eq_sum_inner T (EuclideanSpace.basisFun (Fin 21) ℝ), Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h, ip']; simp
    rw [map_smul, map_add, tY (Y ∘ₗ Y) (M y * M y) (fun x => by
      rw [LinearMap.comp_apply, Yd, Yd, Matrix.mulVec_mulVec]), tY Y (M y) Yd, tr2,
      show (M y).trace = 0 by rw [hM, Matrix.trace_sum]; exact Finset.sum_eq_zero fun s _ => by rw [Matrix.trace_smul, tr1, smul_zero]] at t
    have : ((finrank ℝ (LinearMap.ker (Y - LinearMap.id)) : ℕ) : ℝ) = (6 : ℕ) := by rw [← t, smul_eq_mul]; norm_num
    exact_mod_cast this
  rcases d.fin f0 dim with ⟨e, e1, e2⟩ | ⟨X, X1, X2⟩
  · left
    refine ⟨e.ofLp, by rw [← ip', e1], fun s => ?_⟩
    have := e2 (b s)
    rw [Med, bd, single] at this
    exact congrArg WithLp.ofLp this
  · right
    refine ⟨X.ofLp, by rw [← ip', X1], fun s => ?_, fun s t => ?_⟩
    · have := (X2 (b s)).1
      rw [ip', Med, bd, single] at this; exact this
    · have p := (X2 (b s + b t)).2
      have p1 := (X2 (b s)).2
      have p2 := (X2 (b t)).2
      simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right] at p
      rw [real_inner_comm (Me (b s) X) (Me (b t) X), real_inner_comm (b s) (b t)] at p
      have p3 : ⟪Me (b s) X, Me (b t) X⟫ = ⟪b s, b t⟫ := by linarith
      rw [orthonormal_iff_ite.1 b.orthonormal, ip', Med, Med, bd, bd, single, single] at p3
      exact p3
end fin

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1

open scoped Matrix

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A Q v y z p q g M dy dp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6
  have pp : ∀ s (x : Fin 21 → ℝ), p s x = x ⬝ᵥ A s *ᵥ x := by
    intro s x
    simp only [p, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have b1' : dy y y = 1 := b1
  refine OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1.conn A v y z (g y) M (fun _ => rfl) a1 (fun x => ?_) a3 a4 (by have h := a5 y; rw [b1', mul_one] at h; exact h)
    (a6 y) (fun x => ?_) (fun x => ?_) a12 b1 b2 b3 b4 b5 (fun h => b6 ?_)
  · refine OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1.grad A Q v a1 a2 (fun a x => ?_) y x
    have := a11 a x
    simp only [pp] at this
    exact this
  · have h := a7 y x
    rw [b1', mul_one] at h
    refine h.trans (congrArg (fun t => 2 * t) ?_)
    have e : ∀ a, y a * q a x = ∑ s, y a * ((v a s ⬝ᵥ x) * (x ⬝ᵥ A s *ᵥ x)) := by
      intro a; rw [a11 a x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [pp]; rfl
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_dotProduct, smul_eq_mul]; ring
  · have h := a8 y x
    rw [b1'] at h
    simp only [pp] at h
    rw [mul_one] at h
    exact h
  · rw [← h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]
