import OMAStatements.S_mo_433468
import Mathlib

/-! As in the previous proof, the sum over an orthonormal tangent frame comes from completing it with `ν` to an orthogonal matrix `M`. New: `dot` is
Mathlib's `dotProduct` by definition, so its `smul` and `add` rules replace the lemmas on sums, and `|Dν (u, w)|² = (q²|u|² + p²|w|²)/g² - g² d²`
holds for every `(u, w)`, tangent or not. The Hardy type inequality is `sub_le_integral_of_hasDeriv_right_of_le` for `-2 r^(m-1) φ²`. The Jacobi
fields and the linearized operator are computed by `simp` with the derivative rules. -/

open OMA.S_mo_433468 Matrix Finset Real intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_433468.main := by
  refine (fun p1 => ⟨p1, ?_, ?_, ?_, ?_, ?_, ?_⟩) ?_
  · intro p q hp hq x y h ν r g
    have P : (0 : ℝ) < p := by positivity
    have Q : (0 : ℝ) < q := by positivity
    have S {n} (z : Fin n → ℝ) : normSq z = z ⬝ᵥ z := by simp [dotProduct, normSq, sq]
    have T {n} (z u : Fin n → ℝ) : dot z u = z ⬝ᵥ u := rfl
    have G : g ^ 2 = q ^ 2 * normSq x + p ^ 2 * normSq y := sq_sqrt (by unfold normSq; positivity)
    have R : g = √(p * q) * r := (congrArg sqrt (by linear_combination (q - p) * h.1)).trans (sqrt_mul (by positivity) _)
    have r0 : 0 < r := sqrt_pos.2 h.2
    have g0 : 0 < g := by rw [R]; positivity
    obtain ⟨X, Y⟩ : x ⬝ᵥ x = g ^ 2 / (q * (p + q)) ∧ y ⬝ᵥ y = g ^ 2 / (p * (p + q)) := by constructor <;> rw [G, ← S] <;> field_simp <;> grind [h.1]
    have r2 : r ^ 2 = g ^ 2 / (p * q) := by rw [R, mul_pow, sq_sqrt (show (0 : ℝ) ≤ p * q by positivity)]; field_simp
    let d u w := q ^ 2 / g ^ 3 * x ⬝ᵥ u + p ^ 2 / g ^ 3 * y ⬝ᵥ w
    have N1 : ν.1 = (q / g) • x := by ext; simp [ν, lawsonNormal, g]; ring
    have N2 : ν.2 = (-p / g) • y := by ext; simp [ν, lawsonNormal, g]; ring
    have D1 u w : (lawsonDNormal x u y w).1 = (q / g) • u - (q * d u w) • x := by ext; simp [lawsonDNormal, d, g, T]; ring
    have D2 u w : (lawsonDNormal x u y w).2 = (-p / g) • w + (p * d u w) • y := by ext; simp [lawsonDNormal, d, g, T]; ring
    have n1 : ∑ i, ν.1 i ^ 2 = q / (p + q) := (S _).trans (by simp [N1, X]; field_simp)
    have n2 : ∑ i, ν.2 i ^ 2 = p / (p + q) := (S _).trans (by simp [N2, Y]; field_simp)
    have n : normSq ν.1 + normSq ν.2 = 1 := by rw [normSq, normSq, n1, n2]; grind
    refine ⟨n, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have A {n} (c : ℝ) (z : Fin n → ℝ) : ∑ i, c * z i * z i = c * z ⬝ᵥ z := by simp [dotProduct, mul_sum, mul_assoc]
      simp [D1, D2, d, sum_add_distrib, ← mul_assoc, A, X, Y]
      field_simp
      ring
    · ext <;> simp [D1, D2, d, X, Y] <;> field_simp <;> ring
    · intro u i
      rw [T] at i
      have : √q / √p / r = q / g := by
        rw [R, sqrt_mul P.le]
        field_simp
        rw [sq_sqrt Q.le]
      ext <;> simp [D1, D2, d, i, this]
    · intro w i
      rw [T] at i
      have : √p / √q / r = p / g := by
        rw [R, sqrt_mul P.le]
        field_simp
        rw [sq_sqrt P.le]
      ext <;> simp [D1, D2, d, i, neg_div, this]
    · intro u w _
      simp [T, N1, N2, D1, D2, d, X, Y]
      field_simp
      ring
    · intro e he
      have K u w : normSq (lawsonDNormal x u y w).1 + normSq (lawsonDNormal x u y w).2 = q ^ 2 / g ^ 2 * normSq u + p ^ 2 / g ^ 2 * normSq w - g ^ 2 * d u w ^ 2 := by
        simp [S, D1, D2, d, X, Y, dotProduct_comm _ x, dotProduct_comm _ y]
        field_simp
        ring
      let M : Matrix (Fin (p + q + 1) ⊕ Unit) (Fin (p + 1) ⊕ Fin (q + 1)) ℝ := of (Sum.elim (fun k ↦ Sum.elim (e k).1 (e k).2) fun _ ↦ Sum.elim ν.1 ν.2)
      have O k : ν.1 ⬝ᵥ (e k).1 + ν.2 ⬝ᵥ (e k).2 = 0 := by
        have : q * x ⬝ᵥ (e k).1 = p * y ⬝ᵥ (e k).2 := he.1 k
        simp [N1, N2]
        grind
      have A : M * Mᵀ = 1 := by
        ext (k | _) (l | _) <;> simp [M, mul_apply, one_apply]
        exacts [he.2 k l, by simpa [dotProduct, mul_comm] using O k, O l, by simpa [normSq, sq] using n]
      have H a b : ∑ k, (a ⬝ᵥ (e k).1 + b ⬝ᵥ (e k).2) ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b - (a ⬝ᵥ ν.1 + b ⬝ᵥ ν.2) ^ 2 := by
        have : M *ᵥ Sum.elim a b ⬝ᵥ M *ᵥ Sum.elim a b = Sum.elim a b ⬝ᵥ Sum.elim a b := by
          rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, (mul_eq_one_comm_of_card_eq _ _ _ (by simp; omega)).1 A, one_mulVec]
        rw [dotProduct, Fintype.sum_sum_type] at this
        exact eq_sub_of_add_eq (by simpa [M, mulVec, dotProduct_comm _ a, dotProduct_comm _ b, ← sq] using this)
      have s1 : ∑ k, normSq (e k).1 = ∑ i, (1 - ν.1 i ^ 2) := sum_comm.trans (sum_congr rfl fun i _ ↦ by simpa using H (Pi.single i 1) 0)
      have s2 : ∑ k, normSq (e k).2 = ∑ i, (1 - ν.2 i ^ 2) := sum_comm.trans (sum_congr rfl fun i _ ↦ by simpa using H 0 (Pi.single i 1))
      have s3 := H ((q ^ 2 / g ^ 3) • x) ((p ^ 2 / g ^ 3) • y)
      simp only [smul_dotProduct, dotProduct_smul, N1, N2, X, Y, smul_eq_mul] at s3
      simp only [K, sum_sub_distrib, sum_add_distrib, ← mul_sum, s1, s2, d, s3, n1, n2, r2]
      simp
      field_simp
      ring
  · intro p q h k
    have : (2 : ℝ) ≤ p + q := mod_cast add_le_add h k
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_contra! j
      have : (p + q : ℝ) ≤ 5 := mod_cast Nat.le_of_lt_succ j
      nlinarith
    · have : (6 : ℝ) ≤ p + q := mod_cast i
      nlinarith
  · intro m k a b φ i j d u v
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
    have c := d.continuous
    have e := d.continuous_deriv le_rfl
    have := sub_le_integral_of_hasDeriv_right_of_le (g := fun r ↦ -2 * (r ^ (n + 5) * φ r ^ 2)) j.le (by fun_prop)
      (fun r _ ↦ (((hasDerivAt_pow (n + 5) r).mul ((d.differentiable one_ne_zero r).hasDerivAt.pow 2)).const_mul (-2)).hasDerivWithinAt)
      (φ := fun r ↦ (deriv φ r ^ 2 - (n + 6 : ℕ) / r ^ 2 * φ r ^ 2) * r ^ (n + 6)) (ContinuousOn.integrableOn_Icc ?_) fun r t ↦ ?_
    · simpa [u, v] using this
    · have : ∀ r ∈ Set.Icc a b, r ^ 2 ≠ 0 := fun r h ↦ pow_ne_zero _ (i.trans_le h.1).ne'
      fun_prop (disch := assumption)
    · have o : 0 < r := i.trans t.1
      have : 0 ≤ r ^ (n + 4) * ((r * deriv φ r + 2 * φ r) ^ 2 + n * φ r ^ 2) := by positivity
      simp
      field_simp
      linear_combination r ^ 2 * this
  · intro x y h
    obtain ⟨u, -, v, -, -, -, -, w⟩ := p1 3 3 (by simp) (by simp) x y h
    exact ⟨by simpa using u, by simpa using v, fun e i ↦ (w e i).trans (by norm_num)⟩
  · exact Set.infinite_of_injective_forall_mem (f := fun z : ℝ ↦ (0, 0, z)) (fun _ _ h ↦ by simpa using h) fun _ ↦ by simp
  · intro r z h L
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [L, deriv_const_mul_field, deriv_mul_const_field, deriv_zpow, deriv_const, deriv_id''] <;> norm_num <;> field_simp <;> ring_nf
  · intro r u ur uz urr urz uzz h
    refine (DifferentiableAt.hasDerivAt ?_).congr_deriv ?_
    · unfold cylEL
      fun_prop (disch := simp)
    · simp (disch := first | fun_prop (disch := simp) | simp) [cylEL, deriv_fun_div]
      field_simp
      ring_nf
