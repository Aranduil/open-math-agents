import OMAStatements.S_mo_483772_c2

-- Problem: Polynomial discriminant equation, every factorization over ℂ is a binary cone (MathOverflow 483772)
-- Upstream: open-math-agents statements/mo-483772-c2.lean (declaration OMA.S_mo_483772_c2.main)
-- Credit: @Qnia28
-- On the hyperplane L₀ = 0 the quadratic form A is a square, so A and B have a common codimension two zero space
-- there. Every common zero p on L₀ = 0 is a vertex: comparing degrees in t of 4A³ + 27B² and ∏ Lᵢ at x + tp shows
-- that A, B and all Lᵢ are invariant under translation by p. So everything depends on L₀ and L₁ only.
open Polynomial in
theorem deg_le (u v : Fin 6 → ℂ) (hu : ∀ i, u i ≠ 0) (f : ℂ[X])
    (h : ∀ t, ∏ i, (u i + t * v i) = f.eval t) :
    (Finset.univ.filter fun i => v i ≠ 0).card ≤ f.natDegree := by
  have hf : f = ∏ i, (C (v i) * X + C (u i)) := by
    apply Polynomial.funext
    intro t
    rw [← h, eval_prod]
    exact Finset.prod_congr rfl fun i _ => by simp; ring
  have hne : ∀ i, C (v i) * X + C (u i) ≠ 0 := by
    intro i h0
    have := congrArg (eval 0) h0
    simp [hu i] at this
  rw [hf, natDegree_prod _ _ fun i _ => hne i, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hv
  · rw [natDegree_linear hv]
  · exact Nat.zero_le _

theorem coeffs {a0 a1 b0 b1 b2 : ℂ}
    (h : ∀ t : ℂ, 4 * (a0 + a1 * t) ^ 3 + 27 * (b0 + b1 * t + b2 * t ^ 2) ^ 2 = 0) :
    a1 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  have e2 : b2 = 0 := by
    have : b2 ^ 2 = 0 := by
      linear_combination (h3 + h4 - 4 * h1 - 4 * h2 + 6 * h0) / (24 * 27)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  subst e2
  have e1 : a1 = 0 := by
    have : a1 ^ 3 = 0 := by linear_combination (h3 - h4 - 2 * h1 + 2 * h2) / (12 * 4)
    exact pow_eq_zero_iff three_ne_zero |>.1 this
  subst e1
  have e3 : b1 = 0 := by
    have : b1 ^ 2 = 0 := by linear_combination (h1 + h2 - 2 * h0) / (2 * 27)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  exact ⟨rfl, e3, rfl⟩

open Polynomial in
theorem disc {a0 a1 a2 b0 b1 b2 b3 : ℂ}
    (h : ∀ t : ℂ, 4 * (a0 + a1 * t + a2 * t ^ 2) ^ 3 +
      27 * (b0 + b1 * t + b2 * t ^ 2 + b3 * t ^ 3) ^ 2 = 0) : a1 ^ 2 = 4 * a0 * a2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ[X], a = C a2 * X ^ 2 + C a1 * X + C a0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ[X], b = C b3 * X ^ 3 + C b2 * X ^ 2 + C b1 * X + C b0 := ⟨_, rfl⟩
  have c0 : a.coeff 0 = a0 := by simp [ha, coeff_X, coeff_C]
  have c1 : a.coeff 1 = a1 := by simp [ha, coeff_X, coeff_C]
  have c2 : a.coeff 2 = a2 := by simp [ha, coeff_X, coeff_C]
  have hab : b ^ 2 = a ^ 2 * (C (-4 / 27) * a) := by
    apply Polynomial.funext
    intro t
    simp only [ha, hb, eval_pow, eval_mul, eval_add, eval_C, eval_X]
    linear_combination (h t) / 27
  by_cases h0 : a = 0
  · rw [h0] at c0 c1 c2
    simp only [coeff_zero] at c0 c1 c2
    rw [← c0, ← c1]; ring
  obtain ⟨r, hr⟩ : a ∣ b := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨_, hab⟩
  have har : a = C (-27 / 4) * r ^ 2 := by
    have h1 : a ^ 2 * (C (-4 / 27) * a) = a ^ 2 * r ^ 2 := by rw [← hab, hr]; ring
    have h2 := mul_left_cancel₀ (pow_ne_zero 2 h0) h1
    rw [← h2, ← mul_assoc, ← C_mul]
    norm_num
  have hd : r.natDegree ≤ 1 := by
    have h1 : a.natDegree ≤ 2 := by rw [ha]; compute_degree
    rw [har, natDegree_C_mul (by norm_num), natDegree_pow] at h1
    omega
  obtain ⟨r1, r0, hr'⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  have hx : a = C (-27 / 4 * r1 ^ 2) * X ^ 2 + C (-27 / 4 * (2 * r1 * r0)) * X +
      C (-27 / 4 * r0 ^ 2) := by
    rw [har, hr']; simp only [C_mul, C_pow, map_ofNat]; ring
  have d0 : a.coeff 0 = -27 / 4 * r0 ^ 2 := by rw [hx]; simp [coeff_X, coeff_C, -map_mul, -C_mul]
  have d1 : a.coeff 1 = -27 / 4 * (2 * r1 * r0) := by rw [hx]; simp [coeff_X, coeff_C, -map_mul, -C_mul]
  have d2 : a.coeff 2 = -27 / 4 * r1 ^ 2 := by rw [hx]; simp [coeff_X, coeff_C, -map_mul, -C_mul]
  rw [← c0, ← c1, ← c2, d0, d1, d2]; ring

section
variable {E : Type} [AddCommGroup E] [Module ℂ E]

theorem prop_of_ker {l m : E →ₗ[ℂ] ℂ} (h : ∀ x, l x = 0 → m x = 0) : ∃ c : ℂ, m = c • l := by
  by_cases hl : ∀ x, l x = 0
  · exact ⟨0, by ext x; simp [h x (hl x)]⟩
  · push Not at hl
    obtain ⟨u, hu⟩ := hl
    refine ⟨m u / l u, ?_⟩
    ext x
    have := h (x - (l x / l u) • u) (by simp [hu])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this, LinearMap.smul_apply, smul_eq_mul]; ring

variable (S : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (T : E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (l : Fin 6 → E →ₗ[ℂ] ℂ)
  (hD : ∀ x, 4 * (S x x) ^ 3 + 27 * (T x x x) ^ 2 = ∏ i, l i x)
  (hl : ∀ i j, i ≠ j → ∀ c : ℂ, l i ≠ c • l j)
  (hg : ∃ x, ∀ i, l i x ≠ 0)
include hD hl hg

theorem sep {i j : Fin 6} (hij : i ≠ j) : ∃ x, l i x = 1 ∧ l j x = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨c, hc⟩ := prop_of_ker (l := l j) (m := l i) (by
    intro x hx
    by_contra h0
    exact hc ((l i x)⁻¹ • x) (by simp [h0]) (by simp [hx]))
  exact hl i j hij c hc

theorem lin_zero {i j : Fin 6} (hij : i ≠ j) (m : E →ₗ[ℂ] ℂ) (h1 : ∀ x, l i x = 0 → m x = 0)
    (h2 : ∀ x, l j x = 0 → m x = 0) : ∀ x, m x = 0 := by
  obtain ⟨c, rfl⟩ := prop_of_ker h1
  obtain ⟨u, hu1, hu2⟩ := sep S T l hD hl hg hij
  have := h2 u hu2
  simp only [LinearMap.smul_apply, smul_eq_mul, hu1, mul_one] at this
  intro x; simp [this]

theorem quad_zero {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (R : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (h1 : ∀ x, l i x = 0 → R x x = 0)
    (h2 : ∀ x, l j x = 0 → R x x = 0) (h3 : ∀ x, l k x = 0 → R x x = 0) : ∀ x, R x x = 0 := by
  obtain ⟨e, he1, he2⟩ := sep S T l hD hl hg hij
  obtain ⟨f, hf1, hf2⟩ := sep S T l hD hl hg hij.symm
  have key : ∀ x, R x x = (R e f + R f e) * (l i x * l j x) := by
    intro x
    obtain ⟨v, hv⟩ : ∃ v, v = x - l i x • e - l j x • f := ⟨_, rfl⟩
    have hx : x = l i x • e + l j x • f + v := by rw [hv]; abel
    have v1 : l i v = 0 := by simp [hv, he1, hf2]
    have v2 : l j v = 0 := by simp [hv, he2, hf1]
    generalize l i x = α at *
    generalize l j x = β at *
    have q1 := h2 (α • e + v) (by simp [he2, v2])
    have q2 := h1 (β • f + v) (by simp [hf2, v1])
    have q3 := h1 v v1
    rw [hx]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at q1 q2 ⊢
    linear_combination q1 + q2 - q3
  obtain ⟨u, hu1, hu2⟩ := sep S T l hD hl hg hik
  obtain ⟨w, hw1, hw2⟩ := sep S T l hD hl hg hjk
  have : ∃ y, l k y = 0 ∧ l i y ≠ 0 ∧ l j y ≠ 0 := by
    by_cases c1 : l j u = 0
    · by_cases c2 : l i w = 0
      · exact ⟨u + w, by simp [hu2, hw2], by simp [hu1, c2], by simp [hw1, c1]⟩
      · exact ⟨w, hw2, c2, by simp [hw1]⟩
    · exact ⟨u, hu2, by simp [hu1], c1⟩
  obtain ⟨y, y1, y2, y3⟩ := this
  have h0 := h3 y y1
  rw [key, mul_eq_zero, or_iff_left (mul_ne_zero y2 y3)] at h0
  intro x; rw [key, h0, zero_mul]

open Polynomial in
theorem vertex (p : E) (hS : S p p = 0) (hT : T p p p = 0) (h0 : l 0 p = 0) :
    (∀ i, l i p = 0) ∧ (∀ x, S (x + p) (x + p) = S x x) ∧
      ∀ x, T (x + p) (x + p) (x + p) = T x x x := by
  let a1 : E →ₗ[ℂ] ℂ := S p + S.flip p
  let b2 : E →ₗ[ℂ] ℂ := T p p + (T p).flip p + (T.flip p).flip p
  let R : E →ₗ[ℂ] E →ₗ[ℂ] ℂ := T p + T.flip p + (T.compr₂ (LinearMap.applyₗ p))
  have eS : ∀ x (t : ℂ), S (x + t • p) (x + t • p) = S x x + a1 x * t := by
    intro x t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, a1,
      LinearMap.flip_apply, hS]
    ring
  have eT : ∀ x (t : ℂ), T (x + t • p) (x + t • p) (x + t • p) =
      T x x x + R x x * t + b2 x * t ^ 2 := by
    intro x t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, b2, R,
      LinearMap.flip_apply, hT, LinearMap.compr₂_apply, LinearMap.applyₗ_apply_apply]
    ring
  have eD : ∀ x (t : ℂ), 4 * (S x x + a1 x * t) ^ 3 + 27 * (T x x x + R x x * t + b2 x * t ^ 2) ^ 2 =
      ∏ i, (l i x + t * l i p) := by
    intro x t
    rw [← eS, ← eT, hD]
    exact Finset.prod_congr rfl fun i _ => by simp
  have van : ∀ i, l i p = 0 → ∀ x, l i x = 0 → a1 x = 0 ∧ R x x = 0 ∧ b2 x = 0 := by
    intro i hi x hx
    apply coeffs (a0 := S x x) (b0 := T x x x)
    intro t
    rw [eD]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hx]; ring)
  obtain ⟨z, hz⟩ := hg
  have hg : ∃ x, ∀ i, l i x ≠ 0 := ⟨z, hz⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
    (fun i => l i p ≠ 0)
  simp only [not_not, Finset.card_univ, Fintype.card_fin] at hsplit
  have n1 := deg_le (fun i => l i z) (fun i => l i p) hz
    (C 4 * (C (S z z) + C (a1 z) * X) ^ 3 + C 27 * (C (T z z z) + C (R z z) * X + C (b2 z) * X ^ 2) ^ 2)
    (by intro t; rw [← eD]; simp)
  have n1' : (C 4 * (C (S z z) + C (a1 z) * X) ^ 3 +
      C 27 * (C (T z z z) + C (R z z) * X + C (b2 z) * X ^ 2) ^ 2).natDegree ≤ 4 := by
    compute_degree
  have hj : ∃ j ∈ Finset.univ.filter (fun i => l i p = 0), j ≠ 0 :=
    Finset.exists_mem_ne (by omega) 0
  obtain ⟨j, hj, hj0⟩ := hj
  have hj : l j p = 0 := (Finset.mem_filter.1 hj).2
  have za : ∀ x, a1 x = 0 := lin_zero S T l hD hl hg hj0.symm a1
    (fun x hx => (van 0 h0 x hx).1) (fun x hx => (van j hj x hx).1)
  have zb : ∀ x, b2 x = 0 := lin_zero S T l hD hl hg hj0.symm b2
    (fun x hx => (van 0 h0 x hx).2.2) (fun x hx => (van j hj x hx).2.2)
  have n2 := deg_le (fun i => l i z) (fun i => l i p) hz
    (C 4 * (C (S z z)) ^ 3 + C 27 * (C (T z z z) + C (R z z) * X) ^ 2)
    (by intro t; rw [← eD]; simp [za, zb])
  have n2' : (C 4 * (C (S z z)) ^ 3 + C 27 * (C (T z z z) + C (R z z) * X) ^ 2).natDegree ≤ 2 := by
    compute_degree
  have hk : ∃ k ∈ Finset.univ.filter (fun i => l i p = 0), k ∉ ({0, j} : Finset (Fin 6)) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have := Finset.card_le_two (a := (0 : Fin 6)) (b := j)
    omega
  obtain ⟨k, hk, hk0⟩ := hk
  have hk : l k p = 0 := (Finset.mem_filter.1 hk).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk0
  have zR : ∀ x, R x x = 0 := quad_zero S T l hD hl hg hj0.symm (Ne.symm hk0.1) (Ne.symm hk0.2) R
    (fun x hx => (van 0 h0 x hx).2.1) (fun x hx => (van j hj x hx).2.1)
    (fun x hx => (van k hk x hx).2.1)
  have n3 := deg_le (fun i => l i z) (fun i => l i p) hz (C (4 * S z z ^ 3 + 27 * T z z z ^ 2))
    (by intro t; rw [← eD]; simp [za, zb, zR])
  rw [natDegree_C, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at n3
  refine ⟨fun i => not_not.1 (n3 (Finset.mem_univ i)), fun x => ?_, fun x => ?_⟩
  · have := eS x 1
    rwa [one_smul, za, zero_mul, add_zero] at this
  · have := eT x 1
    rwa [one_smul, zb, zR, zero_mul, zero_mul, add_zero, add_zero] at this

theorem cone (p : E) (h0 : l 0 p = 0) (h1 : l 1 p = 0) :
    (∀ i, l i p = 0) ∧ (∀ x, S (x + p) (x + p) = S x x) ∧
      ∀ x, T (x + p) (x + p) (x + p) = T x x x := by
  have h27 : ∀ q, l 0 q = 0 → S q q = 0 → T q q q = 0 := by
    intro q hq hs
    have := hD q
    rw [hs, Finset.prod_eq_zero (Finset.mem_univ 0) hq] at this
    have h2 : (T q q q) ^ 2 = 0 := by linear_combination this / 27
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have hd : ∀ u v, l 0 u = 0 → l 0 v = 0 → (S u v + S v u) ^ 2 = 4 * S u u * S v v := by
    intro u v hu hv
    apply disc (b0 := T u u u) (b1 := T u u v + T u v u + T v u u)
      (b2 := T u v v + T v u v + T v v u) (b3 := T v v v)
    intro t
    have := hD (u + t • v)
    rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hu, hv])] at this
    rw [← this]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  by_cases hw : ∀ w, l 0 w = 0 → S w w = 0
  · exact vertex S T l hD hl hg p (hw p h0) (h27 p h0 (hw p h0)) h0
  push Not at hw
  obtain ⟨w, hw0, hw⟩ := hw
  let g : E →ₗ[ℂ] ℂ := S w + S.flip w
  have hgz : ∀ q, l 0 q = 0 → g q = 0 → S q q = 0 := by
    intro q hq hgq
    have := hd w q hw0 hq
    rw [show S w q + S q w = g q from rfl, hgq] at this
    have h2 : S w w * S q q = 0 := by linear_combination -this / 4
    exact (mul_eq_zero.1 h2).resolve_left hw
  have hsub : ∀ q, l 0 q = 0 → g q = 0 → l 1 q = 0 := fun q hq hgq =>
    (vertex S T l hD hl hg q (hgz q hq hgq) (h27 q hq (hgz q hq hgq)) hq).1 1
  have hgw : g w ≠ 0 := by
    change S w w + S w w ≠ 0
    rw [← two_mul]; exact mul_ne_zero two_ne_zero hw
  have hl1w : l 1 w ≠ 0 := by
    intro hc
    obtain ⟨u, hu1, hu2⟩ := sep S T l hD hl hg (i := 1) (j := 0) (by decide)
    have := hsub (u - (g u / g w) • w) (by simp [hu2, hw0]) (by simp [hgw])
    simp [hu1, hc] at this
  have hgp : g p = 0 := by
    have := hsub (p - (g p / g w) • w) (by simp [h0, hw0]) (by simp [hgw])
    simpa [h1, hl1w, hgw] using this
  exact vertex S T l hD hl hg p (hgz p h0 hgp) (h27 p h0 (hgz p h0 hgp)) h0
end

theorem hstep {n : ℕ} {P : MvPolynomial (Fin 4) ℂ} (hP : P.IsHomogeneous (n + 1)) :
    ∃ Q : Fin 4 → MvPolynomial (Fin 4) ℂ, (∀ i, (Q i).IsHomogeneous n) ∧
      ∀ x, MvPolynomial.eval x P = ∑ i, x i * MvPolynomial.eval x (Q i) := by
  refine ⟨fun i => MvPolynomial.C ((n + 1 : ℂ)⁻¹) * MvPolynomial.pderiv i P, fun i => ?_, fun x => ?_⟩
  · have h1 := (MvPolynomial.isHomogeneous_C (Fin 4) ((n + 1 : ℂ)⁻¹)).mul (hP.pderiv (i := i))
    simpa using h1
  · have h1 := congrArg (MvPolynomial.eval x) hP.sum_X_mul_pderiv
    simp only [map_sum, map_mul, MvPolynomial.eval_X, map_nsmul, nsmul_eq_mul, MvPolynomial.eval_C] at h1 ⊢
    have h0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast at h1
    rw [map_add, map_natCast, map_one] at h1
    have h2 : ∀ i, x i * ((n + 1 : ℂ)⁻¹ * MvPolynomial.eval x (MvPolynomial.pderiv i P)) =
      (n + 1 : ℂ)⁻¹ * (x i * MvPolynomial.eval x (MvPolynomial.pderiv i P)) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, h1, ← mul_assoc,
      inv_mul_cancel₀ h0, one_mul]

theorem hom1 {P : MvPolynomial (Fin 4) ℂ} (hP : P.IsHomogeneous 1) :
    ∃ l : (Fin 4 → ℂ) →ₗ[ℂ] ℂ, ∀ x, MvPolynomial.eval x P = l x := by
  obtain ⟨Q, hQ, h⟩ := hstep (n := 0) hP
  have hc : ∀ i, ∃ c, Q i = MvPolynomial.C c := fun i =>
    ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hQ i).totalDegree_le)⟩
  choose c hc using hc
  refine ⟨∑ i, c i • LinearMap.proj i, fun x => ?_⟩
  rw [h, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [hc, mul_comm]

theorem hom2 {P : MvPolynomial (Fin 4) ℂ} (hP : P.IsHomogeneous 2) :
    ∃ S : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] ℂ, ∀ x, MvPolynomial.eval x P = S x x := by
  obtain ⟨Q, hQ, h⟩ := hstep (n := 1) hP
  choose l hl using fun i => hom1 (hQ i)
  refine ⟨∑ i, (LinearMap.proj i : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight (l i), fun x => ?_⟩
  rw [h, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [hl]

theorem hom3 {P : MvPolynomial (Fin 4) ℂ} (hP : P.IsHomogeneous 3) :
    ∃ T : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] ℂ,
      ∀ x, MvPolynomial.eval x P = T x x x := by
  obtain ⟨Q, hQ, h⟩ := hstep (n := 2) hP
  choose l hl using fun i => hom2 (hQ i)
  refine ⟨∑ i, (LinearMap.proj i : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight (l i), fun x => ?_⟩
  rw [h, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [hl]

theorem OMA.solution : type_of% @OMA.S_mo_483772_c2.main := by
  have main1 : ∀ (A B : MvPolynomial (Fin 4) ℂ) (L : Fin 6 → MvPolynomial (Fin 4) ℂ),
      A.IsHomogeneous 2 → B.IsHomogeneous 3 →
      (∀ i, (L i).IsHomogeneous 1 ∧ L i ≠ 0) →
      (∀ i j, i ≠ j → ∀ c : ℂ, L i ≠ MvPolynomial.C c * L j) →
      4 * A ^ 3 + 27 * B ^ 2 = ∏ i, L i →
      A ∈ Algebra.adjoin ℂ ({L 0, L 1} : Set (MvPolynomial (Fin 4) ℂ)) ∧
      B ∈ Algebra.adjoin ℂ ({L 0, L 1} : Set (MvPolynomial (Fin 4) ℂ)) ∧
      ∀ i, L i ∈ Submodule.span ℂ ({L 0, L 1} : Set (MvPolynomial (Fin 4) ℂ)) := by
    intro A B L hA hB hL hne hD
    obtain ⟨S, hS⟩ := hom2 hA
    obtain ⟨T, hT⟩ := hom3 hB
    choose l hl using fun i => hom1 (hL i).1
    have hD' : ∀ x, 4 * (S x x) ^ 3 + 27 * (T x x x) ^ 2 = ∏ i, l i x := by
      intro x
      have := congrArg (MvPolynomial.eval x) hD
      simpa [hS, hT, hl] using this
    have hl' : ∀ i j, i ≠ j → ∀ c : ℂ, l i ≠ c • l j := by
      intro i j hij c hc
      apply hne i j hij c
      apply MvPolynomial.funext
      intro x
      simp [hl, hc]
    have hg : ∃ x, ∀ i, l i x ≠ 0 := by
      by_contra hc
      push Not at hc
      apply Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => (hL i).2
      apply MvPolynomial.funext
      intro x
      obtain ⟨i, hi⟩ := hc x
      rw [map_prod, map_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hl, hi])
    obtain ⟨e, he0, he1⟩ := sep S T l hD' hl' hg (i := 0) (j := 1) (by decide)
    obtain ⟨f, hf1, hf0⟩ := sep S T l hD' hl' hg (i := 1) (j := 0) (by decide)
    have dec : ∀ x, ∃ p, l 0 p = 0 ∧ l 1 p = 0 ∧ x = (l 0 x • e + l 1 x • f) + p := fun x =>
      ⟨x - (l 0 x • e + l 1 x • f), by simp [he0, hf0], by simp [he1, hf1], by abel⟩
    let s : Fin 4 → MvPolynomial (Fin 4) ℂ := fun k => e k • L 0 + f k • L 1
    have hs : ∀ k, s k ∈ Algebra.adjoin ℂ ({L 0, L 1} : Set (MvPolynomial (Fin 4) ℂ)) := fun k =>
      add_mem (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
    have hmem : ∀ P : MvPolynomial (Fin 4) ℂ, (∀ x, MvPolynomial.eval x P =
        MvPolynomial.eval (l 0 x • e + l 1 x • f) P) →
        P ∈ Algebra.adjoin ℂ ({L 0, L 1} : Set (MvPolynomial (Fin 4) ℂ)) := by
      intro P hP
      have : P = MvPolynomial.aeval s P := by
        apply MvPolynomial.funext
        intro x
        have h1 : (MvPolynomial.eval x).comp (MvPolynomial.aeval s).toRingHom =
            MvPolynomial.eval (l 0 x • e + l 1 x • f) := by
          apply MvPolynomial.ringHom_ext
          · intro z; simp
          · intro k; simp [s, hl]; ring
        rw [hP, ← h1]; rfl
      rw [this, MvPolynomial.aeval_def]
      exact MvPolynomial.eval₂_mem (fun d _ => Subalgebra.algebraMap_mem _ _) hs
    refine ⟨hmem A fun x => ?_, hmem B fun x => ?_, fun i => ?_⟩
    · obtain ⟨p, p0, p1, hx⟩ := dec x
      rw [hS, hS]
      conv_lhs => rw [hx]
      exact (cone S T l hD' hl' hg p p0 p1).2.1 _
    · obtain ⟨p, p0, p1, hx⟩ := dec x
      rw [hT, hT]
      conv_lhs => rw [hx]
      exact (cone S T l hD' hl' hg p p0 p1).2.2 _
    · have : L i = l i e • L 0 + l i f • L 1 := by
        apply MvPolynomial.funext
        intro x
        obtain ⟨p, p0, p1, hx⟩ := dec x
        have hp := (cone S T l hD' hl' hg p p0 p1).1 i
        rw [hl]
        conv_lhs => rw [hx]
        simp [hl, hp]; ring
      rw [this]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  refine ⟨main1, ?_⟩
  rintro ⟨A, B, L, hA, hB, hL, hne, hD, h3⟩
  have h := (main1 A B L hA hB hL hne hD).2.2
  classical
  have h1 : Submodule.span ℂ (Set.range L) ≤
      Submodule.span ℂ (({L 0, L 1} : Finset (MvPolynomial (Fin 4) ℂ)) : Set (MvPolynomial (Fin 4) ℂ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa using h i
  have h2 := Submodule.finrank_mono h1
  have h4 := finrank_span_finset_le_card (R := ℂ) ({L 0, L 1} : Finset (MvPolynomial (Fin 4) ℂ))
  have h5 := Finset.card_le_two (a := L 0) (b := L 1)
  exact absurd (h3.trans (h2.trans (h4.trans h5))) (by decide)
