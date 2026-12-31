import OMAStatements.S_mo_262054_c2
import Mathlib

namespace OMA.P_mo_262054_c2

open Polynomial

/-- The norm form `a² + x a b + b²` of `ℚ[t, t⁻¹]` over `ℚ[x]`, where `x = t + t⁻¹` and `t² = x t - 1`. -/
noncomputable def nf (a b : ℚ[X]) : ℚ[X] := a ^ 2 + X * a * b + b ^ 2

lemma nf_mul (a b c d : ℚ[X]) :
    nf a b * nf c d = nf (a * c - b * d) (a * d + b * c + X * b * d) := by
  unfold nf; ring

lemma split_eval (g : ℚ[X]) : ∃ a b : ℚ[X], ∀ t : ℚ, t ≠ 0 →
    g.eval t = a.eval (t + t⁻¹) + t * b.eval (t + t⁻¹) := by
  induction g using Polynomial.induction_on with
  | C c =>
    exact ⟨C c, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, ha⟩ := hp
    obtain ⟨c, d, hc⟩ := hq
    refine ⟨a + c, b + d, fun t ht => ?_⟩
    rw [eval_add, ha t ht, hc t ht, eval_add, eval_add]
    ring
  | monomial n c ih =>
    obtain ⟨a, b, ha⟩ := ih
    refine ⟨-b, a + X * b, fun t ht => ?_⟩
    rw [pow_succ, ← mul_assoc, eval_mul, ha t ht, eval_X, eval_neg, eval_add, eval_mul, eval_X]
    field_simp
    ring

lemma lift_eval (p : ℚ[X]) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ P : ℚ[X], ∀ t : ℚ, t ≠ 0 →
    P.eval t = t ^ k * p.eval (t + t⁻¹) := by
  induction p using Polynomial.induction_on with
  | C c =>
    refine ⟨0, fun k _ => ⟨X ^ k * C c, ?_⟩⟩
    intro t _
    rw [eval_mul, eval_pow, eval_X, eval_C, eval_C]
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨max m n, fun k hk => ?_⟩
    obtain ⟨P, hP⟩ := hm k (by omega)
    obtain ⟨Q, hQ⟩ := hn k (by omega)
    refine ⟨P + Q, fun t ht => ?_⟩
    rw [eval_add, hP t ht, hQ t ht, eval_add, mul_add]
  | monomial n c ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 1, fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨P, hP⟩ := hm k (by omega)
      refine ⟨(X ^ 2 + 1) * P, fun t ht => ?_⟩
      rw [pow_succ X n, ← mul_assoc, eval_mul, hP t ht, eval_add, eval_pow, eval_X, eval_one,
        eval_mul (q := X), eval_X, pow_succ t k]
      field_simp

lemma eq_of_eval (p q : ℚ[X])
    (h : ∀ t : ℚ, t ≠ 0 → p.eval (t + t⁻¹) = q.eval (t + t⁻¹)) : p = q := by
  let x (n : ℕ) : ℚ := n + 1
  have hx (n : ℕ) : 0 < x n := by unfold x; positivity
  have hinj : Function.Injective (fun n => x n + (x n)⁻¹) := by
    intro m n he
    change x m + (x m)⁻¹ = x n + (x n)⁻¹ at he
    have hm := (hx m).ne'
    have hn := (hx n).ne'
    field_simp at he
    have hf : (x m - x n) * (x m * x n - 1) = 0 := by
      linear_combination he
    rcases mul_eq_zero.mp hf with hmn | hmn
    · unfold x at hmn
      exact_mod_cast add_right_cancel (sub_eq_zero.mp hmn)
    · have hprod : (m + 1) * (n + 1) = 1 := by
        unfold x at hmn
        exact_mod_cast sub_eq_zero.mp hmn
      nlinarith
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  exact h (x n) (hx n).ne'

theorem left_iff (f : ℚ[X]) :
    (∃ g : ℚ[X], ∀ t : ℚ, t ≠ 0 → f.eval (t + t⁻¹) = g.eval t * g.eval t⁻¹) ↔
      ∃ a b : ℚ[X], f = nf a b := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, hab⟩ := split_eval g
    refine ⟨a, b, eq_of_eval _ _ fun t ht => ?_⟩
    rw [hg t ht, hab t ht, hab _ (inv_ne_zero ht), inv_inv, add_comm t⁻¹ t]
    simp only [nf, eval_add, eval_mul, eval_pow, eval_X]
    field_simp
    ring
  · rintro ⟨a, b, rfl⟩
    obtain ⟨m, hm⟩ := lift_eval a
    obtain ⟨n, hn⟩ := lift_eval b
    let k := max m n
    obtain ⟨A, hA⟩ := hm k (le_max_left _ _)
    obtain ⟨B, hB⟩ := hn k (le_max_right _ _)
    refine ⟨A + X * B, fun t ht => ?_⟩
    simp only [nf, eval_add, eval_mul, eval_pow, eval_X]
    rw [hA t ht, hB t ht, hA _ (inv_ne_zero ht), hB _ (inv_ne_zero ht), inv_inv,
      add_comm t⁻¹ t, inv_pow]
    have hk : t ^ k ≠ 0 := pow_ne_zero _ ht
    field_simp
    ring

lemma norm_roots (p : ℚ[X]) (h : ∀ x : ℚ, 0 < x → x ≤ 1 → p.eval x = 0) : p = 0 := by
  apply eq_zero_of_infinite_isRoot
  let v : ℕ → ℚ := fun n => ((n : ℚ) + 1)⁻¹
  have hv : Function.Injective v := by
    intro m n he
    have he' : (m : ℚ) + 1 = (n : ℚ) + 1 := inv_injective he
    exact_mod_cast add_right_cancel he'
  apply (Set.infinite_range_of_injective hv).mono
  rintro _ ⟨n, rfl⟩
  apply h
  · unfold v
    positivity
  · exact inv_le_one_of_one_le₀ (by simp)

lemma nf_eq_zero {a b : ℚ[X]} (h : nf a b = 0) : a = 0 ∧ b = 0 := by
  have hz (x : ℚ) (hx : 0 < x) (hx' : x ≤ 1) : a.eval x = 0 ∧ b.eval x = 0 := by
    have he := congrArg (eval x) h
    simp only [nf, eval_add, eval_mul, eval_X, eval_pow, eval_zero] at he
    have hp : 0 < 4 - x ^ 2 := by nlinarith
    have hb : b.eval x = 0 := by
      by_contra hn
      nlinarith [mul_pos hp (sq_pos_of_ne_zero hn), sq_nonneg (2 * a.eval x + x * b.eval x)]
    rw [hb] at he
    exact ⟨by simpa using he, hb⟩
  exact ⟨norm_roots a fun x hx hy => (hz x hx hy).1, norm_roots b fun x hx hy => (hz x hx hy).2⟩

lemma norm_dim (n : ℕ) : Module.finrank ℚ (degreeLT ℚ n) = n := by
  rw [(degreeLTEquiv ℚ n).finrank_eq]
  simp

lemma norm_kernel (p : ℚ[X]) (hp : p.Monic) (u : ℚ[X]) (r s : ℕ)
    (hr : p.natDegree < r + s) :
    ∃ a b : ℚ[X], (a ≠ 0 ∨ b ≠ 0) ∧ a ∈ degreeLT ℚ r ∧ b ∈ degreeLT ℚ s ∧ p ∣ a - u * b := by
  let V := degreeLT ℚ r × degreeLT ℚ s
  let L : V →ₗ[ℚ] ℚ[X] :=
    { toFun := fun z => z.1.val - u * z.2.val
      map_add' := by
        intro x y
        change x.1.val + y.1.val - u * (x.2.val + y.2.val) = _
        change _ = x.1.val - u * x.2.val + (y.1.val - u * y.2.val)
        ring
      map_smul' := by
        intro c x
        change c • x.1.val - u * (c • x.2.val) = c • (x.1.val - u * x.2.val)
        rw [smul_sub, mul_smul_comm] }
  let M := (modByMonicHom p).comp L
  let F := M.codRestrict (degreeLT ℚ p.natDegree) fun z => by
    apply mem_degreeLT.mpr
    change (L z %ₘ p).degree < _
    exact (degree_modByMonic_lt _ hp).trans_le degree_le_natDegree
  have hker : LinearMap.ker F ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    dsimp [V]
    rw [Module.finrank_prod, norm_dim, norm_dim, norm_dim]
    exact hr
  obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨z.1.val, z.2.val, ?_, z.1.property, z.2.property, ?_⟩
  · by_contra! h
    exact hn (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · apply (modByMonic_eq_zero_iff_dvd hp).mp
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hz)

lemma norm_bound (n : ℕ) (a : ℚ[X]) (ha : a ∈ degreeLT ℚ n) : a = 0 ∨ a.natDegree < n := by
  by_cases h : a = 0
  · exact Or.inl h
  exact Or.inr ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp ha))

theorem thue (p : ℚ[X]) (hp : p.Monic) (u : ℚ[X]) (hu : p ∣ u ^ 2 + X * u + 1) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ a b : ℚ[X], C c * p = nf a b := by
  let m := p.natDegree
  obtain ⟨a, b, hn, ha, hb, hd⟩ := norm_kernel p hp u (m / 2 + 1) ((m + 1) / 2) (by dsimp [m]; omega)
  have hne : nf a b ≠ 0 := by
    intro h
    exact hn.elim (fun h' => h' (nf_eq_zero h).1) (fun h' => h' (nf_eq_zero h).2)
  have hdeg : (nf a b).natDegree ≤ m := by
    have ha' := norm_bound _ a ha
    have hb' := norm_bound _ b hb
    unfold nf
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    · rw [natDegree_pow]
      rcases ha' with h | h
      · simp [h]
      · omega
    · by_cases h : b = 0
      · simp [h]
      apply natDegree_mul_le.trans
      have hX : (X * a).natDegree ≤ 1 + a.natDegree := by simpa using (natDegree_mul_le (p := X) (q := a))
      have hb'' := hb'.resolve_left h
      rcases ha' with h' | h'
      · simp [h']
        omega
      · omega
    · rw [natDegree_pow]
      rcases hb' with h | h
      · simp [h]
      · omega
  have hd' : p ∣ nf a b := by
    rw [show nf a b = (a - u * b) * (a + u * b + X * b) + b ^ 2 * (u ^ 2 + X * u + 1) by
      unfold nf
      ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right hu _)
  obtain ⟨q, hq⟩ := hd'
  have hqn : q ≠ 0 := fun h => hne (by rw [hq, h, mul_zero])
  rw [hq, natDegree_mul hp.ne_zero hqn] at hdeg
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (show q.natDegree = 0 by dsimp [m] at hdeg; omega)
  exact ⟨c, by simpa using hqn, a, b, (mul_comm _ _).trans hq.symm⟩

theorem split_prime (p : ℚ[X]) (hp : p.Monic) (s : ℚ[X]) (hs : p ∣ s ^ 2 - (X ^ 2 - C 4)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ a b : ℚ[X], C c * p = nf a b := by
  let u := C (1 / 2) * (s - X)
  apply thue p hp u
  rw [show u ^ 2 + X * u + 1 = C (1 / 4) * (s ^ 2 - (X ^ 2 - C 4)) by
    dsimp [u]
    have h2 : 2 * C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat C, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one]
    have h4 : C (1 / 4 : ℚ) = C (1 / 2 : ℚ) ^ 2 := by rw [← map_pow]; norm_num
    rw [h4, map_ofNat]
    linear_combination (C (1 / 2) * (X ^ 2 - s * X) - 2 * C (1 / 2) - 1) * h2]
  exact dvd_mul_of_dvd_right hs _

theorem odd_split {a b p : ℚ[X]} (h0 : nf a b ≠ 0) (hp : Irreducible p) (j : ℕ)
    (h1 : p ^ (2 * j + 1) ∣ nf a b) (h2 : ¬ p ^ (2 * j + 2) ∣ nf a b) :
    ∃ s : ℚ[X], p ∣ s ^ 2 - (X ^ 2 - C 4) := by
  induction j using Nat.strong_induction_on generalizing a b with
  | h j ih =>
    have hd : p ∣ nf a b := by
      exact (show p ∣ p ^ (2 * j + 1) from dvd_pow_self p (by omega)).trans h1
    by_cases hb : p ∣ b
    · have ha : p ∣ a := by
        apply hp.prime.dvd_of_dvd_pow (n := 2)
        have h := dvd_sub (dvd_sub hd (dvd_mul_of_dvd_right hb (X * a))) (dvd_pow hb (by decide : 2 ≠ 0))
        rw [nf, show a ^ 2 + X * a * b + b ^ 2 - X * a * b - b ^ 2 = a ^ 2 by ring] at h
        exact h
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      have he : nf (p * a') (p * b') = p ^ 2 * nf a' b' := by unfold nf; ring
      rw [he] at h0 h1 h2
      cases j with
      | zero =>
        exact (h2 (dvd_mul_right _ _)).elim
      | succ j =>
        rw [show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by omega, pow_add] at h1
        rw [show 2 * (j + 1) + 2 = 2 + (2 * j + 2) by omega, pow_add] at h2
        exact ih j (by omega) (right_ne_zero_of_mul h0) ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp h1)
          (fun hd' => h2 (mul_dvd_mul_left _ hd'))
    · obtain ⟨w, r, hw⟩ := hp.coprime_iff_not_dvd.mpr hb
      let u := r * a
      have hu : p ∣ u ^ 2 + X * u + 1 := by
        obtain ⟨q, hq⟩ := hd
        refine ⟨r ^ 2 * q + w * (1 + r * b + X * u), ?_⟩
        unfold u
        unfold nf at hq
        linear_combination r ^ 2 * hq - (1 + r * b + X * r * a) * hw
      refine ⟨2 * u + X, ?_⟩
      rw [show (2 * u + X) ^ 2 - (X ^ 2 - C 4) = 4 * (u ^ 2 + X * u + 1) by
        simp only [map_ofNat]; ring]
      exact dvd_mul_of_dvd_right hu _

lemma square_at_zero (A B : ℚ[X]) : IsSquare ((A + B) ^ 2 - X * (A * B)).trailingCoeff := by
  let F (a b : ℚ[X]) := (a + b) ^ 2 - X * (a * b)
  change IsSquare (F A B).trailingCoeff
  induction h : A.natDegree + B.natDegree using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases hz : A = 0 ∧ B = 0
    · rcases hz with ⟨rfl, rfl⟩
      exact ⟨0, by simp [F]⟩
    by_cases hd : X ∣ A ∧ X ∣ B
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hd
      have small : a.natDegree + b.natDegree < n := by
        have ha : a.natDegree ≤ (X * a).natDegree := by
          by_cases h0 : a = 0
          · simp [h0]
          · rw [natDegree_X_mul h0]
            omega
        have hb : b.natDegree ≤ (X * b).natDegree := by
          by_cases h0 : b = 0
          · simp [h0]
          · rw [natDegree_X_mul h0]
            omega
        by_cases h0 : a = 0
        · have hb' : b ≠ 0 := by rintro rfl; simp [h0] at hz
          rw [natDegree_X_mul hb'] at h
          omega
        · rw [natDegree_X_mul h0] at h
          omega
      rw [show F (X * a) (X * b) = X * (X * F a b) by unfold F; ring,
        trailingCoeff_mul, trailingCoeff_mul]
      have hx : (X : ℚ[X]).trailingCoeff = 1 := by simp [trailingCoeff]
      rw [hx, one_mul, one_mul]
      exact ih _ small a b rfl
    have h0 : (F A B).coeff 0 = (A.eval 0 + B.eval 0) ^ 2 := by
      simp [F, coeff_zero_eq_eval_zero]
    by_cases hs : A.eval 0 + B.eval 0 = 0
    · have ha : A.eval 0 ≠ 0 := by
        intro he
        apply hd
        rw [X_dvd_iff, X_dvd_iff, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
        exact ⟨he, by linear_combination hs - he⟩
      have h1 : (F A B).coeff 1 = A.eval 0 ^ 2 := by
        have hx : X ∣ A + B := by rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_add, hs]
        obtain ⟨q, hq⟩ := hx
        unfold F
        rw [coeff_sub, hq, show (X * q) ^ 2 = X * (X * q ^ 2) by ring, coeff_X_mul,
          coeff_X_mul, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_mul, eval_X,
          zero_mul]
        rw [eval_mul]
        linear_combination -A.eval 0 * hs
      have hdeg : (F A B).natTrailingDegree = 1 := by
        have hl := natTrailingDegree_le_of_ne_zero (h1.trans_ne (pow_ne_zero 2 ha))
        have hn : (F A B).natTrailingDegree ≠ 0 := by
          intro he
          rcases natTrailingDegree_eq_zero.mp he with hf | hf
          · rw [hf, coeff_zero] at h1
            exact (pow_ne_zero 2 ha h1.symm)
          · exact hf (by rw [h0, hs, zero_pow (by decide)])
        omega
      exact ⟨A.eval 0, by rw [trailingCoeff, hdeg, h1, sq]⟩
    · exact ⟨A.eval 0 + B.eval 0, by
        rw [trailingCoeff_eq_coeff_zero (h0.trans_ne (pow_ne_zero 2 hs)), h0, sq]⟩

theorem trailing_square (a b : ℚ[X]) : IsSquare ((nf a b).comp (C 2 - X)).trailingCoeff := by
  unfold nf
  simp only [add_comp, mul_comp, pow_comp, X_comp]
  rw [show a.comp (C 2 - X) ^ 2 + (C 2 - X) * a.comp (C 2 - X) * b.comp (C 2 - X) +
      b.comp (C 2 - X) ^ 2 = (a.comp (C 2 - X) + b.comp (C 2 - X)) ^ 2 -
        X * (a.comp (C 2 - X) * b.comp (C 2 - X)) by simp only [map_ofNat]; ring]
  exact square_at_zero _ _

lemma norm_transfer (p g : ℚ[X]) (hp : p.Monic) (hi : Irreducible p) (k : ℕ)
    (hk : k = 2 ∨ k = 1 ∧ ¬p ∣ g) (q : ℚ[X]) (hq : q.Monic) (hqi : Irreducible q)
    (h : ∃ j : ℕ, q ^ (2 * j + 1) ∣ g ∧ ¬ q ^ (2 * j + 2) ∣ g) :
    ∃ j : ℕ, q ^ (2 * j + 1) ∣ p ^ k * g ∧ ¬ q ^ (2 * j + 2) ∣ p ^ k * g := by
  obtain ⟨j, h1, h2⟩ := h
  by_cases he : q = p
  · subst q
    have hk' : k = 2 := hk.resolve_right fun h' =>
      h'.2 (dvd_trans (dvd_pow_self p (by omega)) h1)
    subst k
    refine ⟨j + 1, ?_, ?_⟩
    · rw [show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by omega, pow_add]
      exact mul_dvd_mul_left _ h1
    · rw [show 2 * (j + 1) + 2 = 2 + (2 * j + 2) by omega, pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero _ hi.ne_zero)]
      exact h2
  · have hn : ¬q ∣ p ^ k := fun hd => he (eq_of_monic_of_associated hq hp
      ((hqi.dvd_irreducible_iff_associated hi).mp (hqi.prime.dvd_of_dvd_pow hd)))
    exact ⟨j, dvd_mul_of_dvd_right h1 _, fun hd => h2 (hqi.prime.pow_dvd_of_dvd_mul_left _ hn hd)⟩

theorem build (f : ℚ[X]) (hf : f ≠ 0)
    (h : ∀ p : ℚ[X], p.Monic → Irreducible p →
      (∃ j : ℕ, p ^ (2 * j + 1) ∣ f ∧ ¬ p ^ (2 * j + 2) ∣ f) →
      ∃ c : ℚ, c ≠ 0 ∧ ∃ a b : ℚ[X], C c * p = nf a b) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ a b : ℚ[X], C c * f = nf a b := by
  induction f using (measure natDegree).wf.induction with
  | h f ih =>
    by_cases h0 : f.natDegree = 0
    · obtain ⟨r, rfl⟩ := natDegree_eq_zero.mp h0
      have hr : r ≠ 0 := by simpa using hf
      exact ⟨r⁻¹, inv_ne_zero hr, 1, 0, by rw [← map_mul, inv_mul_cancel₀ hr]; simp [nf]⟩
    obtain ⟨p, hp, hi, hd⟩ := exists_monic_irreducible_factor f
      (not_isUnit_of_natDegree_pos _ (Nat.pos_of_ne_zero h0))
    obtain ⟨k, g, hg, hk⟩ : ∃ k : ℕ, ∃ g : ℚ[X], f = p ^ k * g ∧ (k = 2 ∨ k = 1 ∧ ¬p ∣ g) := by
      by_cases h2 : p ^ 2 ∣ f
      · obtain ⟨g, hg⟩ := h2
        exact ⟨2, g, hg, Or.inl rfl⟩
      obtain ⟨g, hg⟩ := hd
      refine ⟨1, g, by simpa using hg, Or.inr ⟨rfl, ?_⟩⟩
      intro hpg
      apply h2
      rw [hg, pow_two]
      exact mul_dvd_mul_left _ hpg
    have hgn : g ≠ 0 := fun he => hf (by rw [hg, he, mul_zero])
    have hlt : g.natDegree < f.natDegree := by
      rw [hg, natDegree_mul (pow_ne_zero k hi.ne_zero) hgn, natDegree_pow]
      have hpos := hp.natDegree_pos_of_not_isUnit hi.not_isUnit
      have hk' : 0 < k := by omega
      exact Nat.lt_add_of_pos_left (Nat.mul_pos hk' hpos)
    obtain ⟨c, hc, a, b, hab⟩ := ih g hlt hgn fun q hq hqi hj =>
      h q hq hqi (hg.symm ▸ norm_transfer p g hp hi k hk q hq hqi hj)
    rcases hk with rfl | ⟨rfl, hn⟩
    · refine ⟨c, hc, p * a, p * b, ?_⟩
      rw [hg, mul_left_comm, hab]
      unfold nf
      ring
    · obtain ⟨d, hd', u, v, huv⟩ := h p hp hi ⟨0, by simpa using hd, by
        rw [hg, pow_one, show 2 * 0 + 2 = 2 by rfl, pow_two, mul_dvd_mul_iff_left hi.ne_zero]
        exact hn⟩
      refine ⟨d * c, mul_ne_zero hd' hc, u * a - v * b, u * b + v * a + X * v * b, ?_⟩
      rw [hg, pow_one, map_mul, mul_mul_mul_comm, huv, hab, nf_mul]

theorem scale (f : ℚ[X]) (hf : f ≠ 0) (c : ℚ) (hc : c ≠ 0) (a b : ℚ[X]) (h : C c * f = nf a b)
    (hsq : IsSquare (f.comp (C 2 - X)).trailingCoeff) : ∃ a' b' : ℚ[X], f = nf a' b' := by
  obtain ⟨d, hd⟩ := hsq
  obtain ⟨e, he⟩ := trailing_square a b
  rw [← h, mul_comp, C_comp, trailingCoeff_mul, hd] at he
  rw [trailingCoeff_eq_coeff_zero (by simpa using hc), coeff_C_zero] at he
  have hd' : d ≠ 0 := by
    intro hn
    have hz := trailingCoeff_eq_zero.mp (hd.trans (by rw [hn, zero_mul]))
    have hcomp : (f.comp (C 2 - X)).comp (C 2 - X) = 0 := by rw [hz, zero_comp]
    rw [comp_assoc, sub_comp, C_comp, X_comp, sub_sub_cancel, comp_X] at hcomp
    exact hf hcomp
  have he' : e ≠ 0 := by
    intro hn
    exact mul_ne_zero hc (mul_ne_zero hd' hd') (he.trans (by rw [hn, zero_mul]))
  have hfac : C (d / e) ^ 2 * C c = 1 := by
    rw [← map_pow, ← map_mul, ← map_one C]
    congr 1
    field_simp
    linarith
  refine ⟨C (d / e) * a, C (d / e) * b, ?_⟩
  calc
    f = C (d / e) ^ 2 * (C c * f) := by rw [← mul_assoc, hfac, one_mul]
    _ = nf (C (d / e) * a) (C (d / e) * b) := by
      rw [h]
      unfold nf
      ring

theorem final (f : ℚ[X]) (hf : f ≠ 0) :
    (∃ g : ℚ[X], ∀ t : ℚ, t ≠ 0 → f.eval (t + t⁻¹) = g.eval t * g.eval t⁻¹) ↔
      ((∀ p : ℚ[X], p.Monic → Irreducible p →
          (∃ j : ℕ, p ^ (2 * j + 1) ∣ f ∧ ¬ p ^ (2 * j + 2) ∣ f) →
          p = X - C 2 ∨ p = X + C 2 ∨ ∃ s : ℚ[X], p ∣ s ^ 2 - (X ^ 2 - C 4)) ∧
        IsSquare (f.comp (C 2 - X)).trailingCoeff) := by
  rw [left_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨fun p _ hi ⟨j, h1, h2⟩ => Or.inr (Or.inr (odd_split hf hi j h1 h2)), trailing_square a b⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc, a, b, hab⟩ := build f hf fun p hm hi hj => by
      rcases h1 p hm hi hj with rfl | rfl | ⟨s, hs⟩
      · exact split_prime _ hm 0 ⟨-(X + C 2), by simp only [map_ofNat]; ring⟩
      · exact split_prime _ hm 0 ⟨-(X - C 2), by simp only [map_ofNat]; ring⟩
      · exact split_prime p hm s hs
    exact scale f hf c hc a b hab h2

end OMA.P_mo_262054_c2

theorem OMA.solution : type_of% @OMA.S_mo_262054_c2.main :=
  fun f hf => OMA.P_mo_262054_c2.final f hf
