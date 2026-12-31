import OMAStatements.S_oeis_a273021_c2
import Mathlib

/-!
# A273021 (part (i)): reduction to residual squarefree cases and large odd-prime lifts

Conjecture (i) of Zhi-Wei Sun for OEIS A273021 states that every positive integer `n` has a
representation `n = x^2 + y^2 + z^2 + w^2` with `0 < w`, `x ≤ y`, and
`2*x*y + y*z - z*w - w*x` a square, and that a unique representation occurs only for
`n ∈ {1, 11, 31, 47, 55, 71, 105, 115, 119, 253, 383, 385}` or `n = 4^k * m` with
`m ∈ {2, 22, 23, 30, 330}`.

What is proved unconditionally here:
* Scaling invariance (`rep_dilate`, `rep_scale_exists`, `rep_scale_two`) reduces to squarefree
  cores `m` (plus `4*m` for the 12 odd listed singletons and odd-prime lifts of all 17 seeds).
* Every `4 * m` for the 12 odd listed singletons has a second all-odd representation alongside the
  doubled seed representation.
* Infinite algebraic families producing two distinct representations on squarefree cores:
  Gaussian (`a^2 + b^2`), composite `Z[√-2]` (`a^2 + 2*b^2`) for both odd and even cores,
  multi-prime `Z[√-3]` (`a^2 + 3*b^2`), `3*r` and `6*r` for composite products `r` of primes
  `≡ 1 (mod 4)`, primes `p ≡ 19 (mod 24)`, and `3*p` for primes `p ≡ 1 (mod 12)`.
* Every `1 ≤ m < 8192` with `m % 4 ≠ 0` outside the 17 listed seeds has two distinct
  kernel-checked representations (packed witness table, 96 chunks of 64 rows).
* Every odd-prime lift `p^2 * m` of all 17 listed seeds is certified primitive for all 96 odd
  primes `3 ≤ p ≤ 509` (packed witness table), and unconditionally for primes `p > 509` on:
  `m = 1` (`p % 24 ≠ 23`), `m = 2` (`p % 8 ≠ 7`), `m ∈ {11, 22}` (`p % 8 ∈ {1, 3}`),
  `m = 30` (`p % 4 = 1`), and `m = 31` (`p % 3 = 1`).

Remaining open hypotheses:
* `H1`: two distinct representations for residual odd squarefree `m > 8191`.
* `H2`: two distinct representations for residual even squarefree `m > 8191` (`m ≡ 2 mod 4`).
* `H3`: one primitive representation of `p^2 * m` for primes `p > 509` outside the proved lifts.

Credits: statement by `@thatoneguy006` (building on `@keiichisince1986-bot`), prior scaling and
audit notes by `@isaiahadams7`.
-/

namespace OMA.R_oeis_a273021_c2_R1

open OMA.S_oeis_a273021_c2

/-! ### Dilation and canonical representation constructors -/

private lemma rep_dilate {n s : ℕ} {v : ℕ × ℕ × ℕ × ℕ} (hs : 0 < s) (h : Represents n v) :
    Represents (s ^ 2 * n) (s * v.1, s * v.2.1, s * v.2.2.1, s * v.2.2.2) := by
  obtain ⟨hw, hxy, hn, r, hr⟩ := h
  refine ⟨Nat.mul_pos hs hw, Nat.mul_le_mul_left s hxy, ?_, (s : ℤ) * r, ?_⟩
  · subst hn; ring
  · push_cast
    linear_combination (s : ℤ) ^ 2 * hr

private lemma rep_scale_exists {n s : ℕ} (hs : 0 < s) (h : ∃ v, Represents n v) :
    ∃ v, Represents (s ^ 2 * n) v := by
  obtain ⟨v, hv⟩ := h
  exact ⟨_, rep_dilate hs hv⟩

private lemma rep_scale_two {n s : ℕ} (hs : 0 < s)
    (h : ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents n v₁ ∧ Represents n v₂) :
    (∃ v, Represents (s ^ 2 * n) v) ∧ ¬ ∃! v, Represents (s ^ 2 * n) v := by
  obtain ⟨v₁, v₂, hne, h1, h2⟩ := h
  have hs1 := rep_dilate hs h1
  have hs2 := rep_dilate hs h2
  refine ⟨⟨_, hs1⟩, ?_⟩
  intro hu
  have heq := hu.unique hs1 hs2
  apply hne
  have e1 : v₁.1 = v₂.1 := Nat.eq_of_mul_eq_mul_left hs (congrArg Prod.fst heq)
  have e2 : v₁.2.1 = v₂.2.1 := Nat.eq_of_mul_eq_mul_left hs (congrArg (fun v => v.2.1) heq)
  have e3 : v₁.2.2.1 = v₂.2.2.1 := Nat.eq_of_mul_eq_mul_left hs (congrArg (fun v => v.2.2.1) heq)
  have e4 : v₁.2.2.2 = v₂.2.2.2 := Nat.eq_of_mul_eq_mul_left hs (congrArg (fun v => v.2.2.2) heq)
  cases v₁ with | mk a₁ b₁ =>
  cases b₁ with | mk c₁ d₁ =>
  cases d₁ with | mk e₁' f₁ =>
  cases v₂ with | mk a₂ b₂ =>
  cases b₂ with | mk c₂ d₂ =>
  cases d₂ with | mk e₂' f₂ =>
  dsimp at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

private lemma rep_of_eq {n x y z w t : ℕ} (hw : 0 < w) (hxy : x ≤ y)
    (hn : n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
    (hq : 2 * x * y + y * z = t ^ 2 + z * w + w * x) :
    Represents n (x, y, z, w) := by
  refine ⟨hw, hxy, hn, (t : ℤ), ?_⟩
  have hqz : (2 * x * y + y * z : ℤ) = (t : ℤ) ^ 2 + z * w + w * x := by exact_mod_cast hq
  linarith

private lemma rep_F1 {n y w : ℕ} (hw : 0 < w) (hn : n = y ^ 2 + w ^ 2) :
    Represents n (0, y, 0, w) :=
  rep_of_eq (t := 0) hw (Nat.zero_le y) (by linarith) (by ring)

private lemma rep_F2 {n w z : ℕ} (hw : 0 < w) (hn : n = 2 * w ^ 2 + z ^ 2) :
    Represents n (0, w, z, w) :=
  rep_of_eq (t := 0) hw (Nat.zero_le w) (by linarith) (by ring)

private lemma rep_F3 {n w z : ℕ} (hw : 0 < w) (hn : n = 3 * w ^ 2 + z ^ 2) :
    Represents n (w, w, z, w) :=
  rep_of_eq (t := w) hw le_rfl (by linarith) (by ring)

private lemma rep_F4 {n u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (hn : n = 3 * (u ^ 2 + v ^ 2)) :
    Represents n (u, v, v - u, u + v) := by
  refine rep_of_eq (t := 0) (by omega) huv ?_ ?_
  · zify [huv]; nlinarith
  · zify [huv]; ring

/-! ### Gaussian representations (`a^2 + b^2`) -/

private lemma sq_add_sq_of_all_one_mod_four {k : ℕ} (hk : 1 < k)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ k → r % 4 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a ^ 2 + b ^ 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hp4 : p % 4 = 1 := hpr p hp hpk
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
    have ha : 0 < a := by
      by_contra h; have ha0 : a = 0 := by omega
      simp [ha0, pow_two] at hab
      rcases hp.eq_one_or_self_of_dvd b ⟨b, hab.symm⟩ with hb1 | hbs
      · rw [hb1] at hab; exact absurd hab (by have := hp.one_lt; omega)
      · rw [hbs] at hab; nlinarith [hp.one_lt]
    have hb : 0 < b := by
      by_contra h; have hb0 : b = 0 := by omega
      simp [hb0, pow_two] at hab
      rcases hp.eq_one_or_self_of_dvd a ⟨a, hab.symm⟩ with ha1 | has
      · rw [ha1] at hab; exact absurd hab (by have := hp.one_lt; omega)
      · rw [has] at hab; nlinarith [hp.one_lt]
    obtain ⟨q, rfl⟩ := hpk
    have hq_ge : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h; simp [h] at hk))
    rcases eq_or_lt_of_le hq_ge with rfl | hq
    · exact ⟨a, b, ha, hb, by rw [mul_one, hab]⟩
    · have hqlt : q < p * q := lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hqpr : ∀ r : ℕ, r.Prime → r ∣ q → r % 4 = 1 :=
        fun r hr hrq => hpr r hr (dvd_mul_of_dvd_right hrq p)
      obtain ⟨c, d, hc, hd, hcd⟩ := ih q hqlt hq hqpr
      by_cases hzero : a * d = b * c
      · refine ⟨Int.natAbs ((a : ℤ) * c - b * d), a * d + b * c, ?_, by positivity, ?_⟩
        · apply Int.natAbs_pos.mpr
          intro hsub
          have heq : a * c = b * d := by omega
          have h1 : (a * d) * (a * c) = (b * c) * (b * d) := by rw [hzero, heq]
          have : a ^ 2 = b ^ 2 := by nlinarith [Nat.mul_pos hc hd]
          have : a = b := by nlinarith
          subst this; omega
        · zify; rw [sq_abs, ← hab, hcd]; push_cast; ring
      · refine ⟨a * c + b * d, Int.natAbs ((a : ℤ) * d - b * c), by positivity, ?_, ?_⟩
        · exact Int.natAbs_pos.mpr (by intro h; exact hzero (by omega))
        · zify; rw [sq_abs, ← hab, hcd]; push_cast; ring

private lemma sq_add_sq_of_all_two_or_one_mod_four {m : ℕ} (hm : 0 < m)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ m → r = 2 ∨ r % 4 = 1) :
    ∃ a b : ℕ, m = a ^ 2 + b ^ 2 := by
  by_cases h2 : 2 ∣ m
  · obtain ⟨k, rfl⟩ := h2
    have hk_pos : 0 < k := by omega
    have hkpr : ∀ r : ℕ, r.Prime → r ∣ k → r = 2 ∨ r % 4 = 1 :=
      fun r hr hrk => hpr r hr (dvd_mul_of_dvd_right hrk 2)
    have hlt : k < 2 * k := by omega
    obtain ⟨a, b, hab⟩ := sq_add_sq_of_all_two_or_one_mod_four hk_pos hkpr
    exact ⟨a + b, Int.natAbs ((a : ℤ) - b), by zify; rw [sq_abs, hab]; push_cast; ring⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
    · exact ⟨1, 0, by norm_num⟩
    · have hpr1 : ∀ r : ℕ, r.Prime → r ∣ m → r % 4 = 1 := by
        intro r hr hrm
        rcases hpr r hr hrm with rfl | h1
        · exact absurd hrm h2
        · exact h1
      obtain ⟨a, b, _, _, hab⟩ := sq_add_sq_of_all_one_mod_four hgt hpr1
      exact ⟨a, b, hab⟩
termination_by m

private lemma gaussian_two {m : ℕ} (hgt : 2 < m) (hsf : Squarefree m)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ m → r = 2 ∨ r % 4 = 1) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  obtain ⟨a, b, hab⟩ := sq_add_sq_of_all_two_or_one_mod_four (by omega) hpr
  have hne : a ≠ b := by
    intro h; subst h
    have : a ^ 2 * 2 = m := by linarith
    have h2 : a ^ 2 ∣ m := ⟨2, this.symm⟩
    have ha1 : IsUnit a := hsf a (by simpa [pow_two] using h2)
    have : a = 1 := Nat.isUnit_iff.mp ha1
    subst this; omega
  have ha_pos : 0 < a := by
    by_contra h; have ha0 : a = 0 := by omega
    subst ha0; simp [pow_two] at hab
    have : IsUnit b := hsf b (by rw [← hab])
    have : b = 1 := Nat.isUnit_iff.mp this
    subst this; omega
  have hb_pos : 0 < b := by
    by_contra h; have hb0 : b = 0 := by omega
    subst hb0; simp [pow_two] at hab
    have : IsUnit a := hsf a (by rw [← hab])
    have : a = 1 := Nat.isUnit_iff.mp this
    subst this; omega
  refine ⟨(0, a, 0, b), (0, b, 0, a), ?_, rep_F1 hb_pos hab, rep_F1 ha_pos (by linarith)⟩
  intro heq
  exact hne (congrArg (fun v => v.2.1) heq)

private lemma gaussian_composite_two_pairs_sf {k : ℕ} (h1 : 1 < k) (hc : ¬ k.Prime) (hsf : Squarefree k)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ k → r % 4 = 1) :
    ∃ u₁ v₁ u₂ v₂ : ℕ,
      0 < u₁ ∧ u₁ < v₁ ∧ k = u₁ ^ 2 + v₁ ^ 2 ∧
      0 < u₂ ∧ u₂ < v₂ ∧ k = u₂ ^ 2 + v₂ ^ 2 ∧
      u₁ + v₁ ≠ u₂ + v₂ ∧ v₁ ≠ v₂ := by
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  obtain ⟨q, hqeq⟩ := hpk
  have hqgt : 1 < q := by
    by_contra h
    have : q = 1 := by
      have : q ≠ 0 := by intro hz; simp [hz] at hqeq; omega
      omega
    subst this; rw [mul_one] at hqeq; exact hc (hqeq ▸ hp)
  have hp4 : p % 4 = 1 := hpr p hp ⟨q, hqeq⟩
  have hqpr : ∀ r : ℕ, r.Prime → r ∣ q → r % 4 = 1 :=
    fun r hr hrq => hpr r hr (by rw [hqeq]; exact dvd_mul_of_dvd_right hrq p)
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := sq_add_sq_of_all_one_mod_four hp.one_lt (fun r hr hrp => by
    have : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    rwa [this])
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂⟩ := sq_add_sq_of_all_one_mod_four hqgt hqpr
  have hpo : p % 2 = 1 := by omega
  have hqo : q % 2 = 1 := by
    by_contra he
    have := hqpr 2 Nat.prime_two (by omega)
    omega
  have hne1 : a₁ ≠ b₁ := by intro h; subst h; omega
  have hne2 : a₂ ≠ b₂ := by intro h; subst h; omega
  let x₁ := a₁ * a₂ + b₁ * b₂
  let y₁ := Int.natAbs ((a₁ : ℤ) * b₂ - b₁ * a₂)
  let x₂ := Int.natAbs ((a₁ : ℤ) * a₂ - b₁ * b₂)
  let y₂ := a₁ * b₂ + b₁ * a₂
  have hsq1 : k = x₁ ^ 2 + y₁ ^ 2 := by
    rw [hqeq]; zify; dsimp only [x₁, y₁]; push_cast; rw [sq_abs, hab₁, hab₂]; push_cast; ring
  have hsq2 : k = x₂ ^ 2 + y₂ ^ 2 := by
    rw [hqeq]; zify; dsimp only [x₂, y₂]; push_cast; rw [sq_abs, hab₁, hab₂]; push_cast; ring
  have hnot_sq : ∀ x : ℕ, k ≠ x ^ 2 := by
    intro x hx
    have : IsUnit x := hsf x (by rw [hx, pow_two])
    have : x = 1 := Nat.isUnit_iff.mp this
    subst this; omega
  have hx1_pos : 0 < x₁ := by dsimp [x₁]; positivity
  have hy1_pos : 0 < y₁ := by
    by_contra h; have : y₁ = 0 := by omega
    rw [this] at hsq1; exact hnot_sq x₁ (by linarith)
  have hx2_pos : 0 < x₂ := by
    by_contra h; have : x₂ = 0 := by omega
    rw [this] at hsq2; exact hnot_sq y₂ (by linarith)
  have hy2_pos : 0 < y₂ := by dsimp [y₂]; positivity
  have hko : k % 2 = 1 := by rw [hqeq, Nat.mul_mod, hpo, hqo]
  have hsum_ne : x₁ + y₁ ≠ x₂ + y₂ := by
    intro heq
    have hdiff1 : (x₁ + y₁) ^ 2 = (x₂ + y₂) ^ 2 := by rw [heq]
    have hprod : x₁ * y₁ = x₂ * y₂ := by
      have h2 : 2 * (x₁ * y₁) = 2 * (x₂ * y₂) := by
        have e1 : (x₁ + y₁) ^ 2 = x₁ ^ 2 + y₁ ^ 2 + 2 * (x₁ * y₁) := by ring
        have e2 : (x₂ + y₂) ^ 2 = x₂ ^ 2 + y₂ ^ 2 + 2 * (x₂ * y₂) := by ring
        linarith [hsq1, hsq2, hdiff1, e1, e2]
      omega
    have hpair : (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
      have hsub : ((x₁ : ℤ) - x₂) * ((x₁ : ℤ) - y₂) = 0 := by
        have hS : (x₁ : ℤ) + y₁ = x₂ + y₂ := by exact_mod_cast heq
        have hP : (x₁ : ℤ) * y₁ = x₂ * y₂ := by exact_mod_cast hprod
        linear_combination (x₁ : ℤ) * hS - hP
      rcases mul_eq_zero.mp hsub with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    rcases hpair with ⟨hx, _⟩ | ⟨hx, _⟩
    · have : (x₁ : ℤ) ^ 2 = ((a₁ : ℤ) * a₂ - b₁ * b₂) ^ 2 := by
        have hx' : (x₁ : ℤ) = (x₂ : ℤ) := by exact_mod_cast hx
        rw [hx']; dsimp only [x₂]; rw [Int.natCast_natAbs, sq_abs]
      dsimp only [x₁] at this
      have h4 : 4 * (((a₁ : ℤ) * a₂) * (b₁ * b₂)) = 0 := by push_cast at this; linear_combination this
      have hpos : (0 : ℤ) < 4 * (((a₁ : ℤ) * a₂) * (b₁ * b₂)) := by positivity
      linarith
    · have hx_z : (a₁ : ℤ) * a₂ + b₁ * b₂ = a₁ * b₂ + b₁ * a₂ := by
        dsimp only [x₁, y₂] at hx; exact_mod_cast hx
      have h0 : ((a₁ : ℤ) - b₁) * ((a₂ : ℤ) - b₂) = 0 := by linear_combination hx_z
      rcases mul_eq_zero.mp h0 with h | h
      · exact hne1 (by omega)
      · exact hne2 (by omega)
  let u₁ := min x₁ y₁; let v₁ := max x₁ y₁
  let u₂ := min x₂ y₂; let v₂ := max x₂ y₂
  have h1s : k = u₁ ^ 2 + v₁ ^ 2 := by
    rw [hsq1]; dsimp [u₁, v₁]
    rcases le_total x₁ y₁ with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h]; ring
  have h2s : k = u₂ ^ 2 + v₂ ^ 2 := by
    rw [hsq2]; dsimp [u₂, v₂]
    rcases le_total x₂ y₂ with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h]; ring
  have huv1 : u₁ < v₁ := by
    have : u₁ ≤ v₁ := min_le_max
    refine lt_of_le_of_ne this ?_
    intro heq; rw [heq] at h1s; omega
  have huv2 : u₂ < v₂ := by
    have : u₂ ≤ v₂ := min_le_max
    refine lt_of_le_of_ne this ?_
    intro heq; rw [heq] at h2s; omega
  have hsne : u₁ + v₁ ≠ u₂ + v₂ := by
    have s1 : u₁ + v₁ = x₁ + y₁ := min_add_max x₁ y₁
    have s2 : u₂ + v₂ = x₂ + y₂ := min_add_max x₂ y₂
    rwa [s1, s2]
  have hvne : v₁ ≠ v₂ := by
    intro heq
    have hsq : u₁ ^ 2 = u₂ ^ 2 := by rw [heq] at h1s; linarith
    have hu_eq : u₁ = u₂ := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
    exact hsne (by rw [hu_eq, heq])
  exact ⟨u₁, v₁, u₂, v₂, lt_min hx1_pos hy1_pos, huv1, h1s, lt_min hx2_pos hy2_pos, huv2, h2s, hsne, hvne⟩

private lemma three_mul_gaussian_two {m : ℕ} (h3 : 3 ∣ m) (hsf : Squarefree m)
    (hc : ¬ (m / 3).Prime) (h1 : 1 < m / 3)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ m / 3 → r % 4 = 1) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  let k := m / 3
  have hm : m = 3 * k := (Nat.mul_div_cancel' h3).symm
  have hksf : Squarefree k := hsf.squarefree_of_dvd ⟨3, by linarith⟩
  obtain ⟨u₁, v₁, u₂, v₂, hu1, huv1, h1s, hu2, huv2, h2s, hsne, _⟩ :=
    gaussian_composite_two_pairs_sf h1 hc hksf hpr
  refine ⟨(u₁, v₁, v₁ - u₁, u₁ + v₁), (u₂, v₂, v₂ - u₂, u₂ + v₂), ?_,
    rep_F4 (by omega) huv1.le (by rw [hm]; dsimp [k]; rw [h1s]),
    rep_F4 (by omega) huv2.le (by rw [hm]; dsimp [k]; rw [h2s])⟩
  intro heq
  exact hsne (congrArg (fun v => v.2.2.2) heq)

private lemma six_mul_gaussian_two {m : ℕ} (h6 : 6 ∣ m) (hsf : Squarefree m)
    (hc : ¬ (m / 6).Prime) (h1 : 1 < m / 6)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ m / 6 → r % 4 = 1) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  let k := m / 6
  have hm : m = 6 * k := (Nat.mul_div_cancel' h6).symm
  have hksf : Squarefree k := hsf.squarefree_of_dvd ⟨6, by linarith⟩
  obtain ⟨u₁, v₁, u₂, v₂, hu1, huv1, h1s, hu2, huv2, h2s, _, hvne⟩ :=
    gaussian_composite_two_pairs_sf h1 hc hksf hpr
  let a₁ := v₁ - u₁; let b₁ := u₁ + v₁
  let a₂ := v₂ - u₂; let b₂ := u₂ + v₂
  have hrep1 : m = 3 * (a₁ ^ 2 + b₁ ^ 2) := by
    rw [hm]; dsimp [k]; rw [h1s]; dsimp [a₁, b₁]; zify [huv1.le]; ring
  have hrep2 : m = 3 * (a₂ ^ 2 + b₂ ^ 2) := by
    rw [hm]; dsimp [k]; rw [h2s]; dsimp [a₂, b₂]; zify [huv2.le]; ring
  refine ⟨(a₁, b₁, b₁ - a₁, a₁ + b₁), (a₂, b₂, b₂ - a₂, a₂ + b₂), ?_,
    rep_F4 (by dsimp [b₁]; omega) (by dsimp [a₁, b₁]; omega) hrep1,
    rep_F4 (by dsimp [b₂]; omega) (by dsimp [a₂, b₂]; omega) hrep2⟩
  intro heq
  have hw : a₁ + b₁ = a₂ + b₂ := congrArg (fun v => v.2.2.2) heq
  have e1 : a₁ + b₁ = 2 * v₁ := by dsimp [a₁, b₁]; omega
  have e2 : a₂ + b₂ = 2 * v₂ := by dsimp [a₂, b₂]; omega
  exact hvne (by omega)

/-! ### `Z[√-2]` representations (`a^2 + 2 * b^2`) -/

private lemma exists_sq_eq_neg_two_zmod {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ r : ZMod p, r ^ 2 = -2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1 : ℤ) = ZMod.χ₄ p := legendreSym.at_neg_one hp2
  have htwo : legendreSym p (2 : ℤ) = ZMod.χ₈ p := legendreSym.at_two hp2
  have hleg : legendreSym p (-2 : ℤ) = 1 := by
    rw [show (-2 : ℤ) = (-1) * 2 by ring, legendreSym.mul, hneg1, htwo]
    rcases hp8 with h1 | h3
    · rw [ZMod.χ₄_nat_mod_four, ZMod.χ₈_nat_mod_eight, show p % 4 = 1 by omega, h1]
      decide
    · rw [ZMod.χ₄_nat_mod_four, ZMod.χ₈_nat_mod_eight, show p % 4 = 3 by omega, h3]
      decide
  have hne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hd : (p : ℤ) ∣ (-2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h
    have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) (dvd_neg.mp hd)
    have := hp.one_lt; rcases hp8 with h | h <;> omega
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hne0).mp hleg
  refine ⟨r, ?_⟩
  push_cast at hr
  linear_combination -hr

private lemma prime_rep_two_sq {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + 2 * b ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨rz, hrz⟩ := exists_sq_eq_neg_two_zmod hp hp8
  let r : ℕ := rz.val
  have hr_eq : (r : ZMod p) = rz := ZMod.natCast_zmod_val _
  have hr_sq : (p : ℤ) ∣ (r : ℤ) ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [hr_eq]; linear_combination hrz
  let k : ℕ := Nat.sqrt p
  have hk_lt : k * k < p := by
    have hle : k * k ≤ p := Nat.sqrt_le p
    refine lt_of_le_of_ne hle ?_
    intro heq
    rcases hp.eq_one_or_self_of_dvd k ⟨k, heq.symm⟩ with h1 | hs
    · rw [h1] at heq; nlinarith [hp.one_lt]
    · rw [hs] at heq; nlinarith [hp.one_lt]
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    simpa using Nat.lt_succ_sqrt p
  let f : Fin (k + 1) × Fin (k + 1) → ZMod p :=
    fun v => (v.1.val : ZMod p) - (r : ZMod p) * (v.2.val : ZMod p)
  obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (i₁.val : ℤ) - i₂.val
  let y : ℤ := (j₁.val : ℤ) - j₂.val
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h; apply hne
    have h1 : i₁.val = i₂.val := by dsimp only [x] at h; omega
    have h2 : j₁.val = j₂.val := by dsimp only [y] at h; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hdiv : (p : ℤ) ∣ x - (r : ℤ) * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [x, y]; push_cast; dsimp [f] at heq; linear_combination heq
  have hdvd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := by
    obtain ⟨t, ht⟩ := hdiv
    obtain ⟨s, hs⟩ := hr_sq
    refine ⟨t * (x + (r : ℤ) * y) + s * y ^ 2, ?_⟩
    linear_combination (x + (r : ℤ) * y) * ht + y ^ 2 * hs
  have hQpos : 0 < x ^ 2 + 2 * y ^ 2 := by
    rcases hxy_ne with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy]
  have hx_bd : |x| ≤ k := by have := i₁.isLt; have := i₂.isLt; rw [abs_le]; constructor <;> omega
  have hy_bd : |y| ≤ k := by have := j₁.isLt; have := j₂.isLt; rw [abs_le]; constructor <;> omega
  have hQlt : x ^ 2 + 2 * y ^ 2 < 3 * (p : ℤ) := by
    have h1 : x ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hx_bd]
    have h2 : y ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hy_bd]
    have hk_lt_z : (k : ℤ) ^ 2 < p := by
      have : (k : ℤ) * k < p := by exact_mod_cast hk_lt
      nlinarith
    linarith
  obtain ⟨c, hc⟩ := hdvd
  have hc_pos : 0 < c := by nlinarith [hp.pos]
  have hc_lt : c < 3 := by nlinarith [hp.pos]
  have hnat : ∃ a b : ℕ, p = a ^ 2 + 2 * b ^ 2 := by
    rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl
    · refine ⟨Int.natAbs x, Int.natAbs y, ?_⟩
      zify; rw [sq_abs, sq_abs]; linarith
    · have hx2 : (2 : ℤ) ∣ x := by
        have : (2 : ℤ) ∣ x ^ 2 := ⟨p - y ^ 2, by linarith⟩
        exact Int.prime_two.dvd_of_dvd_pow this
      obtain ⟨x', hx'⟩ := hx2
      refine ⟨Int.natAbs y, Int.natAbs x', ?_⟩
      zify; rw [sq_abs, sq_abs]; rw [hx'] at hc; linarith
  obtain ⟨a, b, hab⟩ := hnat
  have ha : 0 < a := by
    by_contra h; have ha0 : a = 0 := by omega
    subst ha0; simp at hab
    have : 2 ∣ p := ⟨b ^ 2, by linarith⟩
    rcases hp.eq_one_or_self_of_dvd 2 this with h1 | hs <;> (have := hp.one_lt; rcases hp8 with h | h <;> omega)
  have hb : 0 < b := by
    by_contra h; have hb0 : b = 0 := by omega
    subst hb0; simp [pow_two] at hab
    rcases hp.eq_one_or_self_of_dvd a ⟨a, hab⟩ with h1 | hs
    · rw [h1] at hab; have := hp.one_lt; omega
    · rw [hs] at hab; nlinarith [hp.one_lt]
  exact ⟨a, b, ha, hb, hab⟩

private lemma two_sq_of_all_one_three_mod_eight {k : ℕ} (hk : 1 < k) (hsf : Squarefree k)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ k → r % 8 = 1 ∨ r % 8 = 3) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a ^ 2 + 2 * b ^ 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hp8 := hpr p hp hpk
    obtain ⟨a, b, ha, hb, hab⟩ := prime_rep_two_sq hp hp8
    obtain ⟨q, rfl⟩ := hpk
    have hq_ge : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h; simp [h] at hk))
    rcases eq_or_lt_of_le hq_ge with rfl | hq
    · exact ⟨a, b, ha, hb, by rw [mul_one, hab]⟩
    · have hqlt : q < p * q := lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hqsf : Squarefree q := hsf.squarefree_of_dvd ⟨p, by ring⟩
      have hqpr : ∀ r : ℕ, r.Prime → r ∣ q → r % 8 = 1 ∨ r % 8 = 3 :=
        fun r hr hrq => hpr r hr (dvd_mul_of_dvd_right hrq p)
      obtain ⟨c, d, hc, hd, hcd⟩ := ih q hqlt hq hqsf hqpr
      have hp_nd_q : ¬ (p ∣ q) := by
        intro hpq
        have : IsUnit p := hsf p (by obtain ⟨t, ht⟩ := hpq; exact ⟨t, by rw [ht]; ring⟩)
        exact hp.not_isUnit this
      have hy_ne : a * d ≠ b * c := by
        intro heq
        have hmul : p * d ^ 2 = b ^ 2 * q := by
          calc p * d ^ 2 = (a ^ 2 + 2 * b ^ 2) * d ^ 2 := by rw [← hab]
            _ = (a * d) ^ 2 + 2 * (b * d) ^ 2 := by ring
            _ = (b * c) ^ 2 + 2 * (b * d) ^ 2 := by rw [heq]
            _ = b ^ 2 * (c ^ 2 + 2 * d ^ 2) := by ring
            _ = b ^ 2 * q := by rw [← hcd]
        have hpb : ¬ (p ∣ b) := by
          intro h; have hle : p ≤ b := Nat.le_of_dvd hb h
          nlinarith [hab, hp.one_lt]
        have hp_bq : p ∣ b ^ 2 * q := ⟨d ^ 2, hmul.symm⟩
        exact hp_nd_q ((hp.dvd_mul.mp hp_bq).resolve_left (fun h => hpb (hp.dvd_of_dvd_pow h)))
      refine ⟨a * c + 2 * b * d, Int.natAbs ((a : ℤ) * d - b * c), by positivity,
        Int.natAbs_pos.mpr (by intro h; exact hy_ne (by omega)), ?_⟩
      zify; rw [sq_abs, hab, hcd]; push_cast; ring

private lemma two_sq_composite_two_reps {k : ℕ} (h1 : 1 < k) (hc : ¬ k.Prime) (hsf : Squarefree k)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ k → r % 8 = 1 ∨ r % 8 = 3) :
    ∃ x₁ y₁ x₂ y₂ : ℕ,
      0 < x₁ ∧ 0 < y₁ ∧ k = x₁ ^ 2 + 2 * y₁ ^ 2 ∧
      0 < x₂ ∧ 0 < y₂ ∧ k = x₂ ^ 2 + 2 * y₂ ^ 2 ∧
      y₁ ≠ y₂ ∧ x₁ ≠ x₂ := by
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  obtain ⟨q, hqeq⟩ := hpk
  have hqgt : 1 < q := by
    by_contra h
    have : q = 1 := by
      have : q ≠ 0 := by intro hz; simp [hz] at hqeq; omega
      omega
    subst this; rw [mul_one] at hqeq; exact hc (hqeq ▸ hp)
  have hqsf : Squarefree q := hsf.squarefree_of_dvd ⟨p, by rw [hqeq]; ring⟩
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 := hpr p hp ⟨q, hqeq⟩
  have hqpr : ∀ r : ℕ, r.Prime → r ∣ q → r % 8 = 1 ∨ r % 8 = 3 :=
    fun r hr hrq => hpr r hr (by rw [hqeq]; exact dvd_mul_of_dvd_right hrq p)
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := prime_rep_two_sq hp hp8
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂⟩ := two_sq_of_all_one_three_mod_eight hqgt hqsf hqpr
  have hp_nd_q : ¬ (p ∣ q) := by
    intro hpq
    have : IsUnit p := hsf p (by rw [hqeq]; obtain ⟨t, ht⟩ := hpq; exact ⟨t, by rw [ht]; ring⟩)
    exact hp.not_isUnit this
  have hpa : ¬ (p ∣ a₁) := by
    intro h; have hle : p ≤ a₁ := Nat.le_of_dvd ha₁ h; nlinarith [hab₁, hp.one_lt]
  have hpb : ¬ (p ∣ b₁) := by
    intro h; have hle : p ≤ b₁ := Nat.le_of_dvd hb₁ h; nlinarith [hab₁, hp.one_lt]
  have hy1_ne : a₁ * b₂ ≠ b₁ * a₂ := by
    intro heq
    have hmul : p * b₂ ^ 2 = b₁ ^ 2 * q := by
      calc p * b₂ ^ 2 = (a₁ ^ 2 + 2 * b₁ ^ 2) * b₂ ^ 2 := by rw [← hab₁]
        _ = (a₁ * b₂) ^ 2 + 2 * (b₁ * b₂) ^ 2 := by ring
        _ = (b₁ * a₂) ^ 2 + 2 * (b₁ * b₂) ^ 2 := by rw [heq]
        _ = b₁ ^ 2 * (a₂ ^ 2 + 2 * b₂ ^ 2) := by ring
        _ = b₁ ^ 2 * q := by rw [← hab₂]
    exact hp_nd_q ((hp.dvd_mul.mp ⟨b₂ ^ 2, hmul.symm⟩).resolve_left (fun h => hpb (hp.dvd_of_dvd_pow h)))
  have hx2_ne : a₁ * a₂ ≠ 2 * b₁ * b₂ := by
    intro heq
    have hmul : p * a₂ ^ 2 = 2 * b₁ ^ 2 * q := by
      calc p * a₂ ^ 2 = (a₁ ^ 2 + 2 * b₁ ^ 2) * a₂ ^ 2 := by rw [← hab₁]
        _ = (a₁ * a₂) ^ 2 + 2 * (b₁ * a₂) ^ 2 := by ring
        _ = (2 * b₁ * b₂) ^ 2 + 2 * (b₁ * a₂) ^ 2 := by rw [heq]
        _ = 2 * b₁ ^ 2 * (a₂ ^ 2 + 2 * b₂ ^ 2) := by ring
        _ = 2 * b₁ ^ 2 * q := by rw [← hab₂]
    have h1' : p ∣ 2 * b₁ ^ 2 * q := ⟨a₂ ^ 2, hmul.symm⟩
    have h2' : p ∣ 2 * b₁ ^ 2 ∨ p ∣ q := hp.dvd_mul.mp h1'
    rcases h2' with h2b | hq'
    · rcases hp.dvd_mul.mp h2b with h2 | hb2
      · have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2; rcases hp8 with h | h <;> (have := hp.one_lt; omega)
      · exact hpb (hp.dvd_of_dvd_pow hb2)
    · exact hp_nd_q hq'
  let x₁ := a₁ * a₂ + 2 * b₁ * b₂
  let y₁ := Int.natAbs ((a₁ : ℤ) * b₂ - b₁ * a₂)
  let x₂ := Int.natAbs ((a₁ : ℤ) * a₂ - 2 * b₁ * b₂)
  let y₂ := a₁ * b₂ + b₁ * a₂
  have hsq1 : k = x₁ ^ 2 + 2 * y₁ ^ 2 := by
    rw [hqeq]; zify; dsimp only [x₁, y₁]; push_cast; rw [sq_abs, hab₁, hab₂]; push_cast; ring
  have hsq2 : k = x₂ ^ 2 + 2 * y₂ ^ 2 := by
    rw [hqeq]; zify; dsimp only [x₂, y₂]; push_cast; rw [sq_abs, hab₁, hab₂]; push_cast; ring
  have hy_ne : y₁ ≠ y₂ := by
    intro heq
    have hsq : (y₁ : ℤ) ^ 2 = (y₂ : ℤ) ^ 2 := by exact_mod_cast congrArg (· ^ 2) heq
    dsimp only [y₁, y₂] at hsq
    rw [Int.natCast_natAbs, sq_abs] at hsq
    push_cast at hsq
    have h4 : 4 * (((a₁ : ℤ) * b₂) * (b₁ * a₂)) = 0 := by linear_combination -hsq
    have hpos : (0 : ℤ) < 4 * (((a₁ : ℤ) * b₂) * (b₁ * a₂)) := by positivity
    linarith
  have hx_ne : x₁ ≠ x₂ := by
    intro heq
    have : y₁ ^ 2 = y₂ ^ 2 := by rw [heq] at hsq1; linarith
    exact hy_ne (by nlinarith)
  exact ⟨x₁, y₁, x₂, y₂, by dsimp [x₁]; positivity,
    Int.natAbs_pos.mpr (by intro h; apply hy1_ne; zify; linarith), hsq1,
    Int.natAbs_pos.mpr (by intro h; apply hx2_ne; zify; linarith), by dsimp [y₂]; positivity, hsq2,
    hy_ne, hx_ne⟩

private lemma two_sq_odd_two {m : ℕ} (h1 : 1 < m) (hc : ¬ m.Prime) (hsf : Squarefree m)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ m → r % 8 = 1 ∨ r % 8 = 3) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  obtain ⟨x₁, y₁, x₂, y₂, _, hy1, h1s, _, hy2, h2s, hyne, _⟩ :=
    two_sq_composite_two_reps h1 hc hsf hpr
  refine ⟨(0, y₁, x₁, y₁), (0, y₂, x₂, y₂), ?_,
    rep_F2 hy1 (by linarith), rep_F2 hy2 (by linarith)⟩
  intro heq; exact hyne (congrArg (fun v => v.2.1) heq)

private lemma two_sq_even_two {m : ℕ} (h2 : 2 ∣ m) (hsf : Squarefree m)
    (hc : ¬ (m / 2).Prime) (h1 : 1 < m / 2)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ m / 2 → r % 8 = 1 ∨ r % 8 = 3) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  let k := m / 2
  have hm : m = 2 * k := (Nat.mul_div_cancel' h2).symm
  have hksf : Squarefree k := hsf.squarefree_of_dvd ⟨2, by linarith⟩
  obtain ⟨x₁, y₁, x₂, y₂, hx1, _, h1s, hx2, _, h2s, _, hxne⟩ :=
    two_sq_composite_two_reps h1 hc hksf hpr
  refine ⟨(0, x₁, 2 * y₁, x₁), (0, x₂, 2 * y₂, x₂), ?_,
    rep_F2 hx1 (by rw [hm]; dsimp [k]; rw [h1s]; ring), rep_F2 hx2 (by rw [hm]; dsimp [k]; rw [h2s]; ring)⟩
  intro heq; exact hxne (congrArg (fun v => v.2.1) heq)

/-! ### `Z[√-3]` representations (`a^2 + 3 * b^2`) -/

private lemma eisenstein_prime_rep {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  have hpow3 : (u : ZMod p) ^ 3 = 1 := by
    have h1 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    rw [← Units.val_pow_eq_pow_val, h1]; rfl
  have hne1 : (u : ZMod p) ≠ 1 := by
    intro h; have : u = 1 := Units.ext h; rw [this, orderOf_one] at hu; omega
  have hquad : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
    have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      linear_combination hpow3
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hne1
    · exact h
  let r : ℕ := (u : ZMod p).val
  have hr_eq : (r : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
  have hr_quad : (p : ℤ) ∣ (r : ℤ) ^ 2 + r + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hr_eq]; exact hquad
  let k : ℕ := Nat.sqrt p
  have hk_lt : k * k < p := by
    have hle : k * k ≤ p := Nat.sqrt_le p
    refine lt_of_le_of_ne hle ?_
    intro heq
    rcases hp.eq_one_or_self_of_dvd k ⟨k, heq.symm⟩ with h1 | hs
    · rw [h1] at heq; nlinarith [hp.one_lt]
    · rw [hs] at heq; nlinarith [hp.one_lt]
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]; simpa using Nat.lt_succ_sqrt p
  let f : Fin (k + 1) × Fin (k + 1) → ZMod p :=
    fun v => (v.1.val : ZMod p) - (r : ZMod p) * (v.2.val : ZMod p)
  obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (i₁.val : ℤ) - i₂.val
  let y : ℤ := (j₁.val : ℤ) - j₂.val
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h; apply hne
    have h1 : i₁.val = i₂.val := by dsimp only [x] at h; omega
    have h2 : j₁.val = j₂.val := by dsimp only [y] at h; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hdiv : (p : ℤ) ∣ x - (r : ℤ) * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp [x, y]; push_cast; dsimp [f] at heq
    linear_combination heq
  have hdvdQ : (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2 := by
    obtain ⟨t, ht⟩ := hdiv; obtain ⟨s, hs⟩ := hr_quad
    refine ⟨t * (x + (r : ℤ) * y + y) + s * y ^ 2, ?_⟩
    linear_combination (x + (r : ℤ) * y + y) * ht + y ^ 2 * hs
  have hQpos : 0 < x ^ 2 + x * y + y ^ 2 := by
    rcases hxy_ne with hx | hy
    · by_cases h0 : y = 0
      · rw [h0]; nlinarith [sq_pos_of_ne_zero hx]
      · nlinarith [sq_nonneg (2 * x + y), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (2 * x + y), sq_pos_of_ne_zero hy]
  have hx_bd : |x| ≤ k := by have := i₁.isLt; have := i₂.isLt; rw [abs_le]; constructor <;> omega
  have hy_bd : |y| ≤ k := by have := j₁.isLt; have := j₂.isLt; rw [abs_le]; constructor <;> omega
  have hQlt : x ^ 2 + x * y + y ^ 2 < 3 * (p : ℤ) := by
    have h1 : x ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hx_bd]
    have h2 : y ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hy_bd]
    have h3 : x * y ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hx_bd, abs_le.mp hy_bd]
    have hk_lt_z : (k : ℤ) ^ 2 < p := by
      have : (k : ℤ) * k < p := by exact_mod_cast hk_lt
      nlinarith
    linarith
  obtain ⟨c, hc⟩ := hdvdQ
  have hc_pos : 0 < c := by nlinarith [hp.pos]
  have hc_lt : c < 3 := by nlinarith [hp.pos]
  rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl
  · exact ⟨x, y, by linarith⟩
  · exfalso
    have hp_odd : (p : ℤ) % 2 = 1 := by
      have : p ≠ 2 := by intro h; subst h; omega
      have := hp.eq_two_or_odd.resolve_left this; omega
    have hmod4 : (x ^ 2 + x * y + y ^ 2) % 4 ≠ 2 := by
      have hx_split : x = 2 * (x / 2) + x % 2 := by omega
      have hy_split : y = 2 * (y / 2) + y % 2 := by omega
      rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx2 | hx2 <;>
        rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy2 | hy2 <;>
        (rw [hx_split, hy_split, hx2, hy2]; ring_nf; omega)
    omega

private lemma prime_rep_three_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + 3 * b ^ 2 := by
  obtain ⟨x, y, hxy⟩ := eisenstein_prime_rep hp hp3
  have hz : ∃ u v : ℤ, u ^ 2 + 3 * v ^ 2 = p := by
    by_cases hy : (2 : ℤ) ∣ y
    · obtain ⟨v, rfl⟩ := hy
      exact ⟨x + v, v, by linarith⟩
    · by_cases hx : (2 : ℤ) ∣ x
      · obtain ⟨v, rfl⟩ := hx
        exact ⟨y + v, v, by linarith⟩
      · have h1 : (2 : ℤ) ∣ x - y := by omega
        have h2 : (2 : ℤ) ∣ x + y := by omega
        obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2
        exact ⟨u, v, by linarith [show (2 * u) ^ 2 + 3 * (2 * v) ^ 2 = 4 * (x ^ 2 + x * y + y ^ 2) by rw [← hu, ← hv]; ring]⟩
  obtain ⟨u, v, huv⟩ := hz
  let a := Int.natAbs u; let b := Int.natAbs v
  have hab : p = a ^ 2 + 3 * b ^ 2 := by zify; dsimp [a, b]; rw [Int.natCast_natAbs, sq_abs, Int.natCast_natAbs, sq_abs]; linarith
  have ha : 0 < a := by
    by_contra h; have ha0 : a = 0 := by omega
    rw [ha0] at hab; simp at hab
    have : 3 ∣ p := ⟨b ^ 2, by linarith⟩
    rcases hp.eq_one_or_self_of_dvd 3 this with h1 | hs <;> (have := hp.one_lt; omega)
  have hb : 0 < b := by
    by_contra h; have hb0 : b = 0 := by omega
    rw [hb0] at hab; simp [pow_two] at hab
    rcases hp.eq_one_or_self_of_dvd a ⟨a, hab⟩ with h1 | hs
    · rw [h1] at hab; have := hp.one_lt; omega
    · rw [hs] at hab; nlinarith [hp.one_lt]
  exact ⟨a, b, ha, hb, hab⟩

private lemma three_sq_of_all_three_or_one_mod_three {k : ℕ} (hk : 1 < k) (hsf : Squarefree k)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ k → r = 3 ∨ r % 3 = 1) :
    ∃ a b : ℕ, 0 < b ∧ k = a ^ 2 + 3 * b ^ 2 := by
  by_cases h3 : 3 ∣ k
  · obtain ⟨r, rfl⟩ := h3
    have hr_ge : 1 ≤ r := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h; simp [h] at hk))
    rcases eq_or_lt_of_le hr_ge with rfl | hr
    · exact ⟨0, 1, by norm_num, by norm_num⟩
    · have hrsf : Squarefree r := hsf.squarefree_of_dvd ⟨3, by ring⟩
      have hrpr : ∀ q : ℕ, q.Prime → q ∣ r → q = 3 ∨ q % 3 = 1 :=
        fun q hq hqr => hpr q hq (dvd_mul_of_dvd_right hqr 3)
      obtain ⟨c, d, hd, hcd⟩ := three_sq_of_all_three_or_one_mod_three hr hrsf hrpr
      have h3_nd_r : ¬ (3 ∣ r) := by
        intro h3r
        have : IsUnit 3 := hsf 3 (by obtain ⟨t, ht⟩ := h3r; exact ⟨t, by rw [ht]; ring⟩)
        exact Nat.prime_three.not_isUnit this
      have hc_pos : 0 < c := by
        by_contra h; have : c = 0 := by omega
        subst this; simp at hcd; exact h3_nd_r ⟨d ^ 2, by linarith⟩
      exact ⟨3 * d, c, hc_pos, by rw [hcd]; ring⟩
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
      have hp3 : p % 3 = 1 := (hpr p hp hpk).resolve_left (by intro h; subst h; exact h3 hpk)
      obtain ⟨a, b, ha, hb, hab⟩ := prime_rep_three_sq hp hp3
      obtain ⟨q, rfl⟩ := hpk
      have hq_ge : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h; simp [h] at hk))
      rcases eq_or_lt_of_le hq_ge with rfl | hq
      · exact ⟨a, b, hb, by rw [mul_one, hab]⟩
      · have hqlt : q < p * q := lt_mul_of_one_lt_left (by omega) hp.one_lt
        have hqsf : Squarefree q := hsf.squarefree_of_dvd ⟨p, by ring⟩
        have h3q : ¬ (3 ∣ q) := fun h => h3 (dvd_mul_of_dvd_right h p)
        have hqpr : ∀ r : ℕ, r.Prime → r ∣ q → r = 3 ∨ r % 3 = 1 :=
          fun r hr hrq => hpr r hr (dvd_mul_of_dvd_right hrq p)
        obtain ⟨c, d, hd, hcd⟩ := ih q hqlt hq hqsf hqpr h3q
        have hc_pos : 0 < c := by
          by_contra h; have : c = 0 := by omega
          subst this; simp at hcd; exact h3q ⟨d ^ 2, by linarith⟩
        have hp_nd_q : ¬ (p ∣ q) := by
          intro hpq
          have : IsUnit p := hsf p (by obtain ⟨t, ht⟩ := hpq; exact ⟨t, by rw [ht]; ring⟩)
          exact hp.not_isUnit this
        have hpb : ¬ (p ∣ b) := by
          intro h; have hle : p ≤ b := Nat.le_of_dvd hb h; nlinarith [hab, hp.one_lt]
        have hy_ne : a * d ≠ b * c := by
          intro heq
          have hmul : p * d ^ 2 = b ^ 2 * q := by
            calc p * d ^ 2 = (a ^ 2 + 3 * b ^ 2) * d ^ 2 := by rw [← hab]
              _ = (a * d) ^ 2 + 3 * (b * d) ^ 2 := by ring
              _ = (b * c) ^ 2 + 3 * (b * d) ^ 2 := by rw [heq]
              _ = b ^ 2 * (c ^ 2 + 3 * d ^ 2) := by ring
              _ = b ^ 2 * q := by rw [← hcd]
          exact hp_nd_q ((hp.dvd_mul.mp ⟨d ^ 2, hmul.symm⟩).resolve_left (fun h => hpb (hp.dvd_of_dvd_pow h)))
        exact ⟨a * c + 3 * b * d, Int.natAbs ((a : ℤ) * d - b * c),
          Int.natAbs_pos.mpr (by intro h; exact hy_ne (by omega)),
          by zify; rw [sq_abs, hab, hcd]; push_cast; ring⟩
termination_by k

private lemma three_sq_two_reps {m : ℕ} (hsf : Squarefree m)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1)
    {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hpm : p ∣ m) (hgt : p < m) (hnot3p : m ≠ 3 * p) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  obtain ⟨q, hqeq⟩ := hpm
  have hqgt : 1 < q := by
    by_contra h
    have hq0 : q ≠ 0 := by intro hz; simp [hz] at hqeq; omega
    have : q = 1 := by omega
    subst this; rw [mul_one] at hqeq; omega
  have hqsf : Squarefree q := hsf.squarefree_of_dvd ⟨p, by rw [hqeq]; ring⟩
  have hqpr : ∀ r : ℕ, r.Prime → r ∣ q → r = 3 ∨ r % 3 = 1 :=
    fun r hr hrq => hpr r hr (by rw [hqeq]; exact dvd_mul_of_dvd_right hrq p)
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := prime_rep_three_sq hp hp3
  -- Ensure q has a positive first coordinate (true unless q = 3, excluded by hnot3p)
  have hq_ne3 : q ≠ 3 := by intro h; subst h; exact hnot3p (by linarith)
  obtain ⟨a₂, b₂, hb₂, hab₂⟩ := three_sq_of_all_three_or_one_mod_three hqgt hqsf hqpr
  have ha₂ : 0 < a₂ := by
    by_contra h; have : a₂ = 0 := by omega
    subst this; simp at hab₂
    have hb1 : b₂ = 1 := Nat.isUnit_iff.mp (hsf b₂ (by rw [hqeq, hab₂]; exact ⟨3 * p, by ring⟩))
    subst hb1; exact hq_ne3 (by omega)
  have hp_nd_q : ¬ (p ∣ q) := by
    intro hpq
    have : IsUnit p := hsf p (by rw [hqeq]; obtain ⟨t, ht⟩ := hpq; exact ⟨t, by rw [ht]; ring⟩)
    exact hp.not_isUnit this
  have hpb : ¬ (p ∣ b₁) := by
    intro h; have hle : p ≤ b₁ := Nat.le_of_dvd hb₁ h; nlinarith [hab₁, hp.one_lt]
  have hy1_ne : a₁ * b₂ ≠ b₁ * a₂ := by
    intro heq
    have hmul : p * b₂ ^ 2 = b₁ ^ 2 * q := by
      calc p * b₂ ^ 2 = (a₁ ^ 2 + 3 * b₁ ^ 2) * b₂ ^ 2 := by rw [← hab₁]
        _ = (a₁ * b₂) ^ 2 + 3 * (b₁ * b₂) ^ 2 := by ring
        _ = (b₁ * a₂) ^ 2 + 3 * (b₁ * b₂) ^ 2 := by rw [heq]
        _ = b₁ ^ 2 * (a₂ ^ 2 + 3 * b₂ ^ 2) := by ring
        _ = b₁ ^ 2 * q := by rw [← hab₂]
    exact hp_nd_q ((hp.dvd_mul.mp ⟨b₂ ^ 2, hmul.symm⟩).resolve_left (fun h => hpb (hp.dvd_of_dvd_pow h)))
  let x₁ := a₁ * a₂ + 3 * b₁ * b₂
  let y₁ := Int.natAbs ((a₁ : ℤ) * b₂ - b₁ * a₂)
  let x₂ := Int.natAbs ((a₁ : ℤ) * a₂ - 3 * b₁ * b₂)
  let y₂ := a₁ * b₂ + b₁ * a₂
  have hsq1 : m = 3 * y₁ ^ 2 + x₁ ^ 2 := by
    rw [hqeq]; zify; dsimp only [x₁, y₁]; push_cast; rw [sq_abs, hab₁, hab₂]; push_cast; ring
  have hsq2 : m = 3 * y₂ ^ 2 + x₂ ^ 2 := by
    rw [hqeq]; zify; dsimp only [x₂, y₂]; push_cast; rw [sq_abs, hab₁, hab₂]; push_cast; ring
  have hy_ne : y₁ ≠ y₂ := by
    intro heq
    have hsq : (y₁ : ℤ) ^ 2 = (y₂ : ℤ) ^ 2 := by exact_mod_cast congrArg (· ^ 2) heq
    dsimp only [y₁, y₂] at hsq
    rw [Int.natCast_natAbs, sq_abs] at hsq
    push_cast at hsq
    have h4 : 4 * (((a₁ : ℤ) * b₂) * (b₁ * a₂)) = 0 := by linear_combination -hsq
    have hpos : (0 : ℤ) < 4 * (((a₁ : ℤ) * b₂) * (b₁ * a₂)) := by positivity
    linarith
  refine ⟨(y₁, y₁, x₁, y₁), (y₂, y₂, x₂, y₂), ?_,
    rep_F3 (Int.natAbs_pos.mpr (by intro h; exact hy1_ne (by omega))) hsq1,
    rep_F3 (by dsimp [y₂]; positivity) hsq2⟩
  intro heq; exact hy_ne (congrArg (fun v => v.2.1) heq)

/-! ### Cross-family overlaps -/

private lemma prime_19_mod_24_two {p : ℕ} (hp : p.Prime) (hp24 : p % 24 = 19) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents p v₁ ∧ Represents p v₂ := by
  obtain ⟨a₁, b₁, _, hb₁, hab₁⟩ := prime_rep_two_sq hp (Or.inr (by omega))
  obtain ⟨a₂, b₂, _, hb₂, hab₂⟩ := prime_rep_three_sq hp (by omega)
  refine ⟨(0, b₁, a₁, b₁), (b₂, b₂, a₂, b₂), ?_,
    rep_F2 hb₁ (by linarith), rep_F3 hb₂ (by linarith)⟩
  intro heq
  have : 0 = b₂ := congrArg Prod.fst heq
  omega

private lemma three_mul_prime_1_mod_12_two {p : ℕ} (hp : p.Prime) (hp12 : p % 12 = 1) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (3 * p) v₁ ∧ Represents (3 * p) v₂ := by
  obtain ⟨a, b, ha, hb, hab⟩ := prime_rep_three_sq hp (by omega)
  have h1 : Represents (3 * p) (a, a, 3 * b, a) := rep_F3 ha (by rw [hab]; ring)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
  let u₀ := min u v; let v₀ := max u v
  have hsum : p = u₀ ^ 2 + v₀ ^ 2 := by
    rw [← huv]; dsimp [u₀, v₀]
    rcases le_total u v with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h]; ring
  have hlt : u₀ < v₀ := by
    refine lt_of_le_of_ne min_le_max ?_
    intro heq; rw [heq] at hsum; omega
  have h2 : Represents (3 * p) (u₀, v₀, v₀ - u₀, u₀ + v₀) :=
    rep_F4 (by omega) hlt.le (by rw [hsum])
  refine ⟨(a, a, 3 * b, a), (u₀, v₀, v₀ - u₀, u₀ + v₀), ?_, h1, h2⟩
  intro heq
  have e1 : a = u₀ := congrArg Prod.fst heq
  have e2 : a = v₀ := congrArg (fun v => v.2.1) heq
  omega

/-! ### Unconditional primitive odd-prime lifts (`p^2 * m`) -/

private lemma prime_sq_F1 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p ^ 2 = a ^ 2 + b ^ 2 ∧ ¬ (p ∣ a ∧ p ∣ b) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
  have hu : 0 < u := by
    by_contra h; have : u = 0 := by omega
    subst this; simp [pow_two] at huv
    rcases hp.eq_one_or_self_of_dvd v ⟨v, huv.symm⟩ with h1 | hs
    · rw [h1] at huv; have := hp.one_lt; omega
    · rw [hs] at huv; nlinarith [hp.one_lt]
  have hv : 0 < v := by
    by_contra h; have : v = 0 := by omega
    subst this; simp [pow_two] at huv
    rcases hp.eq_one_or_self_of_dvd u ⟨u, huv.symm⟩ with h1 | hs
    · rw [h1] at huv; have := hp.one_lt; omega
    · rw [hs] at huv; nlinarith [hp.one_lt]
  have hne : u ≠ v := by intro h; subst h; omega
  let a := Int.natAbs ((u : ℤ) ^ 2 - v ^ 2)
  let b := 2 * u * v
  have hsq : p ^ 2 = a ^ 2 + b ^ 2 := by zify; dsimp [a, b]; rw [Int.natCast_natAbs, sq_abs, ← huv]; push_cast; ring
  have hpu : ¬ (p ∣ u) := by intro h; have := Nat.le_of_dvd hu h; nlinarith [huv, hp.one_lt]
  have hpv : ¬ (p ∣ v) := by intro h; have := Nat.le_of_dvd hv h; nlinarith [huv, hp.one_lt]
  have hpb : ¬ (p ∣ b) := by
    intro h
    rcases hp.dvd_mul.mp h with h2u | hv'
    · rcases hp.dvd_mul.mp h2u with h2 | hu'
      · have := Nat.le_of_dvd (by norm_num) h2; have := hp.one_lt; omega
      · exact hpu hu'
    · exact hpv hv'
  refine ⟨a, b, Int.natAbs_pos.mpr (by
      intro h
      have hsq_z : (u : ℤ) ^ 2 = v ^ 2 := by linarith
      have hsq_n : u ^ 2 = v ^ 2 := by exact_mod_cast hsq_z
      exact hne (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_n)),
    by positivity, hsq, fun ⟨_, hb'⟩ => hpb hb'⟩

private lemma prime_sq_F2 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p ^ 2 = a ^ 2 + 2 * b ^ 2 ∧ ¬ (p ∣ a ∧ p ∣ b) := by
  obtain ⟨u, v, hu, hv, huv⟩ := prime_rep_two_sq hp hp8
  let a := Int.natAbs ((u : ℤ) ^ 2 - 2 * v ^ 2)
  let b := 2 * u * v
  have hsq : p ^ 2 = a ^ 2 + 2 * b ^ 2 := by zify; dsimp [a, b]; rw [Int.natCast_natAbs, sq_abs, huv]; push_cast; ring
  have ha_pos : 0 < a := by
    apply Int.natAbs_pos.mpr; intro h
    have heq : u ^ 2 = 2 * v ^ 2 := by exact_mod_cast (by linarith : (u : ℤ) ^ 2 = 2 * v ^ 2)
    have h2u : 2 ∣ u := Nat.prime_two.dvd_of_dvd_pow ⟨v ^ 2, heq⟩
    obtain ⟨u', hu'⟩ := h2u
    have : 2 ∣ p := ⟨2 * u' ^ 2 + v ^ 2, by rw [huv, hu']; ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 this with h1 | hs <;> omega
  have hpu : ¬ (p ∣ u) := by intro h; have := Nat.le_of_dvd hu h; nlinarith [huv, hp.one_lt]
  have hpv : ¬ (p ∣ v) := by intro h; have := Nat.le_of_dvd hv h; nlinarith [huv, hp.one_lt]
  have hpb : ¬ (p ∣ b) := by
    intro h
    rcases hp.dvd_mul.mp h with h2u | hv'
    · rcases hp.dvd_mul.mp h2u with h2 | hu'
      · have := Nat.le_of_dvd (by norm_num) h2; rcases hp8 with h | h <;> (have := hp.one_lt; omega)
      · exact hpu hu'
    · exact hpv hv'
  exact ⟨a, b, ha_pos, by positivity, hsq, fun ⟨_, hb'⟩ => hpb hb'⟩

private lemma prime_sq_F3 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p ^ 2 = a ^ 2 + 3 * b ^ 2 ∧ ¬ (p ∣ a ∧ p ∣ b) := by
  obtain ⟨u, v, hu, hv, huv⟩ := prime_rep_three_sq hp hp3
  let a := Int.natAbs ((u : ℤ) ^ 2 - 3 * v ^ 2)
  let b := 2 * u * v
  have hsq : p ^ 2 = a ^ 2 + 3 * b ^ 2 := by zify; dsimp [a, b]; rw [Int.natCast_natAbs, sq_abs, huv]; push_cast; ring
  have ha_pos : 0 < a := by
    apply Int.natAbs_pos.mpr; intro h
    have heq : u ^ 2 = 3 * v ^ 2 := by exact_mod_cast (by linarith : (u : ℤ) ^ 2 = 3 * v ^ 2)
    have h3u : 3 ∣ u := Nat.prime_three.dvd_of_dvd_pow ⟨v ^ 2, heq⟩
    obtain ⟨u', hu'⟩ := h3u
    have : 3 ∣ p := ⟨3 * u' ^ 2 + v ^ 2, by rw [huv, hu']; ring⟩
    rcases hp.eq_one_or_self_of_dvd 3 this with h1 | hs <;> omega
  have hpu : ¬ (p ∣ u) := by intro h; have := Nat.le_of_dvd hu h; nlinarith [huv, hp.one_lt]
  have hpv : ¬ (p ∣ v) := by intro h; have := Nat.le_of_dvd hv h; nlinarith [huv, hp.one_lt]
  have hpb : ¬ (p ∣ b) := by
    intro h
    rcases hp.dvd_mul.mp h with h2u | hv'
    · rcases hp.dvd_mul.mp h2u with h2 | hu'
      · have := Nat.le_of_dvd (by norm_num) h2; have := hp.one_lt; omega
      · exact hpu hu'
    · exact hpv hv'
  exact ⟨a, b, ha_pos, by positivity, hsq, fun ⟨_, hb'⟩ => hpb hb'⟩

private lemma prim_lift_1 {p : ℕ} (hp : p.Prime) (hp24 : p % 24 ≠ 23) (hp_odd : 3 ≤ p) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 1) (x, y, z, w) ∧ ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  by_cases h3 : p = 3
  · subst h3; exact ⟨0, 2, 1, 2, rep_F2 (by norm_num) (by norm_num), by decide⟩
  by_cases h4 : p % 4 = 1
  · obtain ⟨a, b, _, hb, hsq, hnp⟩ := prime_sq_F1 hp h4
    exact ⟨0, a, 0, b, rep_F1 hb (by linarith), fun ⟨_, ha, _, hb'⟩ => hnp ⟨ha, hb'⟩⟩
  · have hmod : p % 8 = 3 ∨ p % 24 = 7 := by
      have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases this with h0 | h1 | h2
      · exfalso
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
        omega
      · by_cases h8 : p % 8 = 3
        · exact Or.inl h8
        · have : p % 8 = 7 := by
            have := hp.eq_two_or_odd.resolve_left (by omega); omega
          exact Or.inr (by omega)
      · have := hp.eq_two_or_odd.resolve_left (by omega); omega
    rcases hmod with h8 | h7
    · obtain ⟨a, b, _, hb, hsq, hnp⟩ := prime_sq_F2 hp (Or.inr h8)
      exact ⟨0, b, a, b, rep_F2 hb (by linarith), fun ⟨_, hb', ha, _⟩ => hnp ⟨ha, hb'⟩⟩
    · obtain ⟨a, b, _, hb, hsq, hnp⟩ := prime_sq_F3 hp (by omega)
      exact ⟨b, b, a, b, rep_F3 hb (by linarith), fun ⟨_, hb', ha, _⟩ => hnp ⟨ha, hb'⟩⟩

private lemma prim_lift_2 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 ≠ 7) (hp_odd : 3 ≤ p) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 2) (x, y, z, w) ∧ ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  by_cases h4 : p % 4 = 1
  · obtain ⟨a, b, ha, hb, hsq, hnp⟩ := prime_sq_F1 hp h4
    let X := a + b; let Y := Int.natAbs ((a : ℤ) - b)
    have h2sq : p ^ 2 * 2 = Y ^ 2 + X ^ 2 := by zify; dsimp [X, Y]; rw [Int.natCast_natAbs, sq_abs]; linarith
    refine ⟨0, Y, 0, X, rep_F1 (by dsimp [X]; positivity) h2sq, ?_⟩
    rintro ⟨_, hY, _, hX⟩
    have h2a : p ∣ 2 * a := by
      have : (2 * a : ℤ) = (X : ℤ) + ((a : ℤ) - b) := by dsimp [X]; ring
      have hsub : (p : ℤ) ∣ (a : ℤ) - b := by
        dsimp [Y] at hY; exact_mod_cast (Int.dvd_natAbs.mp (by exact_mod_cast hY))
      have : (p : ℤ) ∣ 2 * a := by rw [this]; exact dvd_add (by exact_mod_cast hX) hsub
      exact_mod_cast this
    have h2b : p ∣ 2 * b := by
      have : (2 * b : ℤ) = (X : ℤ) - ((a : ℤ) - b) := by dsimp [X]; ring
      have hsub : (p : ℤ) ∣ (a : ℤ) - b := by
        dsimp [Y] at hY; exact_mod_cast (Int.dvd_natAbs.mp (by exact_mod_cast hY))
      have : (p : ℤ) ∣ 2 * b := by rw [this]; exact dvd_sub (by exact_mod_cast hX) hsub
      exact_mod_cast this
    have hpa : p ∣ a := (hp.dvd_mul.mp h2a).resolve_left (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    have hpb : p ∣ b := (hp.dvd_mul.mp h2b).resolve_left (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact hnp ⟨hpa, hpb⟩
  · have h8 : p % 8 = 3 := by
      have := hp.eq_two_or_odd.resolve_left (by omega); omega
    obtain ⟨a, b, ha, hb, hsq, hnp⟩ := prime_sq_F2 hp (Or.inr h8)
    refine ⟨0, a, 2 * b, a, rep_F2 ha (by linarith), ?_⟩
    rintro ⟨_, ha', h2b, _⟩
    have hpb : p ∣ b := (hp.dvd_mul.mp h2b).resolve_left (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact hnp ⟨ha', hpb⟩

private lemma prim_lift_F2_seed {p m a₀ b₀ : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1 ∨ p % 8 = 3)
    (hm : m = a₀ ^ 2 + 2 * b₀ ^ 2) (ha0 : 0 < a₀) (hb0 : 0 < b₀) (hnd : ¬ (p ∣ m)) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * m) (x, y, z, w) ∧ ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  obtain ⟨u, v, hu, hv, huv, hnp⟩ := prime_sq_F2 hp hp8
  let X := Int.natAbs ((u : ℤ) * a₀ - 2 * v * b₀)
  let Y := u * b₀ + v * a₀
  have hsq : p ^ 2 * m = 2 * Y ^ 2 + X ^ 2 := by
    have huvz : (p : ℤ) ^ 2 = (u : ℤ) ^ 2 + 2 * v ^ 2 := by exact_mod_cast huv
    have hmz : (m : ℤ) = (a₀ : ℤ) ^ 2 + 2 * b₀ ^ 2 := by exact_mod_cast hm
    zify; dsimp [X, Y]; rw [Int.natCast_natAbs, sq_abs, huvz, hmz]; ring
  refine ⟨0, Y, X, Y, rep_F2 (by dsimp [Y]; positivity) hsq, ?_⟩
  rintro ⟨_, hY, hX, _⟩
  have hXz : (p : ℤ) ∣ (u : ℤ) * a₀ - 2 * v * b₀ :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hX)
  have hYz : (p : ℤ) ∣ (u : ℤ) * b₀ + v * a₀ := by exact_mod_cast hY
  have hpu : (p : ℤ) ∣ (u : ℤ) * m := by
    have : (u : ℤ) * m = a₀ * ((u : ℤ) * a₀ - 2 * v * b₀) + 2 * b₀ * ((u : ℤ) * b₀ + v * a₀) := by
      rw [hm]; push_cast; ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right hXz _) (dvd_mul_of_dvd_right hYz _)
  have hpv : (p : ℤ) ∣ (v : ℤ) * m := by
    have : (v : ℤ) * m = a₀ * ((u : ℤ) * b₀ + v * a₀) - b₀ * ((u : ℤ) * a₀ - 2 * v * b₀) := by
      rw [hm]; push_cast; ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hYz _) (dvd_mul_of_dvd_right hXz _)
  have hpu' : p ∣ u := (hp.dvd_mul.mp (by exact_mod_cast hpu)).resolve_right hnd
  have hpv' : p ∣ v := (hp.dvd_mul.mp (by exact_mod_cast hpv)).resolve_right hnd
  exact hnp ⟨hpu', hpv'⟩

private lemma prim_lift_30 {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hp5 : 5 < p) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 30) (x, y, z, w) ∧ ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  obtain ⟨a, b, ha, hb, hsq, hnp⟩ := prime_sq_F1 hp hp4
  let U := Int.natAbs ((a : ℤ) - 3 * b)
  let V := 3 * a + b
  have h10 : p ^ 2 * 10 = U ^ 2 + V ^ 2 := by
    have hsqz : (p : ℤ) ^ 2 = (a : ℤ) ^ 2 + b ^ 2 := by exact_mod_cast hsq
    zify; dsimp [U, V]; rw [Int.natCast_natAbs, sq_abs, hsqz]; ring
  let u := min U V; let v := max U V
  have h30 : p ^ 2 * 30 = 3 * (u ^ 2 + v ^ 2) := by
    have : u ^ 2 + v ^ 2 = U ^ 2 + V ^ 2 := by
      dsimp [u, v]
      rcases le_total U V with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h]; ring
    linarith
  have hv_pos : 0 < v := lt_of_lt_of_le (by dsimp [V]; positivity) (le_max_right _ _)
  refine ⟨u, v, v - u, u + v, rep_F4 hv_pos min_le_max h30, ?_⟩
  rintro ⟨hu', hv', _, _⟩
  have hUV : p ∣ U ∧ p ∣ V := by
    dsimp [u, v] at hu' hv'
    rcases le_total U V with h | h
    · simpa [min_eq_left h, max_eq_right h] using And.intro hu' hv'
    · simpa [min_eq_right h, max_eq_left h] using And.intro hv' hu'
  have hUz : (p : ℤ) ∣ (a : ℤ) - 3 * b := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hUV.1)
  have hVz : (p : ℤ) ∣ 3 * (a : ℤ) + b := by exact_mod_cast hUV.2
  have h10a : (p : ℤ) ∣ 10 * a := by
    have : 10 * (a : ℤ) = ((a : ℤ) - 3 * b) + 3 * (3 * a + b) := by ring
    rw [this]; exact dvd_add hUz (dvd_mul_of_dvd_right hVz _)
  have h10b : (p : ℤ) ∣ 10 * b := by
    have : 10 * (b : ℤ) = (3 * (a : ℤ) + b) - 3 * (a - 3 * b) := by ring
    rw [this]; exact dvd_sub hVz (dvd_mul_of_dvd_right hUz _)
  have hnd10 : ¬ (p ∣ 10) := by
    intro h; have := Nat.le_of_dvd (by norm_num) h
    have : p = 2 ∨ p = 5 := by
      have : p ∣ 2 * 5 := h
      rcases hp.dvd_mul.mp this with h2 | h5
      · exact Or.inl (by have := Nat.le_of_dvd (by norm_num) h2; omega)
      · exact Or.inr (by have := Nat.le_of_dvd (by norm_num) h5; omega)
    omega
  exact hnp ⟨(hp.dvd_mul.mp (by exact_mod_cast h10a)).resolve_left hnd10,
             (hp.dvd_mul.mp (by exact_mod_cast h10b)).resolve_left hnd10⟩

private lemma prim_lift_31 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hp31 : 31 < p) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 31) (x, y, z, w) ∧ ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  obtain ⟨a, b, ha, hb, hsq, hnp⟩ := prime_sq_F3 hp hp3
  let X := Int.natAbs (2 * (a : ℤ) - 9 * b)
  let Y := 3 * a + 2 * b
  have h31 : p ^ 2 * 31 = 3 * Y ^ 2 + X ^ 2 := by
    have hsqz : (p : ℤ) ^ 2 = (a : ℤ) ^ 2 + 3 * b ^ 2 := by exact_mod_cast hsq
    zify; dsimp [X, Y]; rw [Int.natCast_natAbs, sq_abs, hsqz]; ring
  refine ⟨Y, Y, X, Y, rep_F3 (by dsimp [Y]; positivity) h31, ?_⟩
  rintro ⟨_, hY, hX, _⟩
  have hXz : (p : ℤ) ∣ 2 * (a : ℤ) - 9 * b := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hX)
  have hYz : (p : ℤ) ∣ 3 * (a : ℤ) + 2 * b := by exact_mod_cast hY
  have h31a : (p : ℤ) ∣ 31 * a := by
    have : 31 * (a : ℤ) = 2 * (2 * a - 9 * b) + 9 * (3 * a + 2 * b) := by ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right hXz _) (dvd_mul_of_dvd_right hYz _)
  have h31b : (p : ℤ) ∣ 31 * b := by
    have : 31 * (b : ℤ) = 2 * (3 * a + 2 * b) - 3 * (2 * a - 9 * b) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hYz _) (dvd_mul_of_dvd_right hXz _)
  have hnd31 : ¬ (p ∣ 31) := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  exact hnp ⟨(hp.dvd_mul.mp (by exact_mod_cast h31a)).resolve_left hnd31,
             (hp.dvd_mul.mp (by exact_mod_cast h31b)).resolve_left hnd31⟩

/-! ### Packed finite witness table (all 1 ≤ m < 8192 with m % 4 ≠ 0 outside S17) -/

private lemma table1_chunk_check (base code : ℕ)
    (h : ∀ r : Fin 64,
      let j := base + r.val
      let m := (j / 3) * 4 + (j % 3) + 1
      m ∈ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ) ∨
      (let row := (code >>> (70 * r.val)) % 1180591620717411303424
       let x₁ := row % 128
       let y₁ := (row >>> 7) % 128
       let z₁ := (row >>> 14) % 128
       let w₁ := (row >>> 21) % 128
       let t₁ := (row >>> 28) % 128
       let x₂ := (row >>> 35) % 128
       let y₂ := (row >>> 42) % 128
       let z₂ := (row >>> 49) % 128
       let w₂ := (row >>> 56) % 128
       let t₂ := (row >>> 63) % 128
       0 < w₁ ∧ x₁ ≤ y₁ ∧ m = x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 + w₁ ^ 2 ∧
       2 * x₁ * y₁ + y₁ * z₁ = t₁ ^ 2 + z₁ * w₁ + w₁ * x₁ ∧
       0 < w₂ ∧ x₂ ≤ y₂ ∧ m = x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 + w₂ ^ 2 ∧
       2 * x₂ * y₂ + y₂ * z₂ = t₂ ^ 2 + z₂ * w₂ + w₂ * x₂ ∧
       (x₁, y₁, z₁, w₁) ≠ (x₂, y₂, z₂, w₂)))
    {j : ℕ} (hlo : base ≤ j) (hhi : j < base + 64)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ := by
  have hrow := h ⟨j - base, by omega⟩
  dsimp only at hrow
  have hj : base + (j - base) = j := by omega
  rw [hj] at hrow
  rcases hrow with hmem | hdata
  · exact absurd hmem hnot
  · obtain ⟨hw1, hxy1, hn1, hq1, hw2, hxy2, hn2, hq2, hne⟩ := hdata
    exact ⟨_, _, hne, rep_of_eq hw1 hxy1 hn1 hq1, rep_of_eq hw2 hxy2 hn2 hq2⟩

set_option maxHeartbeats 800000 in
private lemma t1_c0 {j : ℕ} (hlo : 0 ≤ j) (hhi : j < 64)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 0 15071025675967885153000354116111942257349291885899864839001005111758998089960443045264784191065884233552123515060860531871337631078136701079363575003979158202876595703106163657988422946206811917056766128118251009028031511514488291526964876130761312034357708768434994439497865703573168986510183741115938393295679363635676011427071011157636103865028007498410451552371718765863958074646921890549797776934775909634773595484744976157755373108533828995182342331763994967879963097612285348548820546948052000105231770707738851562134234755055474547145280388162164903120431886279923363060048994642482119361044732115542576082690691029815378425690771282409124727198695186086222892225067956775798894169140073893567310711210249175111325564750865566597726076606873613511218773000219292349663426796857885223516527066737275062705408057264426011155893088115449818476861843283050776030204835073791594199884924751915187475092090705437268316247775137558494580959634595422694994228533117654321998435015249259988030230167597526944767614202141181051932487157336385622196761720159571775284417368378343230594242032077932526198318927404050472088419072946039682893078734930382585089908057861079015738884088994025733614750387387514358252686251556896619987118281542911584045240801858772833340142298537886618861192770490092551663985296746473812585981035609907536273950386421760 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c1 {j : ℕ} (hlo : 64 ≤ j) (hhi : j < 128)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 64 17583297637072751178353587054415916966048153636435467311735308849575143882464974888649785839415273172337674955094269312018238723914912834683619850194185483851171804293741996273160000042082450158724375181683139253005987734432812705693143188324359744875837208212733121063212266319555501689107560097630259094258639461906294928155358192667652227915991172572500140936350250100438551370441118567640776854373730038803896078140663263914816718441902483762994506381463953323025760065304720635047263802787462977903558136869824698494250485645259759602199369935770290556546499266522812079868411217497969605684703442993577822689168867344172389782802761950928745877217115552059772710244380763440309482162412031801873439853562352668517577436646009262846817445333354793538063239325589200463324235602677582453941824114533527651381063292395853698548292433011650709485324461611094392806319043253843641534377667920276703724763464398024805939324931102396094506058631022445408216492338330261328058017496509118874490820460158251351150070948786730159196220067367471814547634341687177981340924459022790450113186361296759431817454897519458871971288541588067861977822705398642863103640667997455354729958284637220703334683907441525750105405597125483652644470706188735539315809795105113850646187921873000318391786607433406494789653133114538892912708672252267238595831506502272 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c2 {j : ℕ} (hlo : 128 ≤ j) (hhi : j < 192)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 128 27766984825850190558354131828552233798624239231116465476485224072218150118046590860499004740953106455451096209347680543528944041399595390651190925736645439633611746338810401966475983256477414322536672676086230660612957032329111337612450387091247808723981100541244895364158960120408293955422509905152257390627597032797751402622361755576114104733572220934070973209402261805233010336909430932023146382072632610103624874613765377044667940963860431613873666155507640199153472568283820170219105842331235504758418687546782564389607814776715368000869323168128786244672873934852265329896004893580020495496317103449086516373585583979344724240869956882260857310141841301695362440524349618032562878733808032591884742059918650120671684765427083859760997114797888313118909117516437530223340577601109033229710802533010380367082783118537496156678831465124903486536686422398529309828634060514098312871926986667396259293368754183911435210117055487790868100071059418728383441748969137399091303312774019483290605585408183758053940607855086998765661807294714409189444723750322277265323513852582616542521198000846247971540592633044808957384439188836271688622218733346568041632200838513578578864656792987786949025022130595384000958746038429163963629422328884572338787384123647069875392747159106253435252683801199224060969303991548242952009404567579682705555389975576704 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c3 {j : ℕ} (hlo : 192 ≤ j) (hhi : j < 256)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 192 1301354269967423554094499412622406950471947259040614791209526328983180466658529383182533268722493493252937245568379319400270277181166000657522219475906437036437295176485603591286099250865424037794323878718020283613830228331782899067071051430271013265677356788555670401019970690278874426560399037942338498386322547039695823604688824256433581035752972944930642696929562564684112876455138578231329484273191997502982393586693396321519393441804880001989639434983344917976664718002414979860068174196427262012091294618474390783349469991415197092791833610135426371443479658668739826839997633791188993617288249571178621009238211108712251792217124454142705234201884937800107440877101837701682880507425313549429462101760299587783702478709313482589543778908246415719450875534139007362571644710678570030628638849452615486884756151783252906497294346875718192892006481953950858818082411736709665730953547814103046750072571215845666290618118077755774436144373471761619234183387172996751450965088700358633298583947055499762434954971552863245826837503689299016632380655434784969297130620396316355162140040538667123689501735316608121945054215286702262094885320782671847638241446982042199464578479813879472520172518220177178757968804932568463590383062344125699648158891937835301870778257210822156865023287751154968510606853975625035717874635799846317421698402805090304 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c4 {j : ℕ} (hlo : 256 ≤ j) (hhi : j < 320)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 256 2896335617598082590408162307579591277832581136925926914360779315799429511272891703255645275704943538288604753324112334022645291855725330792122885073563261103593279443625693584521284607242947642448266129818338788234126743306023869191397123061478543038592340968357375869895585008055901970974106093079548655396202902307152019292286141080329076196764170706522491683174593544898288803963371638536128829626659671969002334764409764472942891099549074763125480129318438470551649631468435769871325687609550751794641382851551926041086252757522322224823160976511759455596132075811360772344192718003897420133612015961307842480056450717467554056293919567222737253456434777255733887217382108935078528721182552903936083176569819455531969659637887333334249609737801632571015172098941338871630267855000022141134447548412454581428015841812094217910994816394710574997963691742803369364467650525595739513290158452764910007295781504715736538705674912503888236155987110621678745112761692994184091781931901073534563590626409000296096629639162460006788525852304509327993568539361689548505210393430136296475087536257340266718451452710869804903661686731749956886011178400675437206689530584312958665234286051825512260936370424931600977353470462284293487532552780462963699924197337628495861208705406953966634821854153955861889521349802815737122572149607805323859620730467811712 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c5 {j : ℕ} (hlo : 320 ≤ j) (hhi : j < 384)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 320 4212092999108890935914533246062751438899704248342364348750283306424180920109657003560230018261429681494376126693175427518294883120045128738542998756143399699377309093241828028594307445189428831052251758497825922295870422679082373747948341692919041067075780074650210523013440489196400436137148185667388759638707418979291764824455904488413453996938454993964939559529484341884416358301336226009923198226259328764144232847041969376593378552633190386382138279281255123575062865339549433247402752930653559394013512652417696783874997918153061627333344229361204113063293200120835204113675099083543263106848404871604058518217819286072103628879587647071077460199156174520617881290148405302929457480777795833379195625392541228525771136708526323530179612636576342529978631555724747759453423560426664755066084717875564237410538108034773385409967257632068302028734902455464578911376330958743744703125562604560093794626139972172987590694154615445023112375071648925853018385052046841181633320980568451869265298177600060373403833368876496967449340242734131823287462041949807811286657229076035572884847103832723189240447807840399168758389555182919321207838117995678981581397977032455982843395240781733080824293082691571390329251072193184345913079751032007936479086551583150690191419123960700710889044320887897416995947657850617010108691016275028698666512026956005763 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c6 {j : ℕ} (hlo : 384 ≤ j) (hhi : j < 448)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 384 5154240500229573974044161384363254608666168609126493443568929124282369500681243148783494915514967322222371990302571105461114078528215702625104383534140125143979096461199211747333622240921358873480255156487306006331849777266502169096085928068710630087465005548174019538325878479571065860675403814725617813312799140386774453485873913520872576557977295401829445033594036045876115024153894048819238299441234565835050177687415789120244519680982966448816687537928749636339697606308896034318629807448914090839092665750317190656113609046629099315642741383767388694705137376199382945482359710014402572713386448740404554989318508855469091040663237430743386218416844389954578809266633888544028599543455357114989350279668919426435991615011768197506939541050329319996684807129241832873715163598272358222356039488748011134287888922158727622278868620196771665397945231557036189928370408450541780905874792266296677900008377109413456564973696181473455569058834704163943083250239508277323410168777553338930612658446495806305122414474804291248798141475503255425224961352622289476430361202411052987517278959148063675488955120453735892641822439010953274891003167963004290254436599810913238179508833555677095285374969293805295313615857179833940166285480031837041339929711495429792288212845779269540490069779324800956703466539146236259482928429636469722379740771661464320 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c7 {j : ℕ} (hlo : 448 ≤ j) (hhi : j < 512)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 448 5475518052872171316503880194307145562309557527622615114946107881743478625412961700569026810423009742399197373211921109623036509808017634947662011438567498859995565994111411375572494713114594705642997516853294967253243597885267219516735871526731751833639748019527414864006495735437280097825157261334229363976596182207499586376872205728203256976003304433134084610401456550782915517026380433733170735292120492375004074623343200252655352654413137958165794390453144291847932507119593096531325498319036589826853734720408278745643312950805277946676045789586081528452552620371059669438221799542868477405324328554081441738531761973952073578356970610811826334225046421581713097357544020346149762907437147927917741603618835946767332610677402402212658183097742555870800976934435176296348231453640671357351656587693185519605988450651293498773394123450112146419182334563025324829407372265010091306527683810179183090472911046482893265998634191557796956391406253268936633406107120972134589480257095290978686959967783698309642350803741649242248558090256256979739757166817352835082259523914254100211807750527626614599589696945238877595273219756749749933478997036262519628578296258950190075856684068791215210674692834418177390927420880614607557984632580828563075324676654985215460332734594602665104982883053573621795781547093358905463822737989002187419954630688637315 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c8 {j : ℕ} (hlo : 512 ≤ j) (hhi : j < 576)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 512 5809841855335205537553572325064060930290184747261669753864654774133424502314272286219225939355690725927055552233796355689597655928308592858256352165891593645066905211770950778347170054510690819405210824522032016055825738812675156661755988973173250420859899705245631302879115013855942896709672197294676946066027826152366572930384062131758785027101914280509314626879552477401614145953743526175391181371507375272856339621552147563597244222568044851685888924714047859580183546074691805626927520277787843555240873436171350420161362765775454705018478407438599154228135777723874813158782599909920282828087384674392033002629990040733265925179305152648424857480912165236871387740053137175800919948197467141742099419055809628322811964489868580392245666667927566827355566643966962160407237768203308858558665339211739289177479070791580208268932275001817074923465939882699946645102622107468874304843793075540241372752417269741323493702769352564381126801760240778795526556084824038857599199604980047291331273132350314303119361834934985909416330487807885812015376653744897986984785106826247502194530374013914751801038431250001669569392299608596486613971427948542232386007431113171032369161837041093091655242797895023610315931241916874477536363058572464471421627134857979256241491948060815240813386900165490865337077923486982506937047791391642653364857713304356224 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c9 {j : ℕ} (hlo : 576 ≤ j) (hhi : j < 640)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 576 57770910946514159076595423920122070244055246012751755008247489569884655582117021866942060037872439408653615714774472417083327316287702247357493487704181063842905012888979589985306215761044629747652207819957027763357189364967145376202367595609973536953753979377843494493601176828164601382683468072846896063136180764744389792568178838679507879636092148603909347309348503641758470819682546117477218265902195933518760102062262031526779740313809362879587130150838216472480479626308964959856353283612435915555341446613883904707288434207880366881237470010565699008489028648616898525201554117140696782716281525087775402806536589205144169965111066473106014702846933646901744016926496143311860784261709882101744518635836468927028848971134075197773466037027772793020435217427430816320511376789378434736126906552592234862548080152049126384588430588998611118377046782535240151593703008431727874272932174921572231456880880203380582603545912961067565966230492664671727807496244235900617842569919003530561207133258851110017971925377542837746058789782205253120636081424441833643713925223804515900617760906236304821190282072587101688092061460704724311017128778743842079700861583710478107655623938011282400176243789003271565286902804231184650788174901637281690332489928149973427818365123579675741319926712283964990711123608797172997271727571079348285974797021613184 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c10 {j : ℕ} (hlo : 640 ≤ j) (hhi : j < 704)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 640 6437777382944797834738727746327850486652903590810331719750637761882705145865915686317233062594956021098029545780071992474184866869559502044407111845739562394175728491365798315402690080951424752943219170540376194489564854040604794229660954231920696755302194335921982758251001028937165604100580097922855787643397501643550305644950441556345154079597485715519209701027825599033114144293976642599751834297178480675589496599164860249687430168727398913492414641304887005845185253169034874873535634324097916156992494052164533557892544673693725150620998384033514473076733652390371185126401470668163450464305892067637097696493954529511069787311042164598370554673582153895506978775397130387890686205074460413552752996243459174454995831173448047401529336619687923250069782330459903183266016796128515886919538400226500983515437553099256379136339386344417195007675650071580895637189163737406496684318294005431107526870109976889847016190618599046767941754800950716805769709972998612241898102327522616223234193177045769909994762958204489442154952097793634036289660998523710754149275069492437508888876640535671108454652512469830653876372346476628940082378412884519006711192722437984254896976891335541383132424406919057374348436040341870939786076490642713684776233979606694208801630751364390469948581451969125926035271945790520625314287242523361867300334404632628864 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c11 {j : ℕ} (hlo : 704 ≤ j) (hhi : j < 768)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 704 8381742260902664424871152888540444175060438224758360975219818762472760533933385969378855881725870658616991291528545438608862884313763707372267663410861707833560200461409248174630181443694825220950316703934550673860290585879700836508790426110923309696502740664235536787700607398599227076593740192802369692750047399348161691615758897433015827085348680854630656416860962145335247627335708134583198036421312396780625388620056714897873885733975956077786247172047349631918243801124321867123773076933068608446903054577804611102990351277831998634057009452584009917063643578828057575824903664975031820735750982813115986668302499458768162016750907956630847416756026275380842875495399176823483695532361765146933548090878434859756482403014954597645319080464402392121245880642466971072787227916685278223988048411216830351766191329807323268627099716769002236398753500616182582169568543218099709299635665771573594648302389393539928171258126340365866172294798218790909005818479263767767106542545858737896646902357783504984749621463601209293543135364587680397940884239358110202146424755005523301072723750795708635061196824087217206980349200874381614538880394209797641019223385883606255260787863893338695866723194588406282773939156976652358239939997959256200698103383335115642591418594596820712388311530854034162301537254593214679958180869840907175135928344799298432 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c12 {j : ℕ} (hlo : 768 ≤ j) (hhi : j < 832)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 768 62794841671222214119865910419667575669237244732967206583314666529653730645889216408092050702773954206750099216895749269506823290081532594073792340993693431084020488305736209433691237682404529016310645388780651512805425921599813962368042168734656902842306615752742536209284315547574275507516280310624884701449450334699873151940827929713057117314359191045314603713191579289408975899227049002132032791595771762639735291536703580397131501804238914757058803706074049080165946367462178716250505723669739317086804745205473110236242899051851758703983870218938210638548932291525515041963840770036302005544045834753697950811687756834292353204666175580372122316744325540442355893026979510433793574764532855262695055399641960399763467951386539789530107174448994678081069010554613739041768482655601635756603994320383552807620648216200184118335025677139580011520091272631855617153564280011011723498495068530600527025416646092619351376038097519512654980386635228441100729487907759979891625993224301282541976703939690982886600793587063072303492841516740438503115221548487814943453862158531722675169334539376852995483363617219490100584799638520245058974781759626676661782009725161731787734045035457181111387540596017787727731938676393585247903554612889075188558761810389370969968245046261891230028977293441730102216346443587688103821607434494733318432568259907584 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c13 {j : ℕ} (hlo : 832 ≤ j) (hhi : j < 896)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 832 10619474317122802859470263165810715908592705622614718771950452445742175027155994057879090967990062128925910830575115918802999386055057177562829014635261528218031898843651711271961131723658792250111273746602191963639038169591299429943349551968095384384231948203750945108567854934366285861031217877024095226809772906179369511879317406094610116719121502194218846372584810692112548249286154179581550162176165505496889944044955073162820022064264372994127546822424033891115532407480928890499939656770188907543579485608680027917017603236526102136559559905433061004700279928680480338366018647593372115412319298396514439392071278668727395926710158254921122187574307930390786759114410369931765073614620447421806131613766952981355350258770321170554829286033024043405583039795031129618814973117532029119006505767454680911956293519415477565954432246307727797583241149397745672299786237012347792428590230570503223051154406115190050328030097314325137185572184163493957113915280433240114631514983161139041092526878462323926816489757233565345682947540499161043651183270297968402508540235588229304083123965154542338014331344988640782267952400041371986453220687138054649692152480645087214643646191768274604483421692973475388674396256001193839275665043836413217335989306075545268843265410615982848723044390660327147005331610007799034805967169563126536152376737993459849 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c14 {j : ℕ} (hlo : 896 ≤ j) (hhi : j < 960)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 896 6111534617987478969158980546804595530564770477576968372728369949214864424435351182072788812076665696852544632885096086838271787505694771484813614955966667184739015680225253479958198182632415052262696933634300578082378687964289990395696161934753151639837369611820837315055738792091341651198023654455389338879537862057703787243546471742910152197699030520224628871882746075752033287368416376642252427829544249217464459195465667992065728094817677890740203219533698295318163666041560294727938987054884159963285662213233374881074396335751731357573755206507637224122679797453494039528201767719023873828648576597697104751240631481154314451215436644805007320022583624251864699376240891280923955339405863514712040803484250951199955420325069893256653816194875776514970371914694369642620500743630256537583620619610875520736625119428100931181649042523284706628136846726552635618013286946514100363175757041783457533628062544263441802459624478772794738170119787935882465984711395845161239235722588712757625150187681675427147464897895648110320963071587213263956354945137214607372448753013402189616408562125619361987498261943987709887220777951224115464550245469328556556207142956927513670568531877050733199548939171525184873779092148055970655265124353109304314565572073352175519305062032450919562300411777256484073343918946494206829219457423681472228908880457977867 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c15 {j : ℕ} (hlo : 960 ≤ j) (hhi : j < 1024)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 960 5184421183181729154439069006916719928881227988560440574016478321203150145375265588502311511833125195770866104950060389897288615138632016778684150176404429616565800197101633659652944201315383404213946909513828470994669083620896444103023313114475580840652593534382899446980793128781719997037866812397405549908101991033348077692280773439945547510689958252899026701974562628827897497072268887045807437311649987148710165360653611849938900803736570763547891694282656383278711946864159253570858547951726218350356541968215356216139676554083579566272289427262194845842713496753155244212703300485918308602286691364314011614262702952564489046946168850158592522621080678898781762123318798797207850597380999482090781465565228641343283896417881158801450758836947818747697203085057425965047425988650362593087011528799525249312862140800106387265131889929394741235214660133065237728004442161592256343159543898875680149427970374990172883807730141891047413306099037415545209293282934200922308872922124091311421349438391683522021565634538365980708238178917242394573570700933226972279644597023362944986213987985454714941076873937503024332386043600849026905200301450719522395884060809245856939792083609073675100446489185111657777605177355727279604132392905610657612149707208915972468236011655388277028594423183212885066813629266120843504147098052742162806734724000138248 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c16 {j : ℕ} (hlo : 1024 ≤ j) (hhi : j < 1088)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1024 37680246931200738798130262444402701144281943976979467670895998175747601302450264806426926131276720442827962577237965482143180996310866712508238872937146829914613879507588493759038174081158874223340609925777356626011527376416937185120566769438551545209165561298051650623347730432976673894408736630912203124388068403450850797429142223240482976702796981680061434128898014860250213921804616835813364158770830226985371398922639363300141375862443608562366287743461962697022622329008477273984238287627944559216174302903231942972710990855736533061078155308261921495831960483225076806930822920385406242403884394512449761117893845935517374319443327673242644201604068003965206035728200487315867186365265718855977593634869298372878087377026620101573436738676477770443605478675840581045350258369343282060578405564408029497020622401767184052447428384313647257247032557521947839068020745304066622287442099012067330048902120330886102780487089173639578456717059010837237314625268999433691278052249900189448898073990474583810721705172141424253805724724031273574615718464798449516494721413364295606294048973516615994840340865299969301428075335973043513708803268270515997406292586286998824600337772339642895276524681766150978770109280291563969460625555637777854062307393212619696188803077850201596101059117586512123076308276720200673287950219599030969211361216006784 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c17 {j : ℕ} (hlo : 1088 ≤ j) (hhi : j < 1152)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1088 9009698024128336629913002042519519315760960589857556612334094511761349292737692039562356694587767466170163755827899181015008886418275840670175502705899667545966662532924834740511870302923251652784377141632877913351742886161817867832879539547558115139652441795848821629344722976745546503519334208653353148543836162757563138942075240051290630660401588924479131624868634955671720548761097193273730475493396351253013987220647597469489715155323873851338748691492668743075324125228630326302036252071697752133137541367030083680655282067194310550771096546834541101225857151178400725022601748862369233880350882255208227282471979657112040483351869258819477567461981386063639879538687286439477846279466678565085554538020144019149876763387980438555951507706026980975729061101861984345205497782234584926903904037438079580743229131247899321235834977075654420866698818341982061450697788057337064061010673397080180707768994581671308009466436110222357475277917436103679036278794651275274499635231562405303429639376235385846103511905972942111521719753250518366033065771332103864402087183304261685955789596574489446246949525976039229810517659141854018309822883846484353485738070602679784757012993315554838824627900289099641021520060504850163871103134070712591756954844742236504705507113453260990329549972480484578637733640365150167434375543460286705444080085654489472 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c18 {j : ℕ} (hlo : 1152 ≤ j) (hhi : j < 1216)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1152 97956224761852208043675545377648476504286682834747886671871423445870797211917216712890049608005153160904263300991052683901296104184233872849508823863585488414984079266698571906706100344318433397305664866774546784391676413602007362644051078310468913530868671629251613752764196470825204691779537606062914305953011716683632108083298543491149209511784986824232506509489529304864511828840818524382394485143389838788195609209441256824461058105035466359144369553015543896329271988502593527542091722698072357785439688522617834382755620770037698139803110850268375908851616942322411638950733023222968762775434879844606321617957275736067769821948105434320566418882074465281943015337995769103818477971258764239175097231942423162992451163462263045864825642791538409766381888868903973281638065616586136836062837090192412116080895685131623464487671094901678640381528761151523878032548434475899030602282425472680650736129540079488190989237263077309932330285753081435367141908672828744984634293100321800897119227663482654096957534689006182889935245046223759186901713699027512728435444310509899299360071210331821884279768977906281118552089244227314504393472833264047810594845237663797249152168931155426927588171064884027619685969482818578123019892169151438116068492360288409572950759165498532861861757330278570786884816066021948527328972741827583322801339801539456 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c19 {j : ℕ} (hlo : 1216 ≤ j) (hhi : j < 1280)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1216 102978775790536825024786035222598097470903279417756221226832673188748978469495812651286257362049996056338404164504346676921980730305541525792170079337795963968249496329955725299714725998149611415231310346928674317108142224596696542588567840708337442220407832439405908660409351298364595452115334284504573884450178153070664445417720702620263619999425786007462888168145104722916354930317321278575468028355615786815797608170608768679984390318884521663668608890667909960560892929091662697211229419073249424701146569796403551858575358690179884089168056497311871231513143793350734707551466942400412184198187138013662970423270303699343766681166609284521090029205008745505551579266190673198285859484256856454788353342314200748206803460028315018709962789597538886123457786772552253871268357620967373278856033711881082215481275884491097580494002877666713093393684965911381642984550136424793396134070099179921969775420109038014962261508034996545426961092652386754433917966487410847592682266758904697677374032544081363928127207447935912462890154671576578976178512962517615151712286457890517166767215279350180365481233470614101228831315217639113132569267956656799984122365648451124848522454926519896248256988526473863422803184975286540097425961673805800693440988854881030406312771359481458149030412851103156954526706913394668958977010784064617200921566020864384 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c20 {j : ℕ} (hlo : 1280 ≤ j) (hhi : j < 1344)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1280 11898164629096093364896922179986309706800706234640054119541117761913456276779925681424088202602263672054837104823543924298508874654147240225611612729991200618969457747612019307888469271982111424175869497591059520447143580960786319574560059057031504759869195702064169288765563151980738489503252111719474379747954499435135715228122534740155234734615475836497461165551265217137206556525124823798396119728709373127403876826203320848223408298425958152479223305377212335176976315618003612325667730141427188862886860135604993196679739590510010935943960947010716266283204102395496004547048276281252067869037896172789809251198488218485798178266885609896224303049661007560539544832061361959256567654115564188145131561600034824735133213232674665791874294183792743059462530939174569259955057015157142047463867147470814305295783650839110706432774152908185305854565374847684531155746343982225380354912104340434517592486129322118640578230505794601070208649479436487880944529967258108912246108475875413546269089616005187259839966848268651972535380741313716343165713983959113675416292220667059161374990084519615449326279786189153557803706905750033680815102942006870610851511233322087100179340279537318988005461752935525335450406555367613086430638048526972724718851517232588719990765673397426845149856808023503740997327244455184506175995183210832301929670393035572864 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c21 {j : ℕ} (hlo : 1344 ≤ j) (hhi : j < 1408)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1344 102980155486560263092940477499285916493488425374752402847062719486324913973323064014744475001789333746902866271166324171722458344423106507372096159474883755556451681343048506649879327276533915671444772718411476689454058518319273767808690446567177006597323059697368739748859323012748492534723000563702233695880330193096679571931329607755577460732589151660846097800064171183226928075477279430517505257020451850875258534133225854846698660008643373139848154210421102556393718913192646633866305677776961854365420708309326482103177804434735514429042061246843688627384716412388191238151643756860853579414931760095891173257074690392672445565133072220405734566578660939379539311314450272641506890641729028438372176363146960595465222677823997345396143666455887481589265897115926780217140535410323214262292784723944127639210519714154026436972252309708323590681352818629947144873136453633834916074726416310471067984994045835958046285236266389244016325150438057121204276941607636922563485222569335200105520366471043333066831649179018507880199307349334348070273842944062600522512683434128657840039733097673526050263054711036216365151301884155099000403948125380492498595487550396016049246864214352897992053312820138328336540501601738191325408700738195511045859884655937035648414362249892290677612161194725470184558752412319259209882359942550729270849922427866368 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c22 {j : ℕ} (hlo : 1408 ≤ j) (hhi : j < 1472)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1408 97957911056991965680132267496008316679814216974138841220770718303691710237361592804604110305965919533267647342125242159724557040447045295993337959186111326601621813685307743131366939905148981857225260549786030789562819059972095430960293523637069264753602814792795937630726410433390764726150598282110518760496205734764059942349541739432982546206337788893336418989068003831311075007688144197658380725748185154672526364921168064423261338561930183256412464191483624714086172419298266119081223236101090249889745988444813116049542059815900658156408037409058445293226561857889407609214591175870235146175968898122230986637054117130599064153658442508833821223177340655842708242520439425436370689219596891935815814002186878247182517844479954557047604459011588954050131893354154344750071367049496876062801958935071270195085719686812184749194578472636118475518010405437101947419258465965067430724385552146476230266077488644935746548872730847889846667439537567411465906592148774685801378910891985316685696060978779001834982387576363068987907108709956519972881334051630472097985678856570932558796654649964721266875959779501193519507914943739446403951534822489804436926545319027850916555471639278876769539747266060170386812587153993020503581967519096357262297351700924806888182495245352887956104153532350201921939475403774217417406058035364223333092115196971392 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c23 {j : ℕ} (hlo : 1472 ≤ j) (hhi : j < 1536)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1472 12234902136948087816926740355146563253571056072490082127395310495155475369329867647046658892930534525084748116483346501481128435476760126512876465755674338022869613830052100283580188681237158613624882796193714681443801740736164222804841681152266419545694774102139193974325616977157025270074287758166531302383558373196502494883853495485031647070906758623007368427431661430020683546028411970564196259502248486603392826056005904211279935207249098078402612261240509319599031777925844348473959996260253480973517788855508033116668127848744004861223626535886654523260445300714234602727682678315490309279892640342009847687465413456294315926570182765420435336623661428078491011411478506343165704493102497913969213893819656985796371756484785338848295539626580297535908386602471101230389145803294268657135184247149080771491940887852154419991263314890924004294623324403399743795495307338403827043487975009961118002772204548052351260791064000581517371222144686215376905086141078847630417050552676186994935982141065868669730766620051969325480148586859684309582224014670072128813086139555484077425688176660984266411393084620146964349630787911646954963943468129655412040063373664142729414752038859663478824968194799443893856378543965724113455342056395471805003638765175842118604796010515308170980310248490653128023055983785686733289860094715870048473200252517286275 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c24 {j : ℕ} (hlo : 1536 ≤ j) (hhi : j < 1600)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1536 11582007595396793778923737398590202928995779579562933929823499732598827095673107164169734198854145536549687862655478252376788557660147339911975297694839150025106394933606572392002749132516380691023351049205059232448391183032330877697695848386495296191383651968950916269653005637460962133579383077733740598494929057411465108337378579629309805584434527353968648025081703206824027437806013296063528574650573048203747327769586651191530517055026228646172503651179538910894569799325624368489651041512913524246582963005931226862244891398606218814025828177102566664368275524556367078260032454206652852302232174088750545710512659558228359468894975350412135207871263828300917104699719487329905162228295714191186814951694881698264007648718328660079670666613069978865755470997133617479777044863823151299185825661078268953276377474460246455500032619344530209212338636081922520321197034104605307417692841165806792712802164611136993399888773385026449576437559539104705644785372689520526522799532928485811703833935161948031287802053767234562251197649612424814780386658435584061627798558344555770661761992747167701790408055243807472225116766452827384594809619563588772895231577660146379623518821325564861094481885239015937722184743628524669683275005794649868911256842665826977671931374324235817789623096347218989567196662092003277419060820305571890152344807388398848 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c25 {j : ℕ} (hlo : 1600 ≤ j) (hhi : j < 1664)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1600 118048421770846753162099928533048706463537376643621211470019820780504643664310439886996068087587164295181211097388451405086141200770825048350363007159470890972701464809751644773234937858182078878563807032915365665225002985858272871408933300818867710596529846313274479440620953510643837973109435547390596237299274880703931798768425309392313781909381638309921668770792443614693245640141728771856653407017565273838298025389974559445353359122585326596186826094250744186020955439071560430670921579935399614214139639449528891482826337578446514839304590722463775998694466440383369170547523725958410306825246431204824964992772887056125561853828327926933158241688029737021594751342859055531129914453045037501801058778877063264127008121009749284402849400921970446444941077671242630880677674680802794828833661817366976668389625681696632268885760066216410282258684908789259884755659316842959605645741002175484349958894971866716335306490696799938299524816834388018454580705812698290232673658002292603613174142551456070928199431213201755911670708844027289142789182558173216304669576571781385194740509255648211781680516369664147597894767194405942248207253659943260192144157281949301311438716801182655135206017959079659432765797201376973213030845840059741637930403465399201927495005709824725936063928575871817434192899818713736357223486718013158731495708511928704 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c26 {j : ℕ} (hlo : 1664 ≤ j) (hhi : j < 1728)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1664 11268070328790511630535921677822951877714106730654421946096016161253775816643081669012542993921290847426531353141963635077586461244398895515942292120630793823851936132826626425122965461880799437836514049863068059642221128184028212888511626240856944581266499375171787566951807832572814227696154907317795447673242111159800870666636289079657087270805255865086289719089183891281835465434151070333102648116722307425221596665047495079095967634555525320994680657664792157542398777532223558692149652002015560246465326403956489784338357263654886431202407310817064164899108659194863662258878610654333667602639863821614151141327847108240420263222338359524436298565494495182858929413366819919678346605597937224830907663804912897701489946796132722048592730032067608956881454565362064235020210993378507795451692137720189745203373508440727154342678110612026835564285623824947212831172539095159564511809807608598619968910673884407676765027972243392950831857840923894538830949076579378648856003584056891957453362419077444304963785051221409625060602084911671797068850478411696775657443743922684333821210181996885461180537466106052185040335002891134012318506533620388468763229872078591151522039995107976766371620327050397540112234913262813349146260144501266967689668558917460596084051607771990338064583391776001280334107418364762881529981630389173971902696869941808777 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c27 {j : ℕ} (hlo : 1728 ≤ j) (hhi : j < 1792)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1728 105493500544937728684811747157696883879182855384089151276833527003780300287290202629152732140273417496564818586988050248628539992143878774817021629170045831311071113948129435547995574078325424383611879491505063793290603545857325036061331472682617909282638023333572127722515007484550210467954794158481939130066570385104421051638411837866413220671104346166850078037218810118146007280072534359741499426740779473341043649989132666792783502352988647283636164235156887777191970522228815587822230007066038833415498395278517008638256644732891121956770685597666266490103887277452620726959909508243102410583394654502138812080992178596456716684277698645242020233320783835713025368454189769721514350739830826671032470309751091874625709135629954791125147320004991376908017991929070524704705312298798458211333266251322895431308485881216105882910582176403891260314973925038463761835726543900690461048641717960365051910443195073350607312036022586262392799156041445321491771945395000037889317434122454740242172751318976409517379900275098411061342802413891335112245459740196553748925250848728233840190612248311275814355789328751346310721483168149433298850689116368555454928321248595741029602432314713390613511153133901143551548343435982829484770567383581370812552483619841144263258649830265910238153550287155602690101465545712071539091412530058933499271372668409856 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c28 {j : ℕ} (hlo : 1792 ≤ j) (hhi : j < 1856)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1792 108005159308175436636550151770923194098969760447631151760583488652710479594990964575257205750931510152433418802864413747093137584136414792737370008068298283719798101613921074582527723713587896883318133340023690976105991314202318760825354833057276167039564466467394484543897619345920530797596521076209624086386836857998673497401240168884183768038108039467163133884968413134683778495759077563488571282074736470163172104415459278973534195386686303565690205699102352568885969080624537604120043476827248208374823759719357993495340171542003376109450743132478156288391630190617523738114002037423956114177500840434046213211587759744337873286950947208635305624260758755818224180589280303445711348832246176075057836497559076951792099436358670261728514291768767667146082661375658852233981329904547745071323128291702220149685508863976066733629216633619508596795212210721472824433180050282078127823603299485664922447009614251306022535755181669540998538619714653670508511719871982534751011034725569699233400355891529196905150992799044981893669288020952204607126992001748464458744372234088233985117257119286886425592334670466053824038636201083524844311486852640142447515761549963938727938132000716794645174958518693914225493878039088108707016787657079760803543185340753339432819068477041249923364898714829787069233043646486446649671199333296830886978629631218831 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c29 {j : ℕ} (hlo : 1856 ≤ j) (hhi : j < 1920)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1856 103079668682547810663863324328377759386676327968916568646416540138500061332158124847440584035220516675947505095284590953929136214980912182560923473477663648856714809990074057286798488836863631024096832656071478540915316740464517505703039312406148717529299884494399277874860582317533361615295832529903240396277999273257527733560548328302463669734311233967146225900054211464346474727734119812796083729298475680937697266354151404281552679653313043321959249810897990582303133182967400322558976781261445180449201265299405284164572967504511569445942701106901472946428607141722287785974877732255229266877311967503090879008556774258171053240038473200791229708160435874432548299934174869237555766486824788434862806728034592161667742134175223902625806374519631266347742806813643332422875179811338161971190704861475848157410405182887783674205492810970514857026046201416308159845180735467531980543580989810845242820037244928271198628217010207798005162033765726432645027135909859482487788224119625180053840822833886433957424713266863513090335487947337658690875761891058719957106636232928376350054391671854722596484103471341385758434180683624529832085299477631667389527523158751943423942259989982740023400432517802428718997205872652248889900552590356959694298055099816868092141777081204053534051361566650027723979818378353664465427737332241532860813125668784000 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c30 {j : ℕ} (hlo : 1920 ≤ j) (hhi : j < 1984)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1920 115539828998772240924782661418202510169866894492841430170097361486957004709146269455915175379779643081947727236708972282669947171293973604203811779921069533626788596191869219616105979184321365260282157216196645823585930030989125333763415872646346417557676393149882192804277307963655772210419518951174922384583815066427647899434636429982107037868233138730687968978203242826701634357600555286383320070815134882196149656078033243769116257457767143390817878333489698350106191827073414192645167908255877946324000255724927428681676590775572562354247387576397701314644287031180631333639531988795179525904672652111801485703621213362996346979438044684777334231621184601440045749966184178520036395427134476830964066567165391294215796038460004288690013655059236362356248576459683392282917188110506002864847196270703713739719426915901893225357220736634429932658137922644929786697875514156287323821478802854652534486294587581317069295132062215898174675801350085221164780730764592571146447818603296111191329172664335334131969903616762446730622974304071550202618060775661950585290578671709456700944100264449569045319072951687702913983261241902452704384432300417768712695108775042621785771700352872154987728234330401898157817639982932158120570853474023219835487767702577530495653896756567024665188072071293941891659925693015950603578901480975491095005046675346944 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c31 {j : ℕ} (hlo : 1984 ≤ j) (hhi : j < 2048)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 1984 15120838983464592493306397458580268293331178616277030202758938995269561461962338621735185718982976698065565744612677693441980204453760145808589340732391936474795141025067390931110418141464610941228135605631913475317287000936816081944371736183643468432825165968863147339502696674927004197892217494059197420723650559370718888263166135971703432624926290315236054626711632917553032877539394637696379530282641314618892192176352142827122569414901337802135947225324636215288444426672353638002674136415375230749324609527661290636785905161774518506925360567200973992401669096876065300882136899486668132705143278561225802128038253351771112551356658721668524592960772102218749871232800810621543572682809621983337610527197202488284881008408623129667485028087455945392412049301807370614016400025713245650388976419806928541807658061735959715466566041776194600308396116786657876840779800617130005022715590961285368497005085412504244908733790376751518491237979669075696575672814163064082913565366190528955311916980646724326639075798418696429141412911266688946871063774782911415540514382986486779477140277422876775665338664709740164473019522843121800125446305135580362196758731541315649774773724514574455848447314712109798931620267083838483061407585657048359679790924429537271342074345973545520545469794704356400373488155987306527465586895002941029585591336845347456 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c32 {j : ℕ} (hlo : 2048 ≤ j) (hhi : j < 2112)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2048 14158913068974261607148138810079348820955492498037887441628441239994016816007077935184184080810552868445249300184185036751917431884256115949038749032137353975237918714400187165169699828263599908247102159297242924660689450222176497396444901202420791747223102571323421494039010257957661244062691266424413431992203747082533125811310115857730492091085858492890239777533200136669476212696195104768932475539919413081453702524702277780640424368501386387124038982869004497830115170898467709883220930933616705023474538480414229308763907905680061289359159736486596561373682442967075977550810253277064225174739080267786342856366547572707926631153124520996072519627830111588636018503820667952626246695643147407496861725088144507703514880296213585347121756792362236003099729978091772816123675615026527767374638832305711612656525140530962168154403677019062486457583142542842891583012482536902776333495221284705622490058670462857936230870604341908193482204745477873123847233879228316447558729643053055985938069685194873437482746465481007984063096727996206073411656849211331209653873830364161277561149366705446178373969217530690358771951869724487762567477417271425036399179203043997895215700248640647370770295098954558821896317792924034278862580667996608642463617211159316738327852640883004829480857475373067198043981305938017986345785776085114612606713886671555200 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c33 {j : ℕ} (hlo : 2112 ≤ j) (hhi : j < 2176)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2112 8362334530477997832860155620992373896675532153936936974637906388239391673506397316253835583908639954690153582230550006261575608915673376031792956142642630411515657243951536691786901651476076398031698491745634895237799865637417825695412510181833846126723273943118485798801619419578199217070703258469260564568632585866444244342309311248768714697595062768288682219141559383235605259395431978679637492759665266351974609080849900885237792753170209451814857253003569849850894238149270888400258129062697341314219408243620769744960731178795456384997942550368771008139045265331890243893488886671150472872611486165397921727166917485012419835798486504747960583694425251596780558556870952914981666957841965846194500020289860964848106850336129142528946554615440944022679755621274680051481338079125332802249719852971071420854167486168909942844505198240541516868308514273383298631961011312478834085103837794183527939628970992273808440530859152468122041382556834723672917788639532158698692725713262065798902872876505051907245822314741314403202834245663624003783804672076277464183515550717808218084444594278417664387397150242811852335825753351347292920102138636277309483206554119296225094315619305949044255966479939549354901935993077348499938622893321258617806108964130158608482071177613262506859690494282474897875602589242112923114403335223457639951926094033064832 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c34 {j : ℕ} (hlo : 2176 ≤ j) (hhi : j < 2240)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2176 113029396631999811272531309848715125605234944235643915108569436271482055912117599325422860128102147469452907208193535350638110476723537791845943474355590517518875866251479025885615306925673206593080235092704082196429374679960126393256217807446056810632309563253658344666777598438568467420137265277454896010333097780455789175182706921456153896876451202813402130492828721658166168980638974303571359163901927651471132262257529112473357482488313988418032933893025001372610379204683396142432045847912701851075545314387763544739409725542634466640202432739328278549993299343756275700180184456788161349545840404894656726893725511363454536793208086189097419976960451266435974740508351880601491290066324003375650180356900171007858077028217483994691852363633620477806860584778800050874379488531905025419360322330455021680385595619586005103054065585273945369984498567416930829356182557011037390157338149211144426686015316970364272277193611623133541429822855813958351540937121519423848132869361961291474882892223645386119943504301620613540047689766675216984130406897570819877621471319688016103317649114598535632480846791190912711081840384467820242958747802827068002631774337967835652021928906688535779275952534915052328668342381554736619541739228154219520815759840033705162659372346482455796280036600479430165427460201795252580548616502019186897183930051038592 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c35 {j : ℕ} (hlo : 2240 ≤ j) (hhi : j < 2304)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2240 10973621568020792994626015183675448525678475489723593781106163025541263940392408277067491389075502926596274270096601851998096344073755069834417274573807582935059234483974944751567148270484217973174365653683438395946816517356598284052110880260971529740223739316414818078611637676959228885174047393381733100108824806358829576518473883293788637563880788015458557553598954563405108014725967499457785303556353312154483014198299916265767231277801652734966790389780688967576366068985681177192740943202824273374078563262824916722102473430057827540561774853843692373231421906123802507676812725643101213628456941720387036599082088414600310238296777631497061066462027270285921740253134282134917460188122944788912281068799787995273723813195854734432274369693007411370889190523102217551596088266662663573751280629460420995236260596658929249792728255192767880600332860027496255146915889127374235827880742472587668832457063220179012588907453888791703420243543919623265649100469413201850387355324038048793372125472635139002309397747350321093088544163591697902983921615987041868706217110795361765371657068257723475606420850846483460353374693237272661547747528683747376066440961614534981010697981535981095822662652592204891870559906292843281187327403172815675261376454977190717325930136105845968689304332381362317944766094026702274210383804855997792397625364402754563 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c36 {j : ℕ} (hlo : 2304 ≤ j) (hhi : j < 2368)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2304 1307143014573888897631841370756687277757780383920040065207889391884113266505223874932995314944167923262849004483177388957691486633242616182797062889547898078275405293694219946401229668974194237135742952601624743552818063584639545928400754198750035329708509246794705333888267089182644742189752289059782639193006415176441344257866459904612507898180325334664577316444913578406262899693815822719791742635394615059611888851177996480331002599291713524715661710799684039252481222963561062826398874749328515755059307329501329244399608558286631635114593845823809629713852869627365903280038139825273560149728695677367656835349381174079468678555592575833156296334726610975385704627699333055111475587896556764143082335297344065974440697079453748305242082760714334207102003096030820710918491659014842760832051593990411310043427729651573401202838975376759397884341994941067585731684018116889132615958276720760721463218077958333507451922559658393677661765240942311200845542751810400267926345100619747324376871568515389587118404233058768339762602216434906854116351344761624971303952907885827247133867977999023767642012315858274511704806613084492904334666577377049897100755432350281620346257899332303855608236926512765557293764928817101703040055363868000691876822457064784561796044714014651702113487055465612204098354046248764756071056377174196521339373511204782596 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c37 {j : ℕ} (hlo : 2368 ≤ j) (hhi : j < 2432)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2368 123075725085834323508166793274739590086517222547126374045429353589559512165140434531499250299633379622058833143715486278775269974113820020291090414306119790261003473973385890119481716641777895810547348541175675685381574209617722172073475693069549903310736705516163757328248017205407426274111072582396481286177686160646604165069490759040495855764601458604582184742390409848488481844808555177488325496938064745610951373767786636214320818170987668473856443116995058812198732913026226569655014198766799522891231047539806382090656679373643586565611057458430462651165031548681215235445905930652067933907997093522354029319655715805038116837019998715859892877337309328760170210203848569659928108188532920127318190661724207493188263300210321418225920986850275869319680539817733972211301560416596662818451791814577825258854869232557917810587624264906791408354608306009834142642005875758886911776362411003732345215034088676208712462613806323404194089260532943208036787955949229374758081830413380264253165405571110284726624196490939160134209964517000254652147217265805721919780819990972313547619488725901366657615505228972322955460143924644610386551912300547772128465007170077214608680655770801022013823019315992169593098673013857338071746576143778927182826657999555372334815756449751782501054126143393127884300964312702429509770893784934789961538629589108096 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c38 {j : ℕ} (hlo : 2432 ≤ j) (hhi : j < 2496)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2432 17684793423516029485601254313185472011423212914830638436868586101956338053317111957447482142724054671048974324679023229499365862741032171047030261537008240642008813323127861130715891451803359263245878364071128641309423256811220305081380888927515207637567837912150799350877839291605146856552769480081363405380436077094220330648539105037066088459614112252372888057379246347356433891706434282945097656623294921501519511249474824029244897769693884734075015607502403361999680498073712826382828712674043295061010628663619300463214729514382520163507306235483574557121144333595423841918723798558591852495320772726643370229443533350586806922082911728755415571474789038053378142938695164810145250634940683837856128245947417911099431183650165798893772217889788524423131379346710008289457337777009573242706475185481151626723989218808577838493192794485355054247974975713243903397820524887375253882333467793454873617293054513318300084940571315565905599608974100678762242218158285869897334949011994010309941145579625621868046616472128431127311453453785399522243707241505385092879863968370758215500544285177920122534184652007830963883927717039187374923929440328023439109604488656741552129343739965734901939508826173076786821210617848129276112922221102051856580158214619917831043525140494948886400292053781165409383218801337184732282071651977981391895512732673067523 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c39 {j : ℕ} (hlo : 2496 ≤ j) (hhi : j < 2560)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2496 145677281364694179791493515663042935850562100136529062886603987046527879241358982242586416310568395782873674823749649387709635842016972427974335991160732467798419580269903848837971512481310756236995067569576353276150852256483296924790278129704953918325855691765950944545427818273314426997266388755664424036360812493702492378278212576517949007179152161250807635924436974180490962223287224041472593283404926628777638826821241480404261124699188401602237379095012381421202703268408770454732035146098433250522745420869264791606386070684149393734460152714477908489504007016986507049083468451464956482635801128906447564777951140654454024995482425889281412324821363008031453736183249776172679148260987556472213431360512441906997740310183888918160460000795574284410279122556825186169988202630183718389087073272884498619517643291034682105210798149975727620244334474741136799459573274397385721731482888770596380895875116535714761426670095746204397480035269048022763411587925263238458618224429750493929175961700067055106510857667586582868821389880376526226512305456075968815557173494028993745900137988505579041199438535114346063133823410260348427065636894369634792848400037557510247577380163812253985511123009918241237423443356182974325210829986643531064156015027709296828850759446950581975176511085430907406600590777562435833437359371587040249742888456428032 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c40 {j : ℕ} (hlo : 2560 ≤ j) (hhi : j < 2624)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2560 12556767881694821024107633535583352512080819238706468190441780384260824317701468883266600297562400914458442701121293193747093752557403747006918310540757345218735618459546640842226878349621840374312610884595381029872519303442867298185192734651333844150949691667862471392258236418715788761706442533059835018010880111856816246611758976494945157306080800541958478517009844386126998800712244489014633994280159028264468962442550365277933739294736106128225901897591299518317163438686571674790620322079156486559996328713698524736441533849999763137715083619081217242188244036715061473541033753544860290140094683768870492890104167227915872265265046914869278076107144363496721573453655684243933920063487466262577710963619572467812409828380612224313429011897583722053620892162567780290352314031191089015396976777914320013554626328893226335870825963823769757988229654561001420248377137915725655369150069842482192804822888130500879027375542342720839400776937383275340947398426781680218436942275380042773048522058658767029524133464544347333046457832234780031789997892221883201530360991532659766044398291411172692292531753980261683258115404960897267659361305052358143417505902298755766328338360971528750194590261865366562701881238319641678317626678687426093230778568677930397057344580967888751644594478055167113889053287399474489714374572644438722958904131419275904 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c41 {j : ℕ} (hlo : 2624 ≤ j) (hhi : j < 2688)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2624 13842659752214729355845624309060392395328131261719266517503900478053259742115934238373258512310443814260113496438375082564881805428281388180156998338396722849818493104685148285152054545830517968149721391102527681222317391722724838610057639074801347542624335484400289221673843065442727322499126414951336165623469637212427152019341095626475332226294151617691072235865816503442678954334919845475183897035648385682312495861354668206056313516714081131229328412640793149758551993674999959149400191788953840136945822527085670827772424721572186856781395939539970073789235886124734901433631196989502055187315383724462903514124733676753281827999988516203789847038968607969830487695916032567615141171589083946278855187185255141892967792893417986011521189660229821204782383400835842758560395917464364581710696952504719794144189042874620946049373174124952204131703581315534133785401760682968290319069510482694591947338289935510626757639557151243117574130093877877910472598226023751469437428676595777013347929769202942863952208829965280785510864440616025008484399646946943330066800662659925559459554044726710389538678099804954607314593912449912061653299558993087243438572119850642614896216058822373323788032993218550454197462666666033125863200895506277312142725965398774411028731730513467791176833713719683562736639154378253763905322501364683841763764742891946368 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c42 {j : ℕ} (hlo : 2688 ≤ j) (hhi : j < 2752)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2688 19299671525082603537370966552542160016922555281327362564992138580478439953975617722226377701955112819333983135823058032701200394250006875144130586406884434580160755546006362514897176184813290269497528844282895607302650435287965139949414044378535616128832640800959792938674587690339744424149374657634672333719473801785977745964408257781590268728007397214638805211808478003888793569882038670312970302819353591182480081742395648569244676720093147762171015033986529091913858612080496551316774444369331588326301825314140239146620422671011296950810554589273322154417594738056954051842310186430053819038532975171172596697278690493863835976913003366717803456227019527538911273161672281714008087066154962533370206499869061680158733556483895285151353383180548900921184470659886744912873912944010462510168102344368456824794005995681031061321763780329172521025168639255501466724273862701251644145258253416518408788640828152542422249980847528683445078703692132437428068561419476740924750821965621471431110609417307230174720225605106520614666127490509961201773973246553991966502668004610564454645575487464913364864581034381358571452316417512745361303852759583537839458076466437512658457600623805305543563651390790332450690742143874802054491340062989098494581594471830164036465341954392424123680086104555024582517401078732197503380730196055621217716840126212413336 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c43 {j : ℕ} (hlo : 2752 ≤ j) (hhi : j < 2816)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2752 138145371066144251647579057178644980671572387900406687344120450850219344456232527905404141277513512858364033949176258161247669008412093705059334715697766397917543665215645647727482837548993111542856736112497556859221076840675154558600831943848191017672876867268987129426960599779468676892449533114035321523563782118009184090211952279969319815016128330559489144098104505473116929044190494048843328238853410758244046260195866209405899236819295941405401194736946680805898502403237172604527537259493902805378415188832119722688013569424804979572586475150935099564033014989752926065046823327740469351031030063606562840721204970111943820903909721155782076670385050513232523995525461127566495892211414620232854648333007915144088956827442533396885022598162088780873077449598923316868676193374090011114231571712556314791778284073370559443462968682755591897432267104248630309766725912835389313463916149327739045658237343509371559516554437490558630144670711837125553233839294365780679877479522321938298822698402892097457101324089143024204506632055885244356075722899785226482234189745596333294680983306926559580103911881873494421914643617968824967715906687978407860740873269226454778852469167702553816800792895078775163270750840556399561036146224530129755141230027427880313635957147246132989447623949656675076399704661027211642579499609501718937301045855847173 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c44 {j : ℕ} (hlo : 2816 ≤ j) (hhi : j < 2880)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2816 16077705080545303102427678277786916857702026327287837766650263421715698346513602128161728727700042949701708268625442183456598468789945693778412025320240974382982100163230197897037256576751388383100784902480459862731180672853469115565075430682419591035547406807036028755664312119740148711020832686512838488730698698046326015042882487066888081598997496915040628265719046767898445779144383971124521980362910849960064579201990504053312369515360801376252483526463978782048890239159975033389054865786133108263390228838345507644554367224394187920668943855012809347408700356232335267595659177382924677575834257795457153690361106090388936700658617475344145109316851799017615416222749492407335579153143900658738527609639183688682600069576793418397282394877005865820182992969535992341871780408509068589063641193699883673380764019873889809872196666440831874500036502581066161198300582194192118115978664193355455472182850171087156357363505935988827309101312479877893153919368297674319958005628247997624236589235571282867640310836353492074872842178736706433567360047316916002668296676384149553720111601387958451885449230679797640540456518769478905071094901144893065252225372799228116275847594069333280607301967243745013990850646830041174342230446764420361719728227641397138952628854833895879808363608523615767760450541180903486604788476169625294108615742126101659 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c45 {j : ℕ} (hlo : 2880 ≤ j) (hhi : j < 2944)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2880 65311865915486928440061961386407714905383567199249742876140102684356574323554237229529658026795072208117207571788301065977494594189478103813384930956421600929943308268890594323492054139615367665244947735749111130462425093771265834977825495810086877261185775267597275771041529550273173735992850116876610464805800175064109513090457863958887044984954691124237494618135332111322912566555246003708075032013852269383037068213671872257728817199712436980801559589506313728517545105424539133612471371806585137527642772942265807527857534635959740145781990460798724179436257784418300238499288253604625161253316103873920674637144233535689430463120725915170982966538857275311318991398656808991029996868224811470577000765121317262358690418457746081816538799330038352376487926884175002560790571535490211928748535061743491354162928393139424797127301176397724488776111722751522389516476317336065824444629243819175954246762259994919868178491651863236790675715286209136468296104557718026233729211322408374054131046832380235434681571543198638932010738360702094981342551921031390122908553379595010839206016468821378375730701061824334940755145497821617307135802496787485427016375633904757452432756155772700176718567901282415210486114114972017737314506792437242581747977942565382707745894298079307547943515929818926119699410625247328700234667301842907191241926949849620 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c46 {j : ℕ} (hlo : 2944 ≤ j) (hhi : j < 3008)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 2944 57777196225328726414720748772672111099533107911965624239466359395774524865802896564754188208013318220078519593489516062497763340206781946534508159133739366807705997561014725339761707395730650434035438737391649753039215024957123195308650741204735280282315183884094087745023097370440994549686148587461435685260080945779567590513296729536814090793426398157716625384099740603929540449790176969582021653046945259584523895905712620287252930880646459825765363619721264610840604866200859807125807959331194832936421818679711748882393949512069701568212114104819119311791160324251998387002741621571590501097590111213219700929626289282635761314109877286067198383288086427354892823564273752979865048256387941396271351842663487793946764957475843855742546350671536912700930102524939231688843224675917978478954366039594924616682626224911952199276996885442604785801287354063520858878742167698268973273572747757551085545202720182435716730062599327092069054254816886999004388107945241083298100596541619865281131673218860943742511395294918398176755182192439350017353529209493513716605541906469722854001721969674851517570149994384753566345738106923939956784894184074516237920257143254572376787730281251842659590757287643343019450789797572694348711707674482338249919310607717754223600613037673149021980316791075555984460555466010341609884976176785375590010232270408198 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c47 {j : ℕ} (hlo : 3008 ≤ j) (hhi : j < 3072)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3008 9668535825837385955451366930358868472324311621646453031828818102018452487700764681519801442306218264313922858462982740839943942270421996254427093599771030551541269210452393419651313861196240946403148707368758002728812287775630748300550382320719527261927251003059489139356385068295415541146657512148656176646439327312470832049586575649100221777157507830740960938646094256888216334314213915400922026305360086933846188401569714747228360241445390025680633177715444649937054348042043977282777234915039390634867936989583613581694238683618555153887704388584956885149532180304145511059171221585554379360535730307028208122223771288818514137556962050147100437148324710325295093739441104652390048058458154389989539179524273881026486687213780142253220760868805026375104890317839905402813613669715879458412179439164007271238336257991849907771192022205946762212959276608617885517294997690988069879931792574525168910679582570197815636511542542892323150605148181508396971397322366281372938905998609434638849441331503487291262272769262138854947428638613485090423558452892110714986365224368793103476438989703638232649366534458356026027462805006138360907752535818888718379390294450326990658354856863058571375412606184569118093149077172468290471296546585688827183174017969051901732371932784345735173426331120325021861577565488667259156364098145914506902249250257821076 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c48 {j : ℕ} (hlo : 3072 ≤ j) (hhi : j < 3136)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3072 102985674269484495592813861221589290998269335268204878697221020745343933026379255361082314730619113195730049436436731451813456497997563294770067931599507506654522084488392214670547352531851552107570810985811502568123967945998619104563256189438584949787601229537866081235536205153184203748906372361158529604002397211985995094856631704688328261401506818152099612931381003658400035257157563878331346501291813200080971918325021810864588485455456177105458230317446789142579230349573489220669249097192981025223864594150022561548778795259001393142811244955930740338774790296859408533631962488958380795259155857148757273670121818419575227648067096637750422742849496470904528761245552466313903369905111207694905251474876367662842488465616107953293473261094339380169958406784883465604171765151130539290365510048308975935566837458231935046128318774551222923742485281506084247692246638243024039619382022480157277515510218948795915679751059586631629051668972776346075565762229552943778355247945752181155628196712519486609040255782990307040517893558503292842412167068161815368046782964966253865852895854746108869539451165036941287496370893140544001792383018294829878611799554826477496124545762804443967299499647020954968977294695281875461917461747923931596420387614957802814083836125156768617120440202179163431197628303294654119337807065644160206233995294285824 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c49 {j : ℕ} (hlo : 3136 ≤ j) (hhi : j < 3200)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3136 5162716274438314051854791522576858435539942249782564141989323746647650978055915136086524422172606258617214586614842254122569016099654373419307411835236370211811552576311232474447351873655814366676181496452331025746247943055881525317348598652764510099848424514091254860675824232063245148576999317539444249946483015405998366079895010532303271823253258016614794483443880364211359293055916816094427892448680308052626165211052263349737040586764196597229817228969806375694752872340960972884031167458683996253418962561489545651585092069100415605479975857578394049147389502245776398386040792534640646939253660846307679375830793099449848050424603251440456741346820470246917255927519678164127701803922195558457681524991696092493162015783090131370077580859730852156057451792785340437364321167032506750386162090206001394568337382656386344640736300480743523160728077736021779698373828435833433317187689475520153932308075571562279724853129143002351613988952303592862271535627753885085107362139967838787945905225111091571515041059356609186869536783391557454814175165806404882782171957590318743016564939079195977808428325121938914834641526318973278383307276984427019689333672040703075478252016521713925817084647610490075556486433590892811050629180205456083278330149977597110708784062025396054634010438833508967378595383758741604590619282388196058253028245690615424 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c50 {j : ℕ} (hlo : 3200 ≤ j) (hhi : j < 3264)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3200 11340654904226941306774007369375581630700394286960571314360764191225343215273903331392023068470459886156273260671278813512240455679963249038990906158105593630201378433892991191596969557257110059094339131740962848875476043768100531872132951663228009327222374018330896340498993403252507103964298332815386621541991081063019820882896979904133200491368568185730771024848487668506861397537683507672505633545553102935009087733814296095530194981086872898147823019344029460622103817311856385679998919722920926719509178097083510445672394819120051499008511019472057126027238021079766411242776390886547194323592426776238613110107846428304860569285823000006809724360570007863822174608521656795163610793023345193705642659903717892135668680425122965859307587669827497609623534179843998910104116575309592090361454134251402081774310659248267306233121587073317668972576232454783900824762390973954477527757182594011065298023078631625639483523632768447995449699263910706825390713156956609094764455299397198845343554859917803707800174449065176295827418882047394118616786280963216603098477529983331869774560432615742366715559239138980683000373106039966550089049396943616615385781631309781766653151366746015510840755007403193059692572707987289712229546226038920983315058565688653074540666359209084766222539207071553629349678172750825472109940190094557053308893973497859456 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c51 {j : ℕ} (hlo : 3264 ≤ j) (hhi : j < 3328)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3264 97962969939121909004596947437261692134455973223129670696068085703936066518091440480482455157843268034414977975179348636002894582595894087073423705141504584556756504145270717237947872935227963208604569356066504947684396659201506080135756729194425964484227996803203700737180586270067793878873355689777484634310018094694294277273130405967901170628512984495622255529520589568885013390039967659012291797519272996226150085499102361957044426410724262735583389147132748799635652864431276358438042692891078557932412254372622066746018432210235160986608946667447274381690107893602279776647749117664481196105556545512200386472310364007351001386982106122431594478777361381702283490026486241001187810517881389920538374429608554627803712779127789715294795706049994467269312383045141623213825144709830357365788182277562117876674279197119163886943551711953859365107628079951904379267580492269838700472752189762953825145353267732789937854602012163959942841161762798645704783568163232158931557509571996228059581949086725549624081362808312184577103516031667009378708049053804749858028511912626613926808381470967738444594327940652687193589828074907640751070537501632968300073863690674792561947654986101865630457455746393671146845989477581084957825475782921151964580494748913571735950002622035395674039365778629497155142623826898760869552779486205074003032026693780480 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c52 {j : ℕ} (hlo : 3328 ≤ j) (hhi : j < 3392)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3328 18978788847370318366771049966955529131866515949946699924828372575862427243323047414364461441560401297220818229516821566753856529479701511088375438506633489374090805601315353873307549078449580574947204225873355305323882767229487565601070716623375682368275507340263207681599322845145045157674223409408956744837204642516713470821715683213873771014442552876224931090153114452299015322762827297511190411048826401398820621574473611877727897999826417019849941973965114061520133392156124038850547113218482829117646187823626853678767458562945572539523876255434338474502120896024832587616790577980165593082454024798669953966257581144310108589474429357598833144690251486399323213940475158252675926189199501784084150836855889733163294047761102285364503747503415630080485096641594855045639128546146244445957539765526286870169539664488902433121382241722765482594005703545522196364174790389401676879874478475200842536352047500179115213191079745546565551642064989148508088332471664869994514144479619826040511270216402261127269022635476779066295193364853214083490583932722610581429203438257634408012614971787983361310762755152574084156536338111812777089854339186424197439072694425685731064328007915543201562680260493310695755776549423851979073923677744619245115414285541690661064227984435755916343758831703187524529898357302415739059543307949108369256351620284047367 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c53 {j : ℕ} (hlo : 3392 ≤ j) (hhi : j < 3456)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3392 20902874919507787821239070893146446567198217255323995875313087720820489965623891987595816644926401263939962690520013037401952695253023793854669635403132579110103825277045287156018459853269284689272149220543615241896741663014442273095986529639204363238814731343171082101036384433998665948699916579345822050828874270888247680299588321880799661509049230599128645324635162410584026901785421816937462426184253122830298784590282505552071372035307444364743372997099083096313991310869151523960966296626751478722473880580588958819377973643063840031516953711256355947527921014265991049612681007713698333137172403456226870821953418669764284793726367716063453470140422887759984025872647869821260653948612125810322603227685308071208265261781788346886982476763377860120322238192152102004304244497888486805200997381925996003810054977265327537932822035876474512725964472027253454528497684894291843448603124302891088271437807969390764128620471508458446089973327154819513010123610304369999055358628795501829747555962013924930890912718039958046551493206872892738732240023098357969422667030510268417291700880526282725411808569129103771352812334147955705209404258563307178655458664295560603217218933795407348123647317850391579002998816176570211970825552888277663917179434747109338213172326587837102806030283495514599952487196250794617914706428387908106287811137180061568 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c54 {j : ℕ} (hlo : 3456 ≤ j) (hhi : j < 3520)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3456 143170374887759425208800027154936943478617688417792390189752556090520486091621138209175891474041868843019187720088303355348460064634238467256526401312557859719202015385294530251567850878819653991637820957954764903554595907464494164736560241725316915693698323039656062151518433768662217883070763668928752236433395253302778011920790650758112314649321007399902363263023832491497569646099746012564913210333304004410229937462838718977746904807385094289705818472533644510291963728477566184028018027395796474257276017371468591724810204247316969028188151373881626257121227688263753506296452967125131660946129848544131998671387662255520643344162385010033257977007416833762535485554624773367551983113787437299523506704779679158745895392844891949498522023206148929860545784272898398151403535194415161044851846587307214586569867663867664430542516025744293323279039106273308115515266492066575315431526561723708639531330454329895180533015738065392144164432393876718253352252257130048347668593024336091064057738224599550904698038098950738649153763275510780694319948225582583894149929769793087331550315207401561592418406471883998611495418724565971236532153229736081292064649806907725709906149700845330152614831216894647498467155954826497009201937674643313204325032937624190534903731185861175137447260585761055142786748426059542673340015932767369859416491991846656 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c55 {j : ℕ} (hlo : 3520 ≤ j) (hhi : j < 3584)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3520 168283743229415149229095507805350918700772330880690096699344243384515329889438182573637047334398845176443023736923429458108366773130230743812363281176502005181467564415784167666650712812351488009288205443012346093705912029024202083334694661607744083287220235686263965315907709061770705619928629879254532330402683037893353680156957571792987437842674037401931247105846600553694899403128906539849495687819552938383415380932438176514828537648540284582533686045212778902513734364388146874243982721009688565908166279148459603774510165081892648955901778862363562371810627366997035257039486686589920215214666753648700658481314547208701189194346496986801201061223215343312469517575143744928790499348527044071769530867376270256970743694415830323317564764765406067258248401836777342921360932804150394218065288906666868839566116501724037754150913914779365022631000041591189654566328698041924814259174021474898315472620088560028276057354885593152724683848757128326742216717754958368631995822282483837710958566502629308823032381855173976220295671602367534855858617748711580279184188966248954111491258580067559334935504833333970314148971854357007745508167233766241035771155369410084364660476081712165186187937357152174899262001225438631937941411223369193832070811267092984478404148129202100760988454571257358042728940359721536832195924812050463831122591725160064 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c56 {j : ℕ} (hlo : 3584 ≤ j) (hhi : j < 3648)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3584 123646317866257748541660855525448075239713340134396676328004729223463101231821366815587865483080194334125207191191069992275794297094039191089937428694633018249230340068452929970721859692825654648333277399421161568113260623790969771230179674920132681228966536999469827295277789493283773722582754977440598692676287020855772275820866894320706710893406222950899637142970508562548829102113753963254215100381734571508887004876106601325011532343911416300111797223818986376979655112070944177160557408971926844676511760961735162332600228797875469908403778816273043622106208291075931375363844018547908184115391729806997439788323423577480265407990590547471079201259653289562121077484976053346820154081601038777545551131013932315463135989604771887613436257926248689963007447305424724283756812236806328335549905229902098879062980948604591952957105339594708918462794261424742808035011820260778011150660948500235862810417464119739098762451339256586500465399910266953569535218395633613334597979508793975983650902066197394139266907060255782495034999152797434124694663582809802306667308990291159701242596845277910021429980494415983020616282264805746075149106727378603473844342021316464779261063128118333399928561078504325999276082271672599310410522154994127718130830106477981815232838107213042564197951240305100765627251200228138456693151306400410480378363300102528 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c57 {j : ℕ} (hlo : 3648 ≤ j) (hhi : j < 3712)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3648 175817186523546675230966627673963272575928629357507435763067241890544337895373360119303939521359784000443071684003342645400718784447289180877336167597280682098231509873726183425646402436040446807155361666516335500537577517075365931849843841654828057441017270693410088347332914434273236231581694586077090770695969353547198655838938503316774122417339442969055983135275459485723264322194313321017153044679915710747284844373011545672445486089652905374302179223194247645527240417535222889441728944215150275785636942706442598580010460331407196575813318167386872621016835288441066397425601929902743842615729529935592648373499951568106545374547568985848224154635465388447961793351506404257797171325063072014309190364175593682639783950022520443827833392973103630648101959766435796071313281810404811470854297266424071360782822455892787890383548821015124707074125935589393168394539150322188384066084748083693710707408974974001259166085014842403522527905401341465702956035715158930528693480054881111350981202945616028659013774960040022862283605042564355515333121401733393110300356837365348172445473527724201486105151846442060156624150985678618306972585858891965893030791351476835630607291764707649103800433060455626096127047070619921041768249406598230470595681515078211601046362625749596155730114950070108480379201047225715815235564570535314265345333688011410 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c58 {j : ℕ} (hlo : 3712 ≤ j) (hhi : j < 3776)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3712 16406929362463675049683020464539110377345429364534681227469461337436778775720087437947533784419002600062129944075957006243928625136932547682902894346087737445108911483533986998456055531630126691919193930519370627057416509999260636270197502643108893553967120384443701839403648696639069499320838874849393560884234273738022369854453156013115203630348456527482149479578288206069970275242253251204103030366855508609325055773453132700131437687753833833404151997937633655885366003250070265032774779781651935155610887726375723791508598467983331177551231548422236127491643035079175941210354952721257227440658063889233373281603794513185276270282137765167657692048721831210735760382613654364518257584421206347133900068894120444167658253424283925392495697675757081677970669710306524993027494667272186604625069199745786798907318600749288520030032844488588734991350615671521910846148842987758395527530446428639375118094245022492535824367984645321824808103228635240577652079624784825450954436049866542484660385841743390014836996343240182984754842654535631610766215809450795610107652528448319832225568785711096402165011387959301514625530841673215406780117147385373286538156363332895327077979568216650520135740110058252931254117858771928675468952969208001379643426326188963913367400676994474417333785928686512248350545083275310984235770025526938084287437170445222528 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c59 {j : ℕ} (hlo : 3776 ≤ j) (hhi : j < 3840)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3776 10979661879273618725361953594712088602249411331049011385924221178636610368783672688976443626067023086084035385440817879229621484306355498236245180484940761125407839993334039431201986122237928990854295916450494423923437686516513004885603667881932042567167668267959122548336665467207776347485818853860505513145498301811733781992906966773429469944739319208154489453153799715791681645498591717691982871034196703555659259921785755359903724647746523865651956540756464057120024903253846120695715265473616977283641324854919701769042753809199096400264643317861574854614005851647931360290932590842504764710871343574046294217959867043191300038427395241422866267592650851786518254335267499706744914153440975140310615808481517485418650430626232992989632544756725016134217828460870851340044302926259470855474020432554938292729619314709244193452218857687412734579898409447955551560348817620565390473199168841773098008828276108875521306833209517212295113519738618801400870822184729802903778300237599138405349060754655421964122499124994873078407339291213790099644628023556691351168131104102693040065054408466430413816930738104706210579407134969522406415658268220998963497671465088812822892703636530902289920357872268057596763091023190353025170621216417365997641915531150366813595508144267706240962225475340431190974826234284586225536762562443553177145067813725063312 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c60 {j : ℕ} (hlo : 3840 ≤ j) (hhi : j < 3904)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3840 23163152287471976200842128797439065435976801275485360134119805247057676693474754420589296839701148250730792681097466355312753767886528303597371787569981647138973802306187995010214080559558888475818466284765373695826571602493393568108308527044466975097662779109281895487734127058066337818507228531482925178211143524729572029241129796942996253378657919981541439137547902437581973743845202398068218455712749737274963550254179097209771199613629995605335278284250036703062484651441500868271675743523086021043953861436506153229453837895798367914746084557877114781616177002281090436557623203161628686708993847657725240643134532087686865847789386385873630821647960549691682852610114071032834310968555990051450547559191444341061963016152460279420056275214005860092371950336743582047171317557445573770323850101993692828180868697869012105577968268380153467974377629331871750145688684467776334070284442146925066550323328631916107795646298460643809830950619600073863966318650071301765715892929014466646125591421651083073956707423919536633185620424055111284281235436025803930301845946078191335049147875242836133967916357441607220435594155958150418108439801653145477624145054010649829966461157368025676780069675019153018604423979768325533345078825298048392047465821969875015527702745688864389032046771521162994688010503425654938658639871864192376376740481192697344 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c61 {j : ℕ} (hlo : 3904 ≤ j) (hhi : j < 3968)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3904 173307980553239523850453377424079850140928525522395589004998983210328048075710088367185850075815479916058017674076253946233988388437628131957831451108846888840230465249675540315594733137600345052162783228554986104423365840673054444495232560877753022149720921181733249165280702046660774820794358803118970651930339265181407455350154346346664248162133556026857740536263324439623202655743998335592306747070299219128539441048627749513367413804440062198527096612207529395366586449522999058559642110166236714739138978988764740571209912382413310229450276614304807894773091155344895684238334517518717124914917480098934226533447189685405102733934714478116109187621825501021553483053333279894660526828362929402414321708477861137515451225668449871207396101932099655032479408510139586056184628454561907037791337640403373250109898159223743188653252734373785508551234789071240582784120525046655840705970571260002314415439575305228476342847625486582608524044251985042046574945961649709248663402943969167882206187968611773598702635488067255993778446821747458086632501189818363543544275629554193735598060392078499480557611422567573356188479789497263464852860328884306822015064724631270329381331248189651373814474869157088513103020159401521498867382990676146079113371799553407479175017330821304979739633402204962054206240423004950306931008816904172314628543197255296 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c62 {j : ℕ} (hlo : 3968 ≤ j) (hhi : j < 4032)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 3968 14184423320178795708207769844815038715444965463734873798971608970519277819088360433595265868177274294748064034736134479882994564509964945272365406870627001775219007231912506355417663203578123071824202283857603395574248716616080234145611410456074739230807749942809845398709107476284977512381454126588739300975744768849851779031406659423800372782982543460112926163475012663102076794267020935355884095284969520014089494623562564479123001466415288305161564692079390432436613780797588731414264526739700577092298245102203558481367234351060685733631754731616818552670081727442981675197668394567332868518925780528661274386269963296949304832206646928043413256713506907294254051673518219005475981989602319414585374852842853654910440987693222379524009360804684010732464396948771798108073144833147628727262814357422548382318057238890564056822437272101304930714996473138581840818215347802732236123968798796653062566697658510535497168980802102232456396889317833805187192294965762183816608184785413385921638520921286033434949826544137385588210844366892856120595000909260845473445843868119055627228382058082577522526975910995491137476274760974018075147938406294855994067830964637665676425859405150242331394928443458424958924866232290231337520242474140173365794024088297653776576802952454047635875438468919234470644025257478646686584193092876151593890071281350025089 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c63 {j : ℕ} (hlo : 4032 ≤ j) (hhi : j < 4096)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4032 13608428758614558908537692013653659647283959145556931942721380276399068384227290674861805751034900281545059313296174878620349595330635964385627706837596285598148449173219362908507823705684044215112880155793300382883275461363369777008766201436275319861987153138959821448962095971730518202423713303067271138607808229814494340887522444694700402580448048374818220916516212466872340065041651348870361577894196422608317362883167418225944553641728759929858470054129373715744288249006833922944984144187026518144532822282342170641500755319839683053742156536501590813323491603902428978303508248956929540015904490311233231526424504065026463444872104769805117822629410394725298535321633412815236971384463355917575838653212839943202713791122251634042373588609042914787287949454949311916594803275847555559950910007025195540640810875369080864682804754278454144666729535945490333894811943555578106935562398063114888695545319958580690596339482845156112802560033763914539350832249286480735546266156594730521491103093672881985274176442334309335810701906977029323350778982054941419501280360694609313003386029395950035537212720666290303037596963579997532805679390523133442237902713703930789765803305294286301120002268656152724707641584674577276180044543329487688255781618103449951821230333582014908616183231890940369745408186639551400454864791407887195181795182428310528 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c64 {j : ℕ} (hlo : 4096 ≤ j) (hhi : j < 4160)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4096 11259875698949825585129909235660357876384919691294296882654832028792123463261145252753623563918325251709108843022528086188767929372167848327555792785776232348138790136093442449229235905137780325850986702335714913236735310695204374868605459569506267727904426138550122079001951329051581787997508285956972090398576312422599770705631549638689077116239016149796213229229082100616420470088771450585292119473879088220588843794521549022271376160460557996874622986938381154308337381200614156328075821591955053982172040608264469048296458262095590942994357158702149558067855646027442431944264392680522477626815870242184653985229791273155859384912350154694295834522577742092262036697663723108488678992147657184329760209474458232077980174723430851533429092638127237412397745663476458940700555613576045876053960831885987168126938969565563416654150981353393632384202743918301216931568620472620273774697781460107683055539576673909769198608029839123724544914584476939761041393068700803849558469711928319154710719697803454847703647416757434135083782796059657371856525240777275840051514263896035824261651570912284169228916741751507906327672853455235717222567681986607029174716421934391461549163776896129374939947657132116684938635185164043172326347744967387819045383257067946673185958147308053938037655200663118165108584881032355304098560103471310428370967200304633216 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c65 {j : ℕ} (hlo : 4160 ≤ j) (hhi : j < 4224)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4160 24117290726472648713193064797448612742478427150045745416958378822844797792910198587357751472141542053922317775030958373294395740413801260696564097316212491639980902861752708362128844667695146253390067050086859684157113288956507743001060413514843592865284120886625894529961649712675651490476294341086627649247481196879734147201651061644817261736222380595805841419701295528111267018487040987659743575345917024085306225347290654991678246166461765618682146460900953562262555677520510520012362544069687315710076308227429433268643870912228504790926856546445977719744908479517218456879923869772971133047138206031699573011749791477551459456126681098646542454456687555385390334550413725222928270842009639529530120357425989572733830451181082877752621512630998629196306258397388477406553039970119771673691650225450129416868756015727270802577250965091640512639667030946764120810150740250447370168391860004202121029732134710086188816751108789804613097937967764266753699960691553839753273678241054379091090286434132757245045260647094928291133591617333721446348060650090019246045223456807833685216462974377331747954834152436006473933585687335276784697483638474796184844067441383069454263408720900597106145977977886970217729035450438495051270876581816609007241802497561381335698829674793102084536965512074731772339214465578541128010272064139646858128164060901985152 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c66 {j : ℕ} (hlo : 4224 ≤ j) (hhi : j < 4288)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4224 178331757978389419125277733273949940168026844387531231491333458842720021697922231336916377517369179571882474458314018643793267356343332198938925136310390264862141487686727238011159528641148664833448625196789066600135928332034163593538374554142838522476163735596788346062239181443311501051493220512651212163809760762779193821489748039227475691135077815719763101185794774179079630687645274471285037498503467263500920975554889867110041028717026161416190576231874606672204808537259991535272049561638914284888072257441008059899644274498634408560604973618781213385645249031683850214608669797996097251712969358093089600105603913227148202348325729354191874335771339601370526852103859968279495665392570941044981240637709947691920144652205540717246839073836052664706084711459961218983476818670022587236414873170133705741434055406777055913740808353371139272586061816611464529802902500027545847493653252460541379428300426882858266938144000783825357876010125228029903401457415492113287255548137474725450541836532899292687304293078994668030228856936670251853189826210009699171482098825749844794172458631701915280667312392628072507046425345489581943664278072245126027190080322816073252711339202128603240161191411090730752670691053456016483667822426206303633822408755085518321848017474631584115458020305044627692983278625080053429760807201055790734733268680360192 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c67 {j : ℕ} (hlo : 4288 ≤ j) (hhi : j < 4352)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4288 15113250181062786889764607674751280224758100700253457189488110553922040317980605934256426426196111856782994119230121381277116252477427258988058870618021593319342504724766602870335335718323258026294444634853543471395708541189104034368743782165925829083954571974087309042281266994743252853641449662321820597979736881359317824182174808294055112738959864327108936062949068857559552412881833517479296652212076388090769292254657436189961932782135008766883895957085504821050517818119947305214299276605059686872415154684669814965532806347116487550890751985284325366402362796958336068120815310487054460174336440091870550061679704707567781431780658864815595976203369702637759630228927662434671964517555258751662367631101922914466914041345926107670585267704590529447274799012156627507494713722052467348515254455221079791386075218502599955918819704343458229559675787020267985927160678940461908511956661087471493426453318355088855413144729687849247408518987141176267428698903192163007394556049934219785353941312962344901749041050387968901988776184139639381190779332904054530817977339191179284624098527988718972970633219721950221476522650215540692724014673721074476581794116743062055552725558856847542397246050608467775512753135123948311496177203209170056718218323595115928107853946949174376501585822968762442663108678888303585287439419685745278087805427009095040 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c68 {j : ℕ} (hlo : 4352 ≤ j) (hhi : j < 4416)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4352 22198423584117067091811835995328903837296976014897837071008699448143116175198626907767229133772412728837614761488198857707320285113878969240765491745110513539257415570726137867776889375294724214443444566332014786743357983422451774184817481304963119015602389601161221290507618915276644708108117352266123679495200475950008431097361192477108281457479359600458348545706767823105870093325921442965535604314686616423607558149950568365058240716650804129025887502626501864617066985160139540947855059765496944504568361699941475008537722208974001904273517191593648772618914294377289117967739931565350081268798985892186247632393347300010329515631886791087477795553429991813046156297238562726931506135103870693365436894064340024396702560888378489763740434762321350466342425182579827322810493053167525264765039538385737910379350734059294100386363881397665717417968457624549720924427488813055918913654810930020946156056658567990250905269976972138215748355925235008843981350770552446812179711528413501780158247677008038034499695636113495553665568791865734618641108514592606714402000900491561635503619695667129282320344136841116937332279598160687372243498097857513666752547094645751576977915494691191245351196378259235893688564763022092541770955878225645107312221305798595670744625402805423727873765178665751045723870840809604257378802799962486177838536758517760387 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c69 {j : ℕ} (hlo : 4416 ≤ j) (hhi : j < 4480)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4416 22545266590504640611993693062543934990040582451202537510687539095083469353694161319576822965268351449236486464510949471727896903105086858734583217564477571051963375185317528258500456095831118345168566569571628466425807073283368373299009477631718192540164006056568090957402061190187671368232289851181614134393925820028469774728636733073095352960002892093901807702102569521831806832626279021657731947441436837262286403825143341746203756779286353612632204538524097869504817792097490529624001602596103667604935207965014964350125251069047832555784050574820402136709923208657051064550807094388115764804279287439893747425883919229217187646913489536403215213760559138397322479923518889216124179341946654399801552413301343394191633093948174264117649861745083961063253465742247368213217365772473354370352688863859707240503438110302375253109174925840133975344262743377948872546436400101828616936847598851273711323988630136828463447858395983788493833198610993994640577178830158323853275132854242929390301663285775573297457707501544758931269722626709368943502648501344425922088564865471591069621403056429062857002448697417108994672599026901478768161482556543883578076430935106794579427352968213216363389072669302224351087097932780728253309985492285210471928987397041925866236676575348269255095843626086135530869008414278362004028118843558035315464826717037155368 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c70 {j : ℕ} (hlo : 4480 ≤ j) (hhi : j < 4544)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4480 133126652524220751822793379311714594422741890369315614755072803668508641013682303449182372713929594368593970208338799526994941810030609461036757919311179345207571281982970946655737672239413493859717221481758682237097076591887331240657048876898229239920310223205202158690865684607710385868184887865329416623807745824670155768914051231394140175527688939738198077757908955914254008408102070754490735007300597681559724138224827447478664868580749186697196638973626342144071113890473194607160308732189150680449294756088716375171565701967151326211548664157566431915969987852137449510404086972679000055245990707658612081951781140942807439725230116803305439541925797785197489021899610440678369381141431670012977417234875005431068830805846487178148577649290419781698569885074869412988088315817720220414009379971261205379723919824986703994274194429293805000141819813001033474162857145528621837133955622063097161534717568252447498346772845892661462736064036075996572226754985192123556640264336240860835770286709427724157509748959320187146262851837513758029764117135667564644482828190312623034098747271415604896887952665457095308826528679400230957907856376390780776008286893824649588710788316950422742696541054181313585504521878301370029467599215563072018644557172840978166481913856995257629068468409998434819725292988626360631495150622431040943340068073756948 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c71 {j : ℕ} (hlo : 4544 ≤ j) (hhi : j < 4608)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4544 18991642081610803142042556983228865975922897871563458513068176060081292544936924610397440550101897624701845165015559532264392142799018368147958875229961581446412715293896757110606744237253677518282786701251695855940435073121218815249508958941751555836249575462032894593357752458234772968528207764712160149098700325652344013628787619244824085423540742049024588445880100521452191935877608230045565674578285154867519964652556607703809825709462863441431207262880115408346113710339160503762882981528369600526218836908512567994653570761960171170663615320799622174313752381088804240721115505669731037238460720280470545356578647679213714639855995164947475850751446815574751891535182231994221508693456398279499520095828439633611511001568438331655053038733841279438341729182691666958191178966109892468674654869761709574737723871126227688945966274457480623851312006269416535545416837460667607551169342989168132065533345311197079064492085593341527055865103436397990074218305371770266264508730101598647207330836969557109349520792292634197226210162129398408688596781312243298437422731832137598674458495544020022059509449207229825601956298374535547174795387195764142036040532601090274264486536668136033918394814937359617562828402031110293109021640486229845445319622736229263395733407828687710235437784661530012499845585296681329047770769717320377986660077465328256 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c72 {j : ℕ} (hlo : 4608 ≤ j) (hhi : j < 4672)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4608 183355688703097474175071467175158370494758991606385015321461126641915007059254649471264545639176096946976177983411250166522247288703755899165761687828192954522136296700995220389963288696528379355716413851297884225587214707111708634326091130396647475250727026711709743612899386897404186639804093615447113989060621186805085682637917114058937788349484315288295490517880566784841339872660712658518756245749615074739166209311573475488886076198565269735393346126589395637078471222640047207516769470226629684627222023775889584463482620968316075389619046762033427845155027060275600699596394868732093921007270215280251843460354650439351194506411408072583456307087924261537741422119053378457910821367930900032306813601180736908760560306906223377763354026468618888849533378467893854924368266693268370146231752474754370774204544306415033800667884123720202859467794234320586142740955408174238026301691680090654016412018371710302352246857984921004714328090906659375282119722666783074198244266806349814521111166827022968097430472192361811655703110488191236918189317042973876056496024544941295570275506726641474670075472563006212298915378527472995329587263207419454714249886198022612462537305626915594303226060325822546668019109618589383986864640845083411647615451683942168839079181337254726725909706578512816721877492091512318265526676566809960583457218314118144 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c73 {j : ℕ} (hlo : 4672 ≤ j) (hhi : j < 4736)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4672 15765811764525680288248642350233109675414794901690050530424370169637508162090462754936827551617768852525592196308001639587506131270768560487960150439881535556678278563847530533362072074502278422487830801193783783428394620162638004655438171458555660426712278920435966342744023424338379026976134406657425476038052735419536883353722309758500902611697073329137787106116253205005501368939729836479032256858615769946994540996701595325427679474729284670482515683409825056572945622533398008190394899122473109830001176146847946175907771215502600501037815626134860514196735141305027362883487996460576142539447627504943920331823670270446658819854892365025911072967810985752015213686131537849993342408361296916486113541706094330789803045108707479649755835391502843168849550559443660765166647829222070271125983623934957203964533577890972678866266618969571835555900803449791931341864078617769858574091661449323466859359709359179012886352674220851364213925324892108433724882882532504269470342876150969416622139110929224892576304805365882508181076107764010956687690525536108533127889385201894678811127797962347624920891543413724649556908428320897294121056565582920537533968664361912902673211579706466889081403380986728112133645562788819136321507955728809863054927335826918964340504932597173344297742330423593404782152135847762129302330352862506389942728410295949190 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c74 {j : ℕ} (hlo : 4736 ≤ j) (hhi : j < 4800)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4736 18328642647677883647891870650269176404207244196160622198526694413887743346604467400412133281802405256080061720748177961127819595376328031567830312596786998495342537601605570197164837747516300667973912963620488181464759586322084864225731726913471907822347736728985680632284254026577240813033102364571298971378478094029152790295084141730223049896152611232931842043102464235990215804956157184295510193802063694561113685842061971501499550349973706398563018509167531035567957190342355245265286798349764111201188214253023637918416852477603917999837306262322748763555818393017981131247205303068323371178715000110847432074866570843949939597553005488579764777802057424586242248997411071934259512030516306074065925598721767803456525422783346900533984709447480349129410932775236088382344854388012842323683397359203749356458489855636768524801920454084725334255394222690715302415939729929915462882778089908387292772838770157961376063366532672451185196838539226750743073068254609459948240449585415071185386428930824246011489360559037253103952603604727058852086325076856830767226557485478846160723551233214645893546493864854105455294974416773225072079021938033883387531678288519031363960371811695578220919276784415570147405770891426980408004780614511528357133724250581491159132126639515724584765093224382729113874044565272010552218694472137846088169245885136819600 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c75 {j : ℕ} (hlo : 4800 ≤ j) (hhi : j < 4864)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4800 95453917268957744212945484553435322885676879600648933803080092994464544714491210995290279338320933061842495606781731752710457900202711092749561759748916726740384925150048906665032295681458693129072197184516760606811550754590788089214479825534465940683934309103179700977810938587963523837241819689530660423001647854962675670598520856709078670710113930105007252510455353810219451385857040710573881885069540723108383079557737035240606442521897995720640709839196647899383435647327210486020653542681133534616545672911246986166020954519598756008762246163168904047985190679597844390007022461240218155614988345459546394192905992630355460807298439718057414317512906443614771028034085817613906840640001497432879683363050308750165579363591417062153245023789882518800993660521965945560196791346812871642351707566847842633569368395839661982835584115038330713860785205348019902179110392228397716008177293519429562717248511072698485663007403573256300770794327608060085956616105421850197439538150894382754587042140234996105545170954024763735078826962054453710537699444520833006933010835051897683714848203829513481487495974638099400746811228637547718106576935402475408361654726289205928099156840830911689874937732597197864527901346332886471157831747459843051175921537366179323440850866583673334506933053908505243648082011437116635705903251452202003981767102441472 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c76 {j : ℕ} (hlo : 4864 ≤ j) (hhi : j < 4928)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4864 128104254792901372522739285712397554119391797813998762406709302430715398624948192530819582761721051391909040412476887429248940110907745092550936473254989169216375962880586241051147699704384665321269784831391728098806295113303752326001847912641660233851020792298378934999043316226427374931533510817197946293910330236973594890445637461372530876122254716298647890689786174222114565595588835802379701072911913566424470009622686146729497927205887565519604975889471729934104699687055621779461450146750277992050529447032747742224797451130180909325493556186858654751465841016032659784875878743727225423438997941115856900841200896711848383800068593641258312100028807262146342261849533245736262773736642019282128314815090680278823198383072939696529687723120116904489658985826427809135248769567575860850842112838897099051215855874612343096802522323798648358046156205158389043702861574604325317554270785295074626276435275926613490092137148757389680288282761221322553629678300995126789040616399829164659119857479045631267006480921268127465612395708837750351304158257389700840829250402851569093771423000340716815654838300623662801611923672013072791686793945850815102769682859486052052923214700772159761725455582229440767951664969977981748676571976924073024963532863232003505295239062078559814017492983986644903783803404154454989457832609074002889126797380913665 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c77 {j : ℕ} (hlo : 4928 ≤ j) (hhi : j < 4992)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4928 17710149448688275436911102532695293852898752549035998902749058243933664446305390062542545720542295179572145547461462403460502098747789567035898743762766098302357791537825114194793495475396052479722362510780990242968624590524051731607662673321171018987206431010007312454184924683967872739635179550467968502635557307295376665124823326940300749636530949825118368167836231239398704845586477266692025459377900587029190781040575884066252146238574494586877220591736957535013741075706669234257886921473161289303801135243335637029583889903265321622033000936489871401556795770925309538040361802773796352109726226323235702524052129942083236738008799001305316248121415570704447781837690500509249221418700048757975325933542057014925043449601351796509349909618325923265183808328433463366773114511315680891175535476275920905495543345945535490626578066692617717162552307775884293527650866393766588360305097791033181114855637686186567948395755254388552413412364301017548443007441937974197928486249140368349580393270428998636638926265139817525766291957161193714202825296753295374112882244363536448297042817162150241937458997018839431541273957018240096067782339925964647550828857887866001234216305344349035804266501815516051090877120990697344192255373453951673672465387713807555970507648983864438385377248696464983302549944826461204261255739202743643542561395537697152 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c78 {j : ℕ} (hlo : 4992 ≤ j) (hhi : j < 5056)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 4992 13511745810631421833679451520921367138970095615921367405608485595702733913683163755832365931228879022831507131459511145876776282673396392734199244494398891309224693896562311819574565583443457691461743794927719767633550335187462023254130124719513113668988542133821987229371680773657393662751407065702780054221756850439733023913155381714793918409562570983977243079369488023881903552698381736443300997187245554870696324843494228421268973240915768768947422349650582445482710634718658398174326368926253244598682522613469704810826156738295777016800596420621231978702009521986130237588236172377560981120806505397707952867780637287055432716527428708821463369481621433791719486626046614168490409164547067757156793749684732491573029680266793237764179480797079137698772433737058696826643556968030915169538204728721275691789437873175345394097997143014515957049092105686069449992777326158420409047175320131388571668002916526718272305262750002213156716347071660463939205564934118757489497873186778881641776672665355835788391071895927259807340432333393733536768483862474972765931801263922137131683169627081113213666084967957092848516103592013931209819500309042868668634159400407983134524588294507459010592393803683513874940845356239611185489302927447974754550538730740013445953341637244989978421794241019301343336582667155874735232876067796271772415180962974132228 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c79 {j : ℕ} (hlo : 5056 ≤ j) (hhi : j < 5120)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5056 163265637887917166050581304114232918842300926246208292022340355867888300702819853267575853069730400390574292992141437017841291026554048574068708631812514505490709648722258478824224805717649097706517228748954341851983395777221908675334341475909240538233830543959207187907052048404839890953097780805082691224815243348465750759458149239852345098200576249301478796538856552740809257970719224094559386031892667412652468703179929859411147984542419103993438215229456212278308224799653203091273710653997030628762031844080099991072571291444920726686406792134948210845874823696714290658807302618420918197894411838533245605057594363317617135464738988387540057505679753713658440129388970807432444657595203397178687109821923708215879540115588762561483758187654145383785075811984326116172954657766199043122789238891784930691614396095968832004435508175144746463088076352995336027423744161298889514267724059082735242957277946134077042773885082310832041193945014277629639028375260839777179880764617454110345028173592267424687227584532757485115083286863561109215912229984328100438234274157303185068535680440213622013521941600884360770289700994508188875406335264584259632362671081530775864745166926779757986512157373367219597134058904816056739460637955702173853424646970475794178605819053270362769077661613823747689569835360429216853547226666584342612862593435730304 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c80 {j : ℕ} (hlo : 5120 ≤ j) (hhi : j < 5184)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5120 23170514933658126227242605380888716425004532846645209349017267707224320421050670409623076645137030080256530876971302212412485365325432242961352900357552517190773739836101949396723103755047382085925650212487194319881293341965692380481842095781033950913309301869687353488736862770474808439658009039627142771718808769913662046642126647537084280823786895637064675444937593461499407346761641661373137365504955941214321180140843042930261682885499499582915024356111942953891986690295937823563176579529467356324012768212446634802868894048819484565883878424930221164440429249403257308678160492715426998040729235967736094006572514452240662450440426349195295228357575219815647834520207291044352373245348952415630122573266450127268594874929213690904056071145713537554859865066859428258777958807928102642773103568643417109252776676620715748409458787898404309943782008916668042648745852480144725819073832684758015745183529604300237923323386578384711133291710423600311992651081740119063553153597126379166284554685235300049723841081878348076665991531654169272945422428141499035560945166239483868201620811403984065342367068631159095438081308769242383271522265580705556992995081152727895896312851336432653525867867487538019970758803016648661211776244246343958163670476546427807216327988179448417493566983534859597352965622034817346125336881164006528142933144426469504 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c81 {j : ℕ} (hlo : 5184 ≤ j) (hhi : j < 5248)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5184 185868727162358620203258308504878097266415909742840291021590842694047291356289310291286771201743190874615867098626129170417738072867284779589715971912684652731823244557559704312191452524859329041256303955479276463042377115460123943038555449831580575274352273100537346284337821390335297242026726831605885681885692877966691681961856206569656226878273279671686867859242526428736540522881055789319316643973801977252695766997624519165340700751573276464723264219018792387832690199651780150327584019302434223287946297685807666691030127723725581142762215401270935554305573639562772360014852823867584064289502730269203834701900184020700757330295169319783768556513283209027648725185517332556147693398873365598875554562783056780687675274717152469939743059481865653653514818384266220711045954352758915986553340955315152781277876181511559019828481590694864283390256145677247584239019834868927936284630120020531580498905418224244350912522680441044339616632435525636566594229767398784704610007839318986480093810990564169489622688104977262082628239931766998505693815697938147082183019804429093062560162471469988083816053427077665517480518906296121618769623560373423134144435535761830824028522592629815852460167839810619792733843489973581298573743300831887180235706976635581336557308981790645508741271969067030916584230098253611480618438790175156534980932281422372 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c82 {j : ℕ} (hlo : 5248 ≤ j) (hhi : j < 5312)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5248 198425487982965562098213013983388498990603621118639038985722988436816027245308753055980547600189980776737979802392895275833137857268204163527277374669461579176819298945944482646048910777951319950765685757738161608050937393574870434140620386691211404361396245889018979345600902466192919910805340789723606762376564263634898244952153631311946097609950646688536688710561966861599556620871036483682617745177578679519339565926533941786094338425638051643088945472219465399628590502101078307378683600287977975072448275964412471371725902371751354028879014936733368808377229561439712358823767189559041400502231732052061429534489915740093410546602415809963422603756866391065567113111371903579235967202701785382886497718294324639650694883150953786758734098040311847172124957685205030214515363040975621372730160638426657811677342053997863391506191439437593061657984336600420171980154724501637057270450050093702535602968588839519201193319761694832376695666963457995988673512472838560667098520062901743059705802629450652510044311771667915013994132083840115205697857994062938641550873248626379920331606117891514483753978043930391884165965263620612402510818694105795516464398982770008591519772646528476499233253352247374938651010101493740962118072197630212684110878858085993670837174727720537174234762890218514212336541356199857665402102499219679541652455457660288 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c83 {j : ℕ} (hlo : 5312 ≤ j) (hhi : j < 5376)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5312 168621185515306886452487300606773762022007330835580373392106714939979113948810984909196945016683278946438710040192712103727939630256096244846733343241134156262981161954280263513914251289462373488430593346197544864267128070245983010512812197500567575314358250196470480471543356929618210760481179442825711006830708731869436545714496896561913846113704896335621126159916841217413254537584281563167349531036630948018608470196798784369950302754395225651783032584616598205210133734027035728703523578007972544019876507333595131898907559018133540515177941878634932015782413761476100336680270989121495277048704293952528700920503603828178721302432140886221820238080283272087891397492267574457169133182483724114641565627653763503892385808678673731875177173131819793907247458464060715240319545664886662130943678843215771177101009949999858717541355754810641185782829984104121873873343603621988261706566638060520048719309270523639410023223767858889043595729509905669585968018497320402464072911707725774491386055989215599935112461054668861317422675394721738914191050516502262828331921488476214015244691897066620047865769861411811249161873055438524723456049779812725795093879582891653323137480389809609235191419997391696194935729670445037939082875889403597817628949495926602871872725227294379732587013017102198986102960949876477956997070332851338468884270359432576 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c84 {j : ℕ} (hlo : 5376 ≤ j) (hhi : j < 5440)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5376 205959544475329727243289926743430455923899404370770071770855631085583298856806456628052154707813970709687830098911804408400858905208485084819643416755428456254671855125407415490323910902388697859347637343307752607708356620621307638415971756286059740831370052582892905040928982612913275450820519726340377402918893321989667287789127331627046397589862554728501374433113799524518391880147320265923346236765390858574524979898718585256801606243997477590318196367452741931806467910388347757815040041131095443376269647791049706422226241284449700505539828647336082310807271050440548691431782316450041876437691134554228939920879521548130475903731079322186302270663014971305049853511450299041565268929412560348145602489295080510781009102228934298221169261026067789791891671835410993272891230378105096070569760033711873547490552314041958531248953775974948844800615166859104529064390350567299728557411116334252452867545873012765291925975672708111318101994623699757732112132179895473574695990684320355594049471039743008485718358477663985164125537536103116520692574257584109268538034695197721258143623996578272667351132088303023205522247666325234624691830832861027943340634344286762725087009083172986242285743415820543167742644597637047018188201194852007504558367257651562304822967474120423135804858745397476496105775732270964313639865887900491373388061998044160 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c85 {j : ℕ} (hlo : 5440 ≤ j) (hhi : j < 5504)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5440 21249605072091129336862912090731366718173016568190315328469711948133684804377627557723592241247400779994137563568787497006005231869136483839735509616522616449738296170561431208168936251038120530841761056777335091489489143620279768002329961326717291007875191639192359217819667222693805675540584600065741539875420936141199011794308920039522156566663263292637203717286513328681707201508494405955140843961191159215866785414070415760706234280390495637691834530960793611808329019003313494272616318474949840715165050943267091553599685159267818573510844290204371334203457847453297634413313199966536095625768084810433892688082365199565679950544760505207331515742985131675682604492799291491709801067631056322374915226600081116999878278576240443968266177199281382473252668622406114384201801964779469495109933480647445954273553754980069133003892251304533085291762388500941788109402262242631919495160867462618858393349714492785286302514726461928493935130444448777394329383147894809311053136147814961080383635452895003967647478099905889405186853274779236107328929044513489444191389164451572656097981413754091598458653151998025020789179517988592093690424602154552248589263136472361233059224977412641175623082705599788221618320246681659771331019201234277732187361302715147296488848077225169633151202821030513569878584110379613559130950263769994686459390554263709707 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c86 {j : ℕ} (hlo : 5504 ≤ j) (hhi : j < 5568)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5504 9397493477103714129132772072066447775863154053548906578342477099520252932263442156391790262307372882109173079232318445796215170045809376658416186761721594409525956239293943382511940627055642940253964860934894407298813677182059274167282977231299617924833520717455079238598760940495677445934232585145386898430396391834112341907559592610571000904080658614100283449380434156834570727319769488316496981421780142943678610768556446887901025807984540924130947476729593459215378793701677217021831081328374964500370567261987490756712340371662536693599338450434750900654362450044740548520198091697642949614778790529320144048249590688227955118377905651168523978261859128035053122871533462272430425698509077885699476568381559738460756306925037183531506511758882409177390117908884071659065068169638116942200422257773692021297408034773827521353598392040409639899784826030729237246919733857911322092244657841748554772424015164123083816480624237855135973340316215254855750609832608388097523181044422079258812299976028147144358363051565865666728877877203735552971004008027866222601168789965457579852127335634486337457975361315440816007949981288247575498959049724097787112348738193161297633118897001174029679153674820508805010770564305329911825673213214872174217463116887271610274220557114168816011036386603934802579620040144103015387232101812221987033007262818158464 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c87 {j : ℕ} (hlo : 5568 ≤ j) (hhi : j < 5632)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5568 19300694906862586155328786094557850655515689474670809659907229945852542871957981719514438158978123498358102387536737220803390761192606649132849580471371373525577953897688948011067457800677868113491471648769502563594123268459484344607095724489874407394120311818983935216127451754357331222967082328700356489026177383315823077359217043593303490066544087866704772064434541033796781862479861955709546481735328936670173923115174529338012195217944635552103203132206239068484356350686372860185524645027023706623053698077407375003774211894548002996448431640675286460736862284861344587062462495281447896007874264559606282912195524948611039954569863821301453360103798528341612678692580089807467919608883065376223191197951230800315264208731358843477724711563669836118965332222995049160785173182785373996815951203139356399392484212930147061148814677769780710136024834175002275888019774020097646394136561532894184536344060785231714045335948417581061281646142108875972967899401208006000615766822503187722798321786000863057526820968455101110616246966536312021978599004120973020154921524941471896911826109357701198746310052152972009238587411414280981426701858207969838769278831179540691191518614118951868912906426573495823125792533545550589708140012334843231928031791621758248747675665786030063062799664213376476316962044197086340664908880446263804191698854106973440 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c88 {j : ℕ} (hlo : 5632 ≤ j) (hhi : j < 5696)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5632 218515078899471390865328227433174661800839398227822610396424076660781660985568550165829930830321949490129554376914814616794723472956945920374515049965089046795622826908684903739734786501295889621284921436804617381154180215169777174200311812541665970883346836657187962477080070018979198084635826264287608134856834968297212062112338067192998629495117289143723723198417451053301892131847446818727733049438981834753743748306483216103852371496246304328689010280728740672040578460728835682657266633248386836099903216842350095360560562324577647214130925379688874979002106745169723125328150404739133705116434681615540530031214071810463113043443883552713741112104429958750129527701731703801235410930109123943454499884413430062198858102757640608696169901316102762407249567078987543980334069596939960688721591071719244866878185236726935715429521726052042736603457012496155103259676884937433685724948505408540081275220634366525201765140170066787967855962479316290120646283687297620802021878136049123454190318844315899526837848744366975556962187011038470290424693130935923574427711531191016698276107039238607425160322845260797841733670637963578168435176385050001879933820468951864846815697310408578701055270998456979805790799838635073397938887061062200372461610114209195862548462440121113284254979597113271626132265089988932989235786596127020829793816549334813 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c89 {j : ℕ} (hlo : 5696 ≤ j) (hhi : j < 5760)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5696 5489663616228040657897434488289476295604080894170488483354622662127677049949892271503051769082657461639306057099859038002518422622224070799209367196759588364366450485316701233297617819451584789032616047018718541126744227364098061069131525774314370350675657459341655470662058830719504457448228859881190626858714845742570697404871717310626812371039634660099807480559067414177161747540684618332597220692728502489887950385375610148187725708337673890791378395160555907288265871786895867877249917315767466804905901185576943407884048749846440056937548453007221679705602745966760070903994227379698034682005580516139671081721307360465466969583315508374460825566067263234468185852519306253258517469256933180360059562950970999496347379398644060116840477844727926290016576833371193221878784715031874311740931669165012923718334653570993186753761781688723494077145109364476389474141942761623610807674384541705890004049946992028382614103035761997146951309203774283645574431477275752578801029492634955679067625370247593462969606584526806271666643858175222144273153386374512195541013040396057722955756366262501890764056562702420553087467347380005099793304504981161350748323074395467614951706434094278304692932083447232701807433020190627294229280050153338104683047615637597314446928717971803203425058273494954966330353650017828957726966143293762218447194517082745729 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c90 {j : ℕ} (hlo : 5760 ≤ j) (hhi : j < 5824)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5760 102989966653604365619774732032555400288261791590235180253134425178206019097003062225734003445988442088775423697603647789261610219381036382866125545490509063896296682083965027770312495104754970749068979419290071770144515598076972719990675532352554320425862031668662384778592097192744443801862910710058394350260630375959861768120966254198651966155693881621414566395282572265643077833293452472221274612504499599862619212287806318806516080757366256602173153911637552942947909047020990870960255841336784920066954128710221862477851820068941818249181350559944056636792544288014509170866720135801383410550835448326622775148896635157485085799461454219231475099939155002922000699815674968971957909905320784152454785086929174829310209325467736263484078147827354072936490205695493319641908364899274733202085825475843483605752900916207846086973182483371760038269776586576299038525531311306990038416766080925612191682453821337744724719657492134662653004261510443482853021845467304060187121041813777923893950449399466108266009301900167201394888396886706296987430930751069271850657637882281834940685062491516484142872149670852567599873540830106231057596906401703712350204776824155650015825967909064523026562315213979784767730549868551109941294588153327087581350350185867573326398809298242912878584293983328473511720750698490184024664894387270202130435728218270208 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c91 {j : ℕ} (hlo : 5824 ≤ j) (hhi : j < 5888)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5824 77874145519456714055184640939588602394615936576857170730094799150082931286680998983415719713207086315456348510408624428263746510455485116436590495755786395559783595341939991200614429719535201848349062337029735584905832427374262914299608899425197243422900174290938847586031875040890344468781865440593740997167503698903096281460506095023549453410159769369259281090054498055418829570266164014145647995926179742067617815586915928246799006120238854684066903454581926778207984913559708177159665354181723286076445586983664334664816071945536955290201505083956894458940635328121075108669300365617336211598059049376970008861190268011513632078819863803759091893343283211342521129562110839375761465667017507588859438390911100779984169188918484605040870176923070631812632275741112471452814600118953270502854645224933715940158919011596318013808799656228252907267563331909926275924290976316034681711562841257013348857019860604090206035620228490427493305957492552644140170142392029860975643045277155114418942856363159808428673191299870381617622500729542313069991630104332507701367513402646602761987553811459542921820143948507100947684099792826992951960517449676823520860057712233656631249710843851679297346708323961027343739631429345467337402042695057989908003679034570819439426944222526663886350132419721746985140421952120575266009689746683597644345896756022912 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c92 {j : ℕ} (hlo : 5888 ≤ j) (hhi : j < 5952)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5888 27330506182363743026990874087791514505986677160801330851747960248341547176055592614421834485375004720327816174520629428766052547564669485626652779273748280528554623925071784715506476572681317737802038333391124124794629041178201101235034976422098720734181701630088069410695807871374358146904997364880032086141078976667468482597199184582640493330608229419195132607311927246621703144221277267358767247436756256545491576379543468873717821497636651795527756920745516845483096813796587452356868266599843823630596351591952355619667269876663199477314474647605912315290224188774536865188485981673163331977399383057735770481620805298928540544270819070370057696942283760321458579455834851230820428934464875456327730684276469015043239220337342463620945289142290328838816797036138741543666744394150631447418634329077612517278040928585665663514130065884029704300028359998030431688907424150536678046602531704789680218654368424816377547646705310696752402262583779228831347947778967638500382206633547682273199815654703424240864304510980369787567255005153094211643050790183685807706373259026996405115585001967570961678281575850833065215228924425709039490016710236054729295468322318525730416918343563190734986321093547414541421972530474873446949392793689887527032102709042689334098351547597668790216862858035110423529222913621241923786453012388067255036991801155342208 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c93 {j : ℕ} (hlo : 5952 ≤ j) (hhi : j < 6016)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 5952 62804652837389210251944078058927027387389889638583677444014201114028070121640873795510182372999965261887487078539791494932345985556496005463973778073748732071278948915441858707297435945122601589520395656963591979728902452340606674173465947560707899187167828579399005526146491732611185350584572254955980396475377563164167131909319507303015933747288057396932196241192447901991123480604934994743726288115184393721104178793540964041378080627554257828048105965044269919532667396958951999804230571285674022117659172091729839724044767380444527118352215080459116973193522744339801991934134789562527740876311126451323414021787319021669373863497701659918054804471774964710625327386217707204396352321558176349194303270732506800883106256857393398752811822437349805007032156853190680247799491459354586447070062301283700722444614462869112760919355641277372058028680069476277485382246308027425949026771608259149151928656308775704111832969585838633021701284576036353919838666201616942360906926218603705624224459231949917637694242818381972497989638390746449983151618774148034159273124513766873879707385709580613256532163357008665710193565680104517783849568297519833270184183240601957645201734339268788850278142705682939624719689848822888662030138971435007992523105991025618486186089284988581703253948954164035729643261037836205581748158827283766899993701221674112 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c94 {j : ℕ} (hlo : 6016 ≤ j) (hhi : j < 6080)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 6016 18997191394933938340057432714012220013144336901055138785555096680645782639498316389679009099901608711403064998815316392746814197117202615911867217887285115959807875385746667677361604126519542823219582389579439807417484033005933114503242148700656309507435277833382895683875921516296764828912571055462886247159040901795935989613150250805679964280816748218750400649553317678846102773047292889442709658025024355873557216893648770262874884931830153103187289559740255152226853536473087338333021710929724307120108511299770868492776494112388197548959699470141582400149158548477167681745203986073628161770138183259241053434035996254482783881818382101808248574503599084036958496286336321757510727753679857328160509267934736967571901738789087735222805871118186759267678395578197135368268743344140274991532327789933632186837363788706650120499895751119801345542651638744947630288813066228657233837812770479799137143162322124140899619421124559814260683206109348694271134849288915174903026396913398164242223359213075721062745147820191557456860875118702223024355810774073826143648772043403387370352199133706761746229264641122726358287883106993988221787155118165826284494240256791139176790695705001170593047973938156583498180384489947577023847070084206167551061001374436243974427273984339292672195286032483292705257961707403389673776610027689268019214620285039811989 (by decide +kernel) hlo hhi hnot

set_option maxHeartbeats 800000 in
private lemma t1_c95 {j : ℕ} (hlo : 6080 ≤ j) (hhi : j < 6144)
    (hnot : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₁ ∧
      Represents ((j / 3) * 4 + (j % 3) + 1) v₂ :=
  table1_chunk_check 6080 19615156789569163695735184872306692515952699233786060216828323225483634487033270701249642988604059201890193587508663241154451317578559772901610599920428242954483161781324544171833655055160894074567087742756460094462016467978222870358221695962108575025229088758701051483511381330538955848777820339309222806918601736238416512873281608080267890272581216915991636184684998029180868499550171783012146798544239574961890172737564982528816210882513676913058519183436131814945465817183077577610894907624850446177229020989420767574630713454710648712737913541645415174042386720429796941978054543112816169052960776988414569731722338920376763236810749938689290739081200113163091455372766366553400975789007870909775234515784846893481775663252667309353528536843273369646908231991018872746035620324490745358998809792527217719585336648735287540011540975378256395406438771623950022592692233165233837454914316938352020641955267240472810322125480308222746071458656831436736195322212291239806025669134433476047537392556487840261877730180309715070188357015784309466196314134538297805600927099256321109290709201422780253768214409204987548307123675308982910955039430959920848373391517189772511748426717538371792142085021561309752979476722546297163449769690408676742061542313794679118830572219421043956813895424639233808996234069595532295887555312380818879831793733758962304 (by decide +kernel) hlo hhi hnot

private lemma table1_two {m : ℕ} (hm_pos : 0 < m) (h4 : m % 4 ≠ 0) (hlt : m < 8192)
    (hnot : m ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  let j := (m / 4) * 3 + (m % 4 - 1)
  have hm_eq : (j / 3) * 4 + (j % 3) + 1 = m := by dsimp [j]; omega
  have hj_lt : j < 6144 := by dsimp [j]; omega
  have hnot' : ((j / 3) * 4 + (j % 3) + 1) ∉ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ) := by rwa [hm_eq]
  rw [← hm_eq]
  by_cases h48 : j < 3072
  ·
    by_cases h24 : j < 1536
    ·
      by_cases h12 : j < 768
      ·
        by_cases h6 : j < 384
        ·
          by_cases h3 : j < 192
          ·
            by_cases h1 : j < 64
            ·
              exact t1_c0 (by omega) (by omega) hnot'
            ·
              by_cases h2 : j < 128
              ·
                exact t1_c1 (by omega) (by omega) hnot'
              ·
                exact t1_c2 (by omega) (by omega) hnot'
          ·
            by_cases h4 : j < 256
            ·
              exact t1_c3 (by omega) (by omega) hnot'
            ·
              by_cases h5 : j < 320
              ·
                exact t1_c4 (by omega) (by omega) hnot'
              ·
                exact t1_c5 (by omega) (by omega) hnot'
        ·
          by_cases h9 : j < 576
          ·
            by_cases h7 : j < 448
            ·
              exact t1_c6 (by omega) (by omega) hnot'
            ·
              by_cases h8 : j < 512
              ·
                exact t1_c7 (by omega) (by omega) hnot'
              ·
                exact t1_c8 (by omega) (by omega) hnot'
          ·
            by_cases h10 : j < 640
            ·
              exact t1_c9 (by omega) (by omega) hnot'
            ·
              by_cases h11 : j < 704
              ·
                exact t1_c10 (by omega) (by omega) hnot'
              ·
                exact t1_c11 (by omega) (by omega) hnot'
      ·
        by_cases h18 : j < 1152
        ·
          by_cases h15 : j < 960
          ·
            by_cases h13 : j < 832
            ·
              exact t1_c12 (by omega) (by omega) hnot'
            ·
              by_cases h14 : j < 896
              ·
                exact t1_c13 (by omega) (by omega) hnot'
              ·
                exact t1_c14 (by omega) (by omega) hnot'
          ·
            by_cases h16 : j < 1024
            ·
              exact t1_c15 (by omega) (by omega) hnot'
            ·
              by_cases h17 : j < 1088
              ·
                exact t1_c16 (by omega) (by omega) hnot'
              ·
                exact t1_c17 (by omega) (by omega) hnot'
        ·
          by_cases h21 : j < 1344
          ·
            by_cases h19 : j < 1216
            ·
              exact t1_c18 (by omega) (by omega) hnot'
            ·
              by_cases h20 : j < 1280
              ·
                exact t1_c19 (by omega) (by omega) hnot'
              ·
                exact t1_c20 (by omega) (by omega) hnot'
          ·
            by_cases h22 : j < 1408
            ·
              exact t1_c21 (by omega) (by omega) hnot'
            ·
              by_cases h23 : j < 1472
              ·
                exact t1_c22 (by omega) (by omega) hnot'
              ·
                exact t1_c23 (by omega) (by omega) hnot'
    ·
      by_cases h36 : j < 2304
      ·
        by_cases h30 : j < 1920
        ·
          by_cases h27 : j < 1728
          ·
            by_cases h25 : j < 1600
            ·
              exact t1_c24 (by omega) (by omega) hnot'
            ·
              by_cases h26 : j < 1664
              ·
                exact t1_c25 (by omega) (by omega) hnot'
              ·
                exact t1_c26 (by omega) (by omega) hnot'
          ·
            by_cases h28 : j < 1792
            ·
              exact t1_c27 (by omega) (by omega) hnot'
            ·
              by_cases h29 : j < 1856
              ·
                exact t1_c28 (by omega) (by omega) hnot'
              ·
                exact t1_c29 (by omega) (by omega) hnot'
        ·
          by_cases h33 : j < 2112
          ·
            by_cases h31 : j < 1984
            ·
              exact t1_c30 (by omega) (by omega) hnot'
            ·
              by_cases h32 : j < 2048
              ·
                exact t1_c31 (by omega) (by omega) hnot'
              ·
                exact t1_c32 (by omega) (by omega) hnot'
          ·
            by_cases h34 : j < 2176
            ·
              exact t1_c33 (by omega) (by omega) hnot'
            ·
              by_cases h35 : j < 2240
              ·
                exact t1_c34 (by omega) (by omega) hnot'
              ·
                exact t1_c35 (by omega) (by omega) hnot'
      ·
        by_cases h42 : j < 2688
        ·
          by_cases h39 : j < 2496
          ·
            by_cases h37 : j < 2368
            ·
              exact t1_c36 (by omega) (by omega) hnot'
            ·
              by_cases h38 : j < 2432
              ·
                exact t1_c37 (by omega) (by omega) hnot'
              ·
                exact t1_c38 (by omega) (by omega) hnot'
          ·
            by_cases h40 : j < 2560
            ·
              exact t1_c39 (by omega) (by omega) hnot'
            ·
              by_cases h41 : j < 2624
              ·
                exact t1_c40 (by omega) (by omega) hnot'
              ·
                exact t1_c41 (by omega) (by omega) hnot'
        ·
          by_cases h45 : j < 2880
          ·
            by_cases h43 : j < 2752
            ·
              exact t1_c42 (by omega) (by omega) hnot'
            ·
              by_cases h44 : j < 2816
              ·
                exact t1_c43 (by omega) (by omega) hnot'
              ·
                exact t1_c44 (by omega) (by omega) hnot'
          ·
            by_cases h46 : j < 2944
            ·
              exact t1_c45 (by omega) (by omega) hnot'
            ·
              by_cases h47 : j < 3008
              ·
                exact t1_c46 (by omega) (by omega) hnot'
              ·
                exact t1_c47 (by omega) (by omega) hnot'
  ·
    by_cases h72 : j < 4608
    ·
      by_cases h60 : j < 3840
      ·
        by_cases h54 : j < 3456
        ·
          by_cases h51 : j < 3264
          ·
            by_cases h49 : j < 3136
            ·
              exact t1_c48 (by omega) (by omega) hnot'
            ·
              by_cases h50 : j < 3200
              ·
                exact t1_c49 (by omega) (by omega) hnot'
              ·
                exact t1_c50 (by omega) (by omega) hnot'
          ·
            by_cases h52 : j < 3328
            ·
              exact t1_c51 (by omega) (by omega) hnot'
            ·
              by_cases h53 : j < 3392
              ·
                exact t1_c52 (by omega) (by omega) hnot'
              ·
                exact t1_c53 (by omega) (by omega) hnot'
        ·
          by_cases h57 : j < 3648
          ·
            by_cases h55 : j < 3520
            ·
              exact t1_c54 (by omega) (by omega) hnot'
            ·
              by_cases h56 : j < 3584
              ·
                exact t1_c55 (by omega) (by omega) hnot'
              ·
                exact t1_c56 (by omega) (by omega) hnot'
          ·
            by_cases h58 : j < 3712
            ·
              exact t1_c57 (by omega) (by omega) hnot'
            ·
              by_cases h59 : j < 3776
              ·
                exact t1_c58 (by omega) (by omega) hnot'
              ·
                exact t1_c59 (by omega) (by omega) hnot'
      ·
        by_cases h66 : j < 4224
        ·
          by_cases h63 : j < 4032
          ·
            by_cases h61 : j < 3904
            ·
              exact t1_c60 (by omega) (by omega) hnot'
            ·
              by_cases h62 : j < 3968
              ·
                exact t1_c61 (by omega) (by omega) hnot'
              ·
                exact t1_c62 (by omega) (by omega) hnot'
          ·
            by_cases h64 : j < 4096
            ·
              exact t1_c63 (by omega) (by omega) hnot'
            ·
              by_cases h65 : j < 4160
              ·
                exact t1_c64 (by omega) (by omega) hnot'
              ·
                exact t1_c65 (by omega) (by omega) hnot'
        ·
          by_cases h69 : j < 4416
          ·
            by_cases h67 : j < 4288
            ·
              exact t1_c66 (by omega) (by omega) hnot'
            ·
              by_cases h68 : j < 4352
              ·
                exact t1_c67 (by omega) (by omega) hnot'
              ·
                exact t1_c68 (by omega) (by omega) hnot'
          ·
            by_cases h70 : j < 4480
            ·
              exact t1_c69 (by omega) (by omega) hnot'
            ·
              by_cases h71 : j < 4544
              ·
                exact t1_c70 (by omega) (by omega) hnot'
              ·
                exact t1_c71 (by omega) (by omega) hnot'
    ·
      by_cases h84 : j < 5376
      ·
        by_cases h78 : j < 4992
        ·
          by_cases h75 : j < 4800
          ·
            by_cases h73 : j < 4672
            ·
              exact t1_c72 (by omega) (by omega) hnot'
            ·
              by_cases h74 : j < 4736
              ·
                exact t1_c73 (by omega) (by omega) hnot'
              ·
                exact t1_c74 (by omega) (by omega) hnot'
          ·
            by_cases h76 : j < 4864
            ·
              exact t1_c75 (by omega) (by omega) hnot'
            ·
              by_cases h77 : j < 4928
              ·
                exact t1_c76 (by omega) (by omega) hnot'
              ·
                exact t1_c77 (by omega) (by omega) hnot'
        ·
          by_cases h81 : j < 5184
          ·
            by_cases h79 : j < 5056
            ·
              exact t1_c78 (by omega) (by omega) hnot'
            ·
              by_cases h80 : j < 5120
              ·
                exact t1_c79 (by omega) (by omega) hnot'
              ·
                exact t1_c80 (by omega) (by omega) hnot'
          ·
            by_cases h82 : j < 5248
            ·
              exact t1_c81 (by omega) (by omega) hnot'
            ·
              by_cases h83 : j < 5312
              ·
                exact t1_c82 (by omega) (by omega) hnot'
              ·
                exact t1_c83 (by omega) (by omega) hnot'
      ·
        by_cases h90 : j < 5760
        ·
          by_cases h87 : j < 5568
          ·
            by_cases h85 : j < 5440
            ·
              exact t1_c84 (by omega) (by omega) hnot'
            ·
              by_cases h86 : j < 5504
              ·
                exact t1_c85 (by omega) (by omega) hnot'
              ·
                exact t1_c86 (by omega) (by omega) hnot'
          ·
            by_cases h88 : j < 5632
            ·
              exact t1_c87 (by omega) (by omega) hnot'
            ·
              by_cases h89 : j < 5696
              ·
                exact t1_c88 (by omega) (by omega) hnot'
              ·
                exact t1_c89 (by omega) (by omega) hnot'
        ·
          by_cases h93 : j < 5952
          ·
            by_cases h91 : j < 5824
            ·
              exact t1_c90 (by omega) (by omega) hnot'
            ·
              by_cases h92 : j < 5888
              ·
                exact t1_c91 (by omega) (by omega) hnot'
              ·
                exact t1_c92 (by omega) (by omega) hnot'
          ·
            by_cases h94 : j < 6016
            ·
              exact t1_c93 (by omega) (by omega) hnot'
            ·
              by_cases h95 : j < 6080
              ·
                exact t1_c94 (by omega) (by omega) hnot'
              ·
                exact t1_c95 (by omega) (by omega) hnot'

/-! ### Packed primitive odd-prime lifts (17 seeds × 96 odd primes 3..509) -/

private lemma odd_prime_in_list {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ idx : Fin 96, ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] : List ℕ)[idx.val]'(by simp) = p := by
  have htrial : ∀ d : Fin 24, 2 ≤ d.val → d.val * d.val ≤ p → p % d.val ≠ 0 := by
    intro d hd2 hdle hmod
    have hdvd : d.val ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d.val hdvd with h1 | hs
    · omega
    · rw [hs] at hdle; nlinarith [hp.one_lt]
  have hcheck : ∀ q : Fin 510,
      3 ≤ q.val →
      (∀ d : Fin 24, 2 ≤ d.val → d.val * d.val ≤ q.val → q.val % d.val ≠ 0) →
      ∃ idx : Fin 96, ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] : List ℕ)[idx.val]'(by simp) = q.val := by
    decide +kernel
  exact hcheck ⟨p, by omega⟩ h3 htrial

private lemma table2_seed_check (m code : ℕ)
    (h : ∀ idx : Fin 96,
      let p := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] : List ℕ)[idx.val]'(by simp)
      let r := (code >>> (70 * idx.val)) % 1180591620717411303424
      let x := r % 16384
      let y := (r >>> 14) % 16384
      let z := (r >>> 28) % 16384
      let w := (r >>> 42) % 16384
      let t := (r >>> 56) % 16384
      0 < w ∧ x ≤ y ∧ p ^ 2 * m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      2 * x * y + y * z = t ^ 2 + z * w + w * x ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w))
    {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * m) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  obtain ⟨idx, hidx⟩ := odd_prime_in_list hp h3 h509
  have hrow := h idx
  dsimp only at hrow
  rw [hidx] at hrow
  obtain ⟨hw, hxy, hn, hq, hnp⟩ := hrow
  exact ⟨_, _, _, _, rep_of_eq hw hxy hn hq, hnp⟩

set_option maxHeartbeats 800000 in
private lemma t2_m1 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 1) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 1 6841536803570970911225561757665654550152646851126915279638987046215180872116078357173425153281691954919029969596848828508317483613020908605663466212858062009719406431161107276389690018115115890167530884925192691639667598951215295685907789128370884443876240930938964949438444458098672941991881297475141773767144969157576966708029298294984135624005198893125949999142497813160149617840375390665233519545204068274402559412239653659273932098437927681306648638900054538064670447831627104563290013030897724320319141065463484112166561791899297454203861950005043995560849238612001899585068045191165479244383056664514243490631590238261768300285045425423227069433992321713523675048936662168454130397999113955142610700523478298071574829827775704299983385712641133336928184794658589817877692581531893633864539314047794235674433502095379572113654780133146110762395900560744465825503565229992218015081872901653306700900971520371264030419850040939644666375545655948687608887367135038135121572045699833917562816176018021666167985795016058450026123048529878295858445783389506686558382655646640537126838646339451034928450613290402293210371753582985519099359502948737698831557735921997973455374912887759613640854762379615611331857263598251970129064927804220552127991925940792205154086497076391633511188990732862141958489791969205552584063040859515237495457765264572356180367746853266549190088437697557527442177346968517614834443975531156160568569377236227983151540938961515520648401469347593449785624658489592130979340209399204121386036055321766393837462447148199396047466101332281988014089586922090370249119827163937043214896860519864224092447892510759675184678768229277051894306036840453737592794421414802897356599804743334285857258018892096737425494085260435594620402851035127607756518003293915009707228818873082953004879714743677960589631690149538596494116194186771275371627688522816207498654065357646466742679806131104566921624651251877298167679512308643674316877837317165852514457296475685070001740443540749044377230510817957412864 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m2 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 2) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 2 7432396821137372795507118458686370352257145054663419835225829189407708681013021581647554599289943458477136923458274415340920027833607901721237399310487083971576356849096310170240235937556645691169918743080069534245331588411628538192073748311924937075639311809087428628082813046172267998162398485213800588468249433117680544149734602949081923456349577201910659894063344765442782904004426551426309643577807641561085933340198697037114595086683417316479897267619652944959435396212372855116405543094368923458794090695089937929366308799490722113020994912622253275194001624667703130372526636394048987373024344927798168061126936932283552747559965270915795185718091702571932641724747207748239043351761601547929682919310709594208900476654623548200730240613753470418517819080541711223271743409659378346710377646399378715816667906959500055100501781378219159253192799629725869551513795840377048329258539470087564464690428886713118045041915252957454410008656111792937518392692038532809253460297645436006110863246452739769858171211801463193012522773142772679861094233161538423414752869836979190511312638472474779889330128009969565629383349095491489142029793058366114965135044421531715590829508312157568518190790005963834005576177648412230409477523577599052129124268791648283718597279858769140238740391729812553466834763227424688954383784802114571707485880360641223091803030462719529486739846082362661225015298937074820125082666903157227091242515866862365669457761970925098744290768131103094675604889667678317145697443130313274044664923473971132391905404585836816867122899023916062112796386731986921881319040664737405783140129114264544488708005715626009524615396349751621005293031636148374509985056872443702669886949704785024264577090829669461603921357992364064547593865555265635135213854194447416674012691850466267379558962866371480142960483422076456062779730474860204272543277127064923698510389010715397740545561821666882193711388511390330931741741545555131666810531591611419524071787427885302376631558627028011598207602017429372928 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m11 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 11) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 11 536514557368218172108106177547794441124105971662525885491902981072941491077424143464258915545995303954427128726780034027773341033362400114007427264893165158358983872466739972241322051893403927645616042992458514062846907201592920927689602525959823149538036872368166933844185653736218857565676594411014686942395692645323123667400362082178210824767913518847726245359051342911403682098084534218717615576550661063082872852793743656151866356229717859831689843555468343875515326446810523777330087409766349189669701590875157825586768895180915894314432632908043765814389861490083287723662734029790542943937390079891929446149822105820600584295078951955140650113302210551743874661652174461914031855769978417947641807443683436509985892056365878506580181465764199853241119894838866166648962194635360332161279076095160413203559637983031920731038452264535100782353732167659337624408285889464835332736331950690185065867803279250723304532624198041880981630194426037990156095740717422319108203700193395267678942171336550729193721574065825948931572517635455885830344153403046018934452264481482620865696077922551017858747728157303678724669126112738819177265818043990126233517818755536372955759895794168604846435390686980887557960805057732257688052760766797314769570451930539204338515639636951615825311457534534954718345427710960296565725583166103717010936860649824856649180610004639740990539894151831601426736490562206853953798503252446350291260275760702464421371590180400023374790109198082623472896929001974268522552547045177489076637233819580679571919304369783993907395068571107314272436759863117060127153850682158697475380465245365053293435145400352398131706110357887219391954312309897549410577849434625747981319942602530399156742860822615424211100060340547454331158653033003492343042832068703303954708021598132513882570877524568438822256608959432252921285174148650946659211826818512150737896741738469548683715933992178081401522671229687734106309112227693322308194948920035521792062815101161700644232151913092552906619427148037480612184064 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m22 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 22) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 22 428016771508054473711201734796956685271251861588134217877906286216938547159199960099783037020870181513628651090199010322647399081303423844231889194036323977285145354359682296291971042808237979442026037630225748764284139800815753945639164541268332376687910173427760661778871568204894031638316509335496403039195956153372871876059189565466435295059819021792404664537744758658644679759618303323474501001177718714102110506740190526652101134757687536769990509173150235573712576058252307477786715214073916160757153032620978800751047622100673867936722909009142810245225256827005986813100334180803430533829932427331920291000286713224603142590415169568464089690112005083125121447398939240277308638316009336646353859801345879466798334379184360684359267533834575600599961850329604876241643573301052543869711971452854289228666785132364119007349367621241248757619373282189009566097888457416889021653065261118426643677968215912657324164474754275078295631157438024358675478307193765755545330191365373924067462820610222142384913707702339417323757955469998258165366138038040856410773732912094443487350183146467252190691190979792558911400886933603225515818054686183587758525282997089843075991170894641597086173559956883881430007219958212652315050516715062357168740757818872349365897694067612900732540008961879907251026359685043794617723615648322794930996196309472484558408514701509769672567053453717665980560674106635843766156130485587559421787911763016184886880844979501735261279112062252009145794929536607188256336324292842088293507786296354592265060660446790008956642672822987827456820385027393514483082197064603067880422679178470831517891209515624987003830463728353522508056861315296087291932548054426756196164497017692242870075979730789870821703628738722296234028699561378987593531726398512673513828586875649666661569181602432000573488521524214573061409322557387533590873936843170064513226315934489121012917436448221374787768235149890962521789497195613740682003577569444878311075772042499517807109883289995046622655559654903975459700736 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m23 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 23) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 23 503417783474937296009379671233152422002377133030457854196806634669881678491814638057215647584103926958999078963898657856443137987752386178212632642202979734933028644488833269665639421795303066273534481966824298941418812002817344683080658989746354815983266094228975625011768896856865180905593200710288215663941290911389952224432413218674203734280420551833060501532677440229668699757351046950686095734066544329065105622528749623031682435361359311221987437113487500191432415229536206199833317044651690173032109996445162921927840622771074215399522610260094936389114146292539202171638945688424586489947478272347128421868004063220234807696427086796633805891007668749270971759004088546877410992163301804051264088449782590940255634276482702543201005265618577448859801319512886493358743492119426078602172047881860259632511834856183627639799408825178998608704820552490541918867858483785460649744800166773712329206032473273666900344854146499815209035008933236741104397175053696546749462629871463679410655774286536512423314059023497698547287583726883314082060170798629525341857478919669943344240472335020246707907019980511191129209657171303217768439258107230361108584256766561924210903035844646277770668939616258644507009960638942994531417870675263616693961877947723683261007482710889532992223381973066562732855481911634999294203424812819816492563330922400681990345008123823938043229415568175890924451332329552081302650832252043192840170363167194226119247053037945881645342469057440736614358424649782048818614748934326123112882170059694117866099164382881612008467799812140330162419704700109615299579997899967839581657841630457821469928187796779803300308855493621042359849303558043772860516549430496779089610019764724683357032274982087793375184313573682150386168928371077432209405816469507157990298113123694181885248602736269109857903845910603644464529228390524197067688695200288492818914542969473738409631066985803690955690066528942481655594759616407033065140531051718226099149005302721035819896773360374816093469071569105686494412801 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m30 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 30) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 30 70778879732791731091667835848856892060406538086634868664523692035647255441724982955506097197553262566382471217182753913616814930719156399323976667265978679289652062073658201988858250268313994890513716386603307255739857812448207174060879330078923582801113103736192274122978973371857349552786349240372772174714541681369969581709692711861089115240517437904716249773502754159558296897686819689134856813759900166023732585320099535260217684667796810130491076504798044079851859860893999644364051506165038738905934475934828290026751187510420861222074952225951214356311959142531595720660126183696354435468815900652500094932097815119410780762525860253606887471905888263265795885345922395956147033566993663783331455158295036002068521087497498127067829892953541912912695096982302140833295721396341555475432009830838223803221498788566536178916947696460819558908732910936559347596345701541088625969393661586509078356096220459809057615061678776882965498683890358674440069631483811336518646634339886342428315063713304205494640746787040513202180457324143538327952781135182440270838906880731880721220947939618585258171943291737843523329402860629821898771743518975439351156488533074942000238301206250603183632073673230989311784273765458465462768503691006269434918771664495572154658929165069576205281592646391247577289835987944827780602461467673993634882408532923643090624411354590537318011884566054097995285268867468257569814777247689008917607434581841996865322015444164414618108727346665714726202627319398844127133426002266571420127893594054922247698165144969630408000765750847552685918193924192194981900962884553959418812835048592575903612420977321548858333955215735632243190001703185129359850002314692188915544377482343991308583536442866771583388989329225705502392385260218656442644262331307600765809775115049405398905481996896257705473239266337435768090282246611014066126764012100051286947902272897972756571518584401476151495351207358788933239885361834542946276908167843326168301047897037764162902931870246144287842152697162679582721 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m31 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 31) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 31 777015006119971804167433073840792543269829375555298712565063647674358135682212955124615613332913719603575829680897083413247769669734174907324883798639041161918574481265794207142883261045228742632351831302304463249383935551539917134326594133681450244859875293609766258663770414034546469109956361761575175438160650982634540443956915548470544609694115565615228190284799468126471708857668700698007572504420285416829753761522379752290411004950472325884638402603331507537206168306141942924641692569035141977918685377601177082847110969154181118301659758551196375632476936172538747079343166623739486467913668521377334051508121850060658185001425859416597611720210780115056930960742790907574640127216888343726064848703255561757465470272367730223478520626088530887255474201703247757362616426344164754573777815288876514493132328623165927288527424669634879155672753215218856135640499498842906900544384163079132583599159180127463945450027274462218752508089427144597034147854883020640834421839326892808515842343094660721115315194748201071812550347055609625503232248279449063981976903218198343106447437068805063716737115983316849650605509331472508870674214858504917758927170749783109311443814916069562608527204512499108409958832022043075683072818728130289130775699976902526009189304005238463134911972702598679852959013199648401282340515217458485770791282141877318825340136252312308915240754854725133468030003431215006418457550599273377404636175943176086526101821450078026012012391081723118689544208618187703610430780670594726690271573634350560502331294198372790821363971986285366198827512895562026470520248593143592914119384582343798638458884918579318396661429370323992340204448654388634101809915793603670191016803090785691607435378707300945910203972011061348112376117390891744315155356427706139523971496015721408448600630358775113072203796433932535693097366311559598218438330604478115831132314550857835422646256190516664737865453535554108970743360092532480284015111078415064481413106725705971305556477596171141739066451690884079752019969 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m47 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 47) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 47 1220781774676956594735908220990210361918770835371931774367474804437691014740274107556910074279461121573407457679812510645889223052758604205224817330736433146521114177662991517824534373324819808021778703844298395786106111228331176625783213287161643558753122903930809824892305861003890367499044389049536115006822215935410397095016566304195355470647044928471097126520915004554246005354589243161302654455732218401680575315944092419992643069825733538143890623606295272732910399627301488226245401942938363716616146461372822821266661089347174246672492569408131930619406836111323764441747804945673752087968880074178749855116953098499846039215155205474186319532099208997412869219371119185271410505755989852424832945222919771373838106179402330325121281262437276084330041274774075354205165627083406717259793120706549087947638181475890315661673655182895421799683883492317151660215924425876623581901499201816867894927337452157446526168537380625062552164691943385069100827254013568573267651313134711115172807601770084219017614901789329077698460117671832793729932290804546565959248180210123714351744363381392526796003598773843548570929118790245025108028730610437763971516518100266949022337938951816326070221154535197874450222477639926054312909113573638851654319713385776760272041639928020869563878929258926888436398865543716021710984441298707920746116579811464445307354615109068970342136901008672264487964935518346625317573678716443646805401229974898106460359166884594402454737821673736834231197554780036501842929394166902956270257119654409745697743489319720075846867674027640228937750622481005536957001990315784363802206108941314571778137589422795952422973724895098081602721257974557442853457692066045030149231983086898112247400583303507602695535492508985915768862595761921856708673079504319577715992248127327977220855856633163894160294134610148341002226498441641092804827577876760648447491936916048563187460998633420494582771582390897551570754603750676199528013099540244450233676575968963070621926719104333712403639824628255070504599553 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m55 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 55) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 55 40842700443727609045093024202637833060120042431611417859493723786149886010465775476707503688609024552717558454184297471019208476743514728257817341019538720411115893844439437760370236339499267575726305987969939648057911004381878399963926174785714410521266642571499836910748888111724007121353145489694131717136791385818071202790952065247914541988479293380633802452393495814860399473395384621972547333229099692988242828147697848641367131097657855429371736221418122007588616430767937099776832680977380846917530006326510331224713740209718857638425931138491340134468484429838999870514017352082058892775209737021536360204116172286337578759673517640397595020594587807175437946453328399410379815135373521275315880945394449516650057477356155167157804967801417568603623104921890501879812928983930845647465717622872704980941258359063141614149931425466519346650614183507671484907561794966209144437093034079608238302727726760294703449735617776621115037522666307591815232848125090938287930212942252837232004993460211277647546852484870009377822284882775734398808496396509197188827241369786880906427913084674020357276179665515137475171472370316793950414670119057214791672760918179857784416551681685232318305159158249541189128326630742084389790658901029044272769467766385941288129497626306884141057017344887477550867474223822446727241047641409320520702161495388821585989902314665147725858084672898299093135278161250318619808028069915545776910726027643950173656904372706128157551378463967280404051196544698720259346054869969273728842633181618794332072533212515225929954619334064026053471758955183720884661971795461927870941997316183403540654933298367934949557315848554725039833226811889601725649984953491383056341684118341828243246398076549484033365442944880591397273064260581052998985861638986007547618527234276104775442726832413254466097448759857780270228195556713108765524186677245589190194787419727320884672389901708207911070731859451682571923530174483120129925497200560242059380241528898271952102604078498321833663029072929642323689473 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m71 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 71) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 71 193647116680635474963162270442299211820726080173519855289437619161061052376885942272988170004222342915196017958783422901693121110105001094455189096282230864550087839214460148386711709495432796263874129569787152936955320946073321219362224376680537067615382724245622216155767570494211432400641386417100834269693291141280963137643952150323435696452549295870452444102127157093005262854189234233258343728436244191585737391512548410736324087914494072362333229266664205281496122894222497768442644301857939792965701348226958616090643662716410368172509943037738393553778401708279680177625203427026247519481073685028685968049702544613752239027852055970242655740257606014613860141750901370736902666870849800618467103151536342170006298233450492340698269404450009842417228040526456456256504312306833816264027224406928457176506633052672023312000689829364893247625196815263237649946747226411672229334658997637247028163869162755432562325098868224351217753540806375749673009353318441008411792702791711451149464362699247683355655605655063710016367005965236216861304120605873252155443117990673759243968324837321395725284242585339311241453897905352689315722665530209558732667041544219748372560200414518887027075924942686093549860820341896050215103814493621920803450506906142041706154177217238350769354381270893111075211391041961548152332253618902969114174583733199886625446537528521352980104369079390649870017689855306437204833876624374813512024756617520994560757760085864154749874000389512352080673336712804928826114270211336420560723184280448852842280237816752625280673936488633693034659293973986843951170027428767562011658571555380188227750273973931811157169614064529450440226151238771618971203000467123877386069093799172920672126425940151781071634371974659016156373705690734152514690160359406689402754825606996479948384633240044836092305372731675628115864703588622372952221034946459169649082392539934867302309433692417723534200264984743896493570138051179786475609599425154403798499731977449169875346854078905640982230824339458427789295617 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m105 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 105) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 105 588052848699562467377171360121047240954650573842593686454169988876356721977483508257975449896435293003659463351421720217926399522927222532826739919544414565488655038480874961471155124942634570650190374833045330242710673333945273613663857669019621103088139544489396682764401652909286716757088979575628461433084306332098393122227499832653599656977300184617782517839812110875824047992648610677418159904711624891915785231857962437141087353491741868329294883472459319264497996042417151753710867551922991799508241855197970866144862043682604824667025222409541615229838422631287152596526499847297878514749509807203771210590244115680292918638892419926304344877545724710645322930694651555298646241520887908842928622903281509843515394862762626737434770344654596823889540007361613776937214073027110930380816414864342201802288001990038721333320006619003714608649078502526014309207319121135212675806440804091924552244730957866119647942190490073567041044953318111609668208421105572730638710515402020639199550447773533617212358508242522521638256848766404903146112754047492696031975696687495392328506881556617330906148627752046925965233655635183877973682290707873269164228088186512460004726090131853066327520944549085411142926677782592002233528123222276369101110827843518268999093872292920670677230660949765298042306673532933056984958248180259790715442918466483086620098382236304587608096242214760317611288802775055948520954849431762717235881476963865083155166619993202001963429132694898490156310753671602270288534943056184427788903193202119544883013326931749703326459742284837459507448961357195577548434012923961846732665701014778215835122184151734583749262144749644864680575075493620886596727057001240581075965659518709284592299986004761403554213684396760177735614820754633146630897301972897386039984950199280816105852902448105646550137978606946474809355682344721779043345018632898952991683019201165838038942082299522340615101685240935755996480878362354734532114143786997957638388235032515846228316826214048116814577456827782642698240002 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m115 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 115) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 115 72924601986820164846578276747984325815042399291424866619265754060975562400979180591816884673699088363744987872031387830854905053888403675161807278203960486437051503742304975650685197967775581070306826507182812535558478544007542519068016419310793234902945361474678012512653805269963409499633213433400728300708658201412383230139001742497074437605471741654434309457974333297245212956839522755147365651313789987241394165089513958865604763225997698565535605880587579359944131214259873444953693728163499440060570467655199431598445349708987746282175098348530356551564875835892392880859346261861854382688198403414911973952735320619465105982221847382960002867797237496828692536221252275762074776130347540291624164604115907011000710616841356023030306579708662721593351450574888303394340123016601763851173875815957571184702213784681497110408146334274927142962849014791715286628175222149835862354715769678557500438522631633096732212502579571690717631763356955109368588077276543022659959902760967477191588430605869817972281805660632953160856411789286339273474629571342380492374586871507632359937578224781622897296743375478614846705966045147691198466332281381636013498076862357278916376633640611650994991467933721393753358660168966881375169531009981926639639677165287740439095445295844582579244374327339205796115497715534332677227291314586146791299785296301154158590746980814375656029213915679093406544453981280292497760987884771249258029289681552596251814335971757507110605762191798432014906373964548823172687531151305514629716777713963065600000538724311744653731405226070570810856893566121790350859176648960725910640581040885691857397810806863600829775127462204631853185600565076687859608631601780485500079042755001958214747488540937160148098694659411698716865191737281947923150077674082515074113457409020369784654311197757362239437147730858067467761984194845693771046257580561147907638283122671334574083759335249228399373541993310228399580264044746466178058945392008057712682119843166755352483419120951122188380884783685502786519041 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m119 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 119) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 119 1414913736118590924963841942002504484072471478436254889515874390211933750544165708821119962533711852459813304591627969099477030131753495438303190970780116440196063534621468242344607770599657857647250467094111080025170866352808630706920223989565151908386033140216521918555755825465017134525809750347269953015081460135400444774295358761490810414043518500889899113554519467048675009241137919612529497731155470375936495939050068000103200388142910241606893184650034715146827651440608968029029824809049911725301897249485141813138443951705169538878368397980149732890762157122899810391104925013853905319834808658731704521945367487637588565277473831431009216447490447927562236455143337410795194837176026295475246551875565396799311510396914957987611203896099341444027073323707348490636612361226736092023364967647178383287612608340935040160904762023422729679353080232834700555778650261784558208060616001379864488954742846918716307881352745413748615284192968879057944032789345807275908973717071971712144103804253928987535041492001249439107319221399201682386800383295309581189364002840170810135680264553989445201083229047346376361987856606015531015310568745645862324523449003330427254171237103642609593670272971597238046126453242423069921945224021807523840539023251683623420548146323298396276720393180452341291539668699716882938299414311709659447230726363189274395801281524034228734677710033134630692959723960519397991457964262145877108052515827453582315825513674317898198616428794345737523960802243055542349632051222550195566136875206935541096146737092004927933367491794550317728552876228872352470478709369175653379852073133419548546211078899717162333867468553823668164179627951221820711389094363270279687814334474018751073916323343423414733222670408991825747640206955521142756822356189959114456608523111266950666211519078385933464606337395075674497397639025479021355887733614244596259687159216233422727522694356822411385083852887296061126801734948500794042954236704617721666563131040451051065781848403097356036610066172788342146957313 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m253 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 253) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 253 2246995716016679260586882178946156107694205073546194329143628129199484037116326532166157449342519996164452922599213464230040997192314820340575106288170304482778848433777991036798909464888436935218593339865198420292221683953405798141171280457646127789468313062426923188290569654116720060957013764959392294015926031253383440038282078064076491496087248095565932869386947131724706171623726781199332989627620829301809402040970620006265042855302508741172222051537420063619622720667313308071621397066439073540450475059291531277795032471067869331075759811853279738491608956600708107788911740542742114661378873446464263744499930271357996417860487669706336721174171611700413728983015569039052679199334382689573020448835188220023026251818628853169984103458738879571301712175943780545757986701309849871149017612315108004114121615570931470054338715193261886346224399152829471614713077881710731884470655679783447373744095570956390552277912585874450360780808958941089447272244262053258378750093871696884554864126473573071119170647784030180059304477708051514104316731957717282523722120267861897757327756002623714332383036210935916302184234414736945579266887014755620894936218382309942564179291420854257778454368040233843701307623212691914376568652366500722513004064055112884296647942490812446071741968348120109606217766500233739893065402192075915320615170996348040163024362230869728733483434418818732090510092441333984975750582321639307645731185130747106202211526243059372807575554731105018760031886464625775008081415957181456504315119720019646042745039123867013862361572415961814449981343351497106109480893208010466044362323489079776378062261724754987365665520193497534597511677669078590005744865939479930929874884712390345341809837873028158606031143138080179074955634887251762350427432031507033733972894039160614349103261741304592806801213179142498371782163900520075244949559595503595920538505489179661591414343612522564762845042356056259384187461910141131204956577061718067323868758040582651612845097315382762413809485337176550026772481 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m330 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 330) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 330 131995434031864037857089011302949204724584816653465998247786353650192927080839136576343023060840510712250528090657440117570526778413252445483661429692042704021250943610984405227526757158204926510756435688676591546802856208358893648819671334277675508997891349660595519674604368459371139220532061450637458724464169892859046168914235501062026390134393182523605449604234793714843359179903865036559045872646724073350750266180132048621607555304605207129721691046798968911978640705459942937583290072728566497695101490035704410592644650662669633442811530525778794123733611223628667586798635770606980088447813937480231264211846515997344324383173960417120782926979857249735594644136613743670365101080754388705025512237729682114614671427917280134864759312110370492914027683793715345686408265695192730993821275549436781576829722728006992045104418890531005637344551408080198644474373684747378260876397601817139478131344125542871265875328729358399983555285819967449037827218514684825550011444729835684262182725472363088323188914549195501025120149897095560527230815889544350215142192931322569603187315124180030514159294865596487327910032325149456012102985777228772800875019955627501317609228600707418421667747138884933933360855667177682935276370145042088558536966977550256668044392999030069538933408704003335726544725432422004407526514979382991654960630580440579352944738639348210301738360392344947133270000429826306191120483646539547416606713778143087748954493835954584258379107768560860083251520687937152853369715225455327959231814185294326529893841187439648685196106734123065173974124813514145097914616613006562631817279869156025233572983727416236118376763366564638105577569960555104000321738131326328140534271500728602491063143096163724745739183882623819210751136463524448789934751286740170895582903158659522784403984966769433861339250524816676649549754130064623777622079822667374408898398955936871185332253286619314999199830732653208813248131022201889619329204311297664104699494193328717345737812614335856762732905902432269410041857 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m383 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 383) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 383 133597580247328979947618986113874611961401910655065297187026296544051235051601024631726139125381231969394592612534279732266528945049315010252403996423102434673525383160544029714760664119425645536886520801024636339801925592516173589391891456445958024513312473868750568560189387173160703551161338276305261798276265019972364983724677978227785854941118303887872609803644339970806077716379207663281550662437367701720987631504722370880124952273143459771191594798903121714602838582885176547672522160637620718819051349968385500775508569789694037881126854323869834191399165779528742894947224684802118118618619346212484927903492826675028431029952490795023019033007089312153882092370390720107474495350584364201334648439304650115428324690782977327419397592075222935800856980248147872307568414465453080494023866246092845818946548936152580547374435031688064505935812325820294773629421757434163699077624849100273405421196108865770244513997367925698497276202244455056649655893756830097316037705493395853516334946445277857453658607761736432428934844400051002005549390953508153461850254925477758445704652934580024054894159859130579459703532874704784071161298992421163199415095872364763900904402823604015209538410318066062739679157469232079327065258456349003472422570094752457391394287610064702342231443429753251408206310048819911809732295722705806295111516851458903682128105753247618286866844640556790397884730633087826393332589010765686591898677095618485229921800297687997877329420884983766950502758451361472688018162484427579105778283794339428221653410784509909028248080293634475350653161717182140399744620813965020653541318098634197139913043895441353996763392322740103410970357338784991989316647600166953678011082552199347957955640808041485328984705343446294343169521453090654036251503922916537446375200625214256459726075790366182348648077264977008583084551296283909403368239087674542180862961579863064333694411891692418258315296507566632144069880164043290019549934790916624656297883322343868442251903205716600225317610011108579761356801 (by decide +kernel) hp h3 h509

set_option maxHeartbeats 800000 in
private lemma t2_m385 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h509 : p ≤ 509) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * 385) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) :=
  table2_seed_check 385 1620298939107994133433067779451791594380193283681484706591991241848732624376936696683618197317621090246004474990436959177175062628195162472192177422239225380028759772493936274532494012203202719091074820256684575569206759534450571818526390307074153744895911543717434167384788893085218700706934668571944022928123657234645282432852535132580103281726218550624490388483363105016129212056937195867892101378463368299946783492697442848835863863750009638707237273198774568532382779517487428866331704374164247775810478346086205781726252990162939083933544124765413860902139013337011412125550198408280737110344145210412838840177251233953402111420992951822829714579067459676090470010255950772212429914542246468604234356969563519600223175651102318585219918236419644586126723815250190179245702927790897150541088355947649724099772458753143107476177189427253394685141635674306183731679029594654569247727947269031458292555651000454962059930469031957718615640324494749794032310798232259570491481252905258690492101704730488068551575234207062130800432765647875186233878920311569254638946713608418351501122256889140145086602701730283785827468073651682596800530409859134110309988938920837384047149020709971530104520773409775886438938522154940150439326222251045683900798951533191530547838764000506293063121385838020055280127950733027092341037376986998315011307986395512419884988046512171150604680080780648709320977989281160874927066298387922161688217525363546670209045746185513245073445359403027769765968062472403597792860529021024516452978762139690647696932882401183701859622131560269196765473878271266834346712857943755058921993195531044838870524000859085735328729370601915966137258153328302028427211300563142289483116813090718029397771766584254149500267973720630622815633734425448031223756027393689908775134493734042603310427310801961807177731436504284691517091299573387593074044201917829895377059510571365067108023960471121502091455067407400073886848961845574667298874572670069761676668489478930131082588477206768196541707618919702365987307521 (by decide +kernel) hp h3 h509

private lemma seed_rep {m : ℕ} (hm : m ∈ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ x y z w : ℕ, Represents m (x, y, z, w) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, 0, 1, rep_of_eq (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨0, 1, 0, 1, rep_of_eq (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨0, 1, 3, 1, rep_of_eq (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨0, 3, 2, 3, rep_of_eq (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2, 3, 3, 1, rep_of_eq (t := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1, 3, 2, 4, rep_of_eq (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3, 3, 2, 3, rep_of_eq (t := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨3, 5, 2, 3, rep_of_eq (t := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1, 7, 2, 1, rep_of_eq (t := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1, 5, 3, 6, rep_of_eq (t := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1, 6, 2, 8, rep_of_eq (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1, 8, 7, 1, rep_of_eq (t := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1, 6, 1, 9, rep_of_eq (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2, 8, 11, 8, rep_of_eq (t := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4, 13, 8, 9, rep_of_eq (t := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨9, 14, 5, 9, rep_of_eq (t := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨4, 12, 0, 15, rep_of_eq (t := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma four_mul_singleton_two {m : ℕ} (hm : m ∈ ({1, 11, 31, 47, 55, 71, 105, 115, 119, 253, 383, 385} : Finset ℕ)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents (4 * m) v₁ ∧ Represents (4 * m) v₂ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 0, 0, 2), (1, 1, 1, 1), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 0) (y := 0) (z := 0) (w := 1) (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 1) (y := 1) (z := 1) (w := 1) (t := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(0, 2, 6, 2), (3, 3, 5, 1), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 0) (y := 1) (z := 3) (w := 1) (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 3) (y := 3) (z := 5) (w := 1) (t := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(6, 6, 4, 6), (1, 1, 11, 1), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 3) (y := 3) (z := 2) (w := 3) (t := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 1) (y := 1) (z := 11) (w := 1) (t := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(6, 10, 4, 6), (1, 9, 9, 5), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 3) (y := 5) (z := 2) (w := 3) (t := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 1) (y := 9) (z := 9) (w := 5) (t := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(2, 14, 4, 2), (1, 13, 1, 7), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 1) (y := 7) (z := 2) (w := 1) (t := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 1) (y := 13) (z := 1) (w := 7) (t := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(2, 10, 6, 12), (1, 9, 11, 9), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 1) (y := 5) (z := 3) (w := 6) (t := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 1) (y := 9) (z := 11) (w := 9) (t := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(2, 12, 4, 16), (3, 19, 5, 5), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 1) (y := 6) (z := 2) (w := 8) (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 3) (y := 19) (z := 5) (w := 5) (t := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(2, 16, 14, 2), (1, 17, 1, 13), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 1) (y := 8) (z := 7) (w := 1) (t := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 1) (y := 17) (z := 1) (w := 13) (t := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(2, 12, 2, 18), (1, 5, 21, 3), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 1) (y := 6) (z := 1) (w := 9) (t := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 1) (y := 5) (z := 21) (w := 3) (t := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(4, 16, 22, 16), (5, 5, 31, 1), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 2) (y := 8) (z := 11) (w := 8) (t := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 5) (y := 5) (z := 31) (w := 1) (t := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(18, 28, 10, 18), (27, 27, 5, 7), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 9) (y := 14) (z := 5) (w := 9) (t := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 27) (y := 27) (z := 5) (w := 7) (t := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨(8, 24, 0, 30), (7, 19, 31, 13), by decide,
      rep_dilate (s := 2) (by norm_num) (rep_of_eq (x := 4) (y := 12) (z := 0) (w := 15) (t := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      rep_of_eq (x := 7) (y := 19) (z := 31) (w := 13) (t := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Two distinct representations for residual odd squarefree m > 8191 outside the
    Gaussian, composite Z[sqrt(-2)], multi-prime Z[sqrt(-3)], 3*Gaussian, and cross-family cases. -/
def H1 : Prop :=
  ∀ m : ℕ, 8191 < m → Squarefree m → m % 2 = 1 →
    ¬ (∀ r : ℕ, r.Prime → r ∣ m → r % 4 = 1) →
    ¬ (¬ m.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m → r % 8 = 1 ∨ r % 8 = 3) →
    ¬ ((∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) ∧
        ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ p ∣ m ∧ m ≠ p ∧ m ≠ 3 * p) →
    ¬ (3 ∣ m ∧ ¬ (m / 3).Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m / 3 → r % 4 = 1) →
    ¬ (m.Prime ∧ m % 24 = 19) →
    ¬ (3 ∣ m ∧ (m / 3).Prime ∧ (m / 3) % 12 = 1) →
    ∃ x₁ y₁ z₁ w₁ t₁ x₂ y₂ z₂ w₂ t₂ : ℕ,
      0 < w₁ ∧ x₁ ≤ y₁ ∧ m = x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 + w₁ ^ 2 ∧
      2 * x₁ * y₁ + y₁ * z₁ = t₁ ^ 2 + z₁ * w₁ + w₁ * x₁ ∧
      0 < w₂ ∧ x₂ ≤ y₂ ∧ m = x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 + w₂ ^ 2 ∧
      2 * x₂ * y₂ + y₂ * z₂ = t₂ ^ 2 + z₂ * w₂ + w₂ * x₂ ∧
      (x₁, y₁, z₁, w₁) ≠ (x₂, y₂, z₂, w₂)

/-- Two distinct representations for residual even squarefree m > 8191 (m ≡ 2 mod 4) outside
    the Gaussian, composite Z[sqrt(-2)], and 6*Gaussian cases. -/
def H2 : Prop :=
  ∀ m : ℕ, 8191 < m → Squarefree m → m % 4 = 2 →
    ¬ (∀ r : ℕ, r.Prime → r ∣ m → r = 2 ∨ r % 4 = 1) →
    ¬ (¬ (m / 2).Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m / 2 → r % 8 = 1 ∨ r % 8 = 3) →
    ¬ (6 ∣ m ∧ ¬ (m / 6).Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m / 6 → r % 4 = 1) →
    ∃ x₁ y₁ z₁ w₁ t₁ x₂ y₂ z₂ w₂ t₂ : ℕ,
      0 < w₁ ∧ x₁ ≤ y₁ ∧ m = x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 + w₁ ^ 2 ∧
      2 * x₁ * y₁ + y₁ * z₁ = t₁ ^ 2 + z₁ * w₁ + w₁ * x₁ ∧
      0 < w₂ ∧ x₂ ≤ y₂ ∧ m = x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 + w₂ ^ 2 ∧
      2 * x₂ * y₂ + y₂ * z₂ = t₂ ^ 2 + z₂ * w₂ + w₂ * x₂ ∧
      (x₁, y₁, z₁, w₁) ≠ (x₂, y₂, z₂, w₂)

/-- One primitive representation of p^2 * m for primes p > 509 and listed seeds not already
    covered by the algebraic prime-square and composition lifts. -/
def H3 : Prop :=
  ∀ p m : ℕ, p.Prime → 509 < p →
    ((m = 1 ∧ p % 24 = 23) ∨
     (m = 2 ∧ p % 8 = 7) ∨
     ((m = 11 ∨ m = 22) ∧ (p % 8 = 5 ∨ p % 8 = 7)) ∨
     (m = 30 ∧ p % 4 = 3) ∨
     (m = 31 ∧ p % 3 = 2) ∨
     m ∈ ({23, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) →
    ∃ x y z w t : ℕ, 0 < w ∧ x ≤ y ∧
      p ^ 2 * m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      2 * x * y + y * z = t ^ 2 + z * w + w * x ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w)

/-- Convert a pair of distinct pure-`ℕ` witnesses into two distinct representations. -/
lemma tup_pair_to_reps {m x₁ y₁ z₁ w₁ t₁ x₂ y₂ z₂ w₂ t₂ : ℕ}
    (h : 0 < w₁ ∧ x₁ ≤ y₁ ∧ m = x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 + w₁ ^ 2 ∧
         2 * x₁ * y₁ + y₁ * z₁ = t₁ ^ 2 + z₁ * w₁ + w₁ * x₁ ∧
         0 < w₂ ∧ x₂ ≤ y₂ ∧ m = x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 + w₂ ^ 2 ∧
         2 * x₂ * y₂ + y₂ * z₂ = t₂ ^ 2 + z₂ * w₂ + w₂ * x₂ ∧
         (x₁, y₁, z₁, w₁) ≠ (x₂, y₂, z₂, w₂)) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
  obtain ⟨hw1, hxy1, hn1, hq1, hw2, hxy2, hn2, hq2, hne⟩ := h
  exact ⟨_, _, hne, rep_of_eq hw1 hxy1 hn1 hq1, rep_of_eq hw2 hxy2 hn2 hq2⟩

lemma split_two_pow_odd {s : ℕ} (hs : 0 < s) :
    ∃ k u : ℕ, Odd u ∧ s = 2 ^ k * u := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases he : 2 ∣ s
    · obtain ⟨t, rfl⟩ := he
      have ht_pos : 0 < t := by omega
      obtain ⟨k, u, hu, htu⟩ := ih t (by omega) ht_pos
      exact ⟨k + 1, u, hu, by rw [htu]; ring⟩
    · exact ⟨0, s, Nat.not_even_iff_odd.mp (by intro ⟨t, ht⟩; apply he; exact ⟨t, by omega⟩), by simp⟩

lemma prim_lift_to_two {s m p : ℕ} (hs : 0 < s) (_hp : p.Prime) (hps : p ∣ s)
    (hseed : ∃ x₀ y₀ z₀ w₀ : ℕ, Represents m (x₀, y₀, z₀, w₀))
    (hprim : ∃ x y z w : ℕ, Represents (p ^ 2 * m) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w)) :
    (∃ v, Represents (s ^ 2 * m) v) ∧ ¬ ∃! v, Represents (s ^ 2 * m) v := by
  obtain ⟨x₀, y₀, z₀, w₀, hm0⟩ := hseed
  obtain ⟨x, y, z, w, hpm, hnp⟩ := hprim
  obtain ⟨t, rfl⟩ := hps
  have ht_pos : 0 < t := Nat.pos_of_ne_zero (by intro h; simp [h] at hs)
  have h1 : Represents ((p * t) ^ 2 * m) ((p * t) * x₀, (p * t) * y₀, (p * t) * z₀, (p * t) * w₀) :=
    rep_dilate hs hm0
  have h2 : Represents ((p * t) ^ 2 * m) (t * x, t * y, t * z, t * w) := by
    have heq_n : (p * t) ^ 2 * m = t ^ 2 * (p ^ 2 * m) := by ring
    rw [heq_n]
    exact rep_dilate ht_pos hpm
  refine ⟨⟨_, h1⟩, ?_⟩
  intro hu
  have heq := hu.unique h1 h2
  have hx_eq : t * (p * x₀) = t * x := by have := congrArg Prod.fst heq; linarith
  have hy_eq : t * (p * y₀) = t * y := by have := congrArg (fun v => v.2.1) heq; linarith
  have hz_eq : t * (p * z₀) = t * z := by have := congrArg (fun v => v.2.2.1) heq; linarith
  have hw_eq : t * (p * w₀) = t * w := by have := congrArg (fun v => v.2.2.2) heq; linarith
  exact hnp ⟨⟨x₀, (Nat.eq_of_mul_eq_mul_left ht_pos hx_eq).symm⟩,
             ⟨y₀, (Nat.eq_of_mul_eq_mul_left ht_pos hy_eq).symm⟩,
             ⟨z₀, (Nat.eq_of_mul_eq_mul_left ht_pos hz_eq).symm⟩,
             ⟨w₀, (Nat.eq_of_mul_eq_mul_left ht_pos hw_eq).symm⟩⟩

lemma seed_prim_lift (h₃ : H3) {p m : ℕ} (hp : p.Prime) (hp_odd : 3 ≤ p)
    (hm : m ∈ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)) :
    ∃ x y z w : ℕ, Represents (p ^ 2 * m) (x, y, z, w) ∧
      ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w) := by
  by_cases hle : p ≤ 509
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t2_m1 hp hp_odd hle
    · exact t2_m2 hp hp_odd hle
    · exact t2_m11 hp hp_odd hle
    · exact t2_m22 hp hp_odd hle
    · exact t2_m23 hp hp_odd hle
    · exact t2_m30 hp hp_odd hle
    · exact t2_m31 hp hp_odd hle
    · exact t2_m47 hp hp_odd hle
    · exact t2_m55 hp hp_odd hle
    · exact t2_m71 hp hp_odd hle
    · exact t2_m105 hp hp_odd hle
    · exact t2_m115 hp hp_odd hle
    · exact t2_m119 hp hp_odd hle
    · exact t2_m253 hp hp_odd hle
    · exact t2_m330 hp hp_odd hle
    · exact t2_m383 hp hp_odd hle
    · exact t2_m385 hp hp_odd hle
  · have h509 : 509 < p := by omega
    have hp_mod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h3nd : p % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    by_cases hm1 : m = 1
    · subst hm1
      by_cases h23 : p % 24 = 23
      · obtain ⟨x, y, z, w, t, hw, hxy, hn, hq, hnp⟩ := h₃ p 1 hp h509 (Or.inl ⟨rfl, h23⟩)
        exact ⟨x, y, z, w, rep_of_eq hw hxy hn hq, hnp⟩
      · exact prim_lift_1 hp h23 hp_odd
    by_cases hm2 : m = 2
    · subst hm2
      by_cases h7 : p % 8 = 7
      · obtain ⟨x, y, z, w, t, hw, hxy, hn, hq, hnp⟩ := h₃ p 2 hp h509 (Or.inr (Or.inl ⟨rfl, h7⟩))
        exact ⟨x, y, z, w, rep_of_eq hw hxy hn hq, hnp⟩
      · exact prim_lift_2 hp h7 hp_odd
    by_cases hm11 : m = 11
    · subst hm11
      by_cases h8 : p % 8 = 1 ∨ p % 8 = 3
      · exact prim_lift_F2_seed (a₀ := 3) (b₀ := 1) hp h8 (by norm_num) (by norm_num) (by norm_num)
          (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
      · have h8' : p % 8 = 5 ∨ p % 8 = 7 := by omega
        obtain ⟨x, y, z, w, t, hw, hxy, hn, hq, hnp⟩ := h₃ p 11 hp h509 (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, h8'⟩)))
        exact ⟨x, y, z, w, rep_of_eq hw hxy hn hq, hnp⟩
    by_cases hm22 : m = 22
    · subst hm22
      by_cases h8 : p % 8 = 1 ∨ p % 8 = 3
      · exact prim_lift_F2_seed (a₀ := 2) (b₀ := 3) hp h8 (by norm_num) (by norm_num) (by norm_num)
          (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
      · have h8' : p % 8 = 5 ∨ p % 8 = 7 := by omega
        obtain ⟨x, y, z, w, t, hw, hxy, hn, hq, hnp⟩ := h₃ p 22 hp h509 (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, h8'⟩)))
        exact ⟨x, y, z, w, rep_of_eq hw hxy hn hq, hnp⟩
    by_cases hm30 : m = 30
    · subst hm30
      by_cases h4 : p % 4 = 1
      · exact prim_lift_30 hp h4 (by omega)
      · have h4' : p % 4 = 3 := by omega
        obtain ⟨x, y, z, w, t, hw, hxy, hn, hq, hnp⟩ := h₃ p 30 hp h509 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4'⟩))))
        exact ⟨x, y, z, w, rep_of_eq hw hxy hn hq, hnp⟩
    by_cases hm31 : m = 31
    · subst hm31
      by_cases h3 : p % 3 = 1
      · exact prim_lift_31 hp h3 (by omega)
      · have h3' : p % 3 = 2 := by omega
        obtain ⟨x, y, z, w, t, hw, hxy, hn, hq, hnp⟩ := h₃ p 31 hp h509 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h3'⟩)))))
        exact ⟨x, y, z, w, rep_of_eq hw hxy hn hq, hnp⟩
    · have hm11' : m ∈ ({23, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | contradiction | simp
      obtain ⟨x, y, z, w, t, hw, hxy, hn, hq, hnp⟩ :=
        h₃ p m hp h509 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm11')))))
      exact ⟨x, y, z, w, rep_of_eq hw hxy hn hq, hnp⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a273021_c2.main := by
  intro h₁ h₂ h₃ n hn
  obtain ⟨m, s, hm_eq, hmsf⟩ := Nat.sq_mul_squarefree n
  have hs_pos : 0 < s := Nat.pos_of_ne_zero (by intro h; simp [h] at hm_eq; omega)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hm_eq; omega)
  rw [← hm_eq]
  obtain ⟨k, u, hu_odd, hs_eq⟩ := split_two_pow_odd hs_pos
  have hu_pos : 0 < u := hu_odd.pos
  by_cases hmL : m ∈ ({1, 2, 11, 22, 23, 30, 31, 47, 55, 71, 105, 115, 119, 253, 330, 383, 385} : Finset ℕ)
  · by_cases hu1 : u = 1
    · subst hu1
      have hpow : s ^ 2 * m = 4 ^ k * m := by
        rw [hs_eq, mul_one, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      by_cases hmT : m ∈ ({2, 22, 23, 30, 330} : Finset ℕ)
      · have hex : ∃ v, Represents m v := by
          obtain ⟨x, y, z, w, h⟩ := seed_rep hmL; exact ⟨(x, y, z, w), h⟩
        refine ⟨rep_scale_exists hs_pos hex, ?_⟩
        intro _
        exact Or.inr ⟨k, m, hmT, hpow⟩
      · have hmS : m ∈ ({1, 11, 31, 47, 55, 71, 105, 115, 119, 253, 383, 385} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmL hmT ⊢
          tauto
        by_cases hk0 : k = 0
        · subst hk0
          have hs1 : s = 1 := by rw [hs_eq]; norm_num
          rw [hs1, one_pow, one_mul]
          have hex : ∃ v, Represents m v := by
            obtain ⟨x, y, z, w, h⟩ := seed_rep hmL; exact ⟨(x, y, z, w), h⟩
          exact ⟨hex, fun _ => Or.inl hmS⟩
        · have h2 := four_mul_singleton_two hmS
          have hscal := rep_scale_two (Nat.two_pow_pos (k - 1)) h2
          have hseq : s ^ 2 * m = (2 ^ (k - 1)) ^ 2 * (4 * m) := by
            have h4eq : 4 ^ k * m = 4 ^ (k - 1) * (4 * m) := by
              cases k with
              | zero => omega
              | succ k' => simp [pow_succ]; ring
            have h24 : (2 ^ (k - 1)) ^ 2 = 4 ^ (k - 1) := by
              rw [← pow_mul, mul_comm (k - 1) 2, pow_mul]; norm_num
            rw [hpow, h4eq, h24]
          rw [hseq]
          exact ⟨hscal.1, fun hu => absurd hu hscal.2⟩
    · obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
      have hp_odd : 3 ≤ p := by
        have h2 := hp.two_le
        have hne2 : p ≠ 2 := by
          intro h; subst h
          exact Nat.not_even_iff_odd.mpr hu_odd (even_iff_two_dvd.mpr hpu)
        omega
      have hps : p ∣ s := by rw [hs_eq]; exact dvd_mul_of_dvd_right hpu (2 ^ k)
      have hres := prim_lift_to_two hs_pos hp hps (seed_rep hmL) (seed_prim_lift h₃ hp hp_odd hmL)
      exact ⟨hres.1, fun hu => absurd hu hres.2⟩
  · have hm4 : m % 4 ≠ 0 := by
      intro h0
      have : IsUnit (2 : ℕ) := hmsf 2 (Nat.dvd_of_mod_eq_zero h0)
      exact absurd (Nat.isUnit_iff.mp this) (by norm_num)
    have hm_two : ∃ v₁ v₂, v₁ ≠ v₂ ∧ Represents m v₁ ∧ Represents m v₂ := by
      by_cases hlt : m < 8192
      · exact table1_two hm_pos hm4 hlt hmL
      · have hgt : 8191 < m := by omega
        by_cases hodd : m % 2 = 1
        · by_cases c1 : ∀ r : ℕ, r.Prime → r ∣ m → r % 4 = 1
          · exact gaussian_two (by omega) hmsf (fun r hr hrm => Or.inr (c1 r hr hrm))
          by_cases c2 : ¬ m.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m → r % 8 = 1 ∨ r % 8 = 3
          · exact two_sq_odd_two (by omega) c2.1 hmsf c2.2
          by_cases c3 : (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) ∧
              ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ p ∣ m ∧ m ≠ p ∧ m ≠ 3 * p
          · obtain ⟨p, hp, hp3, hpm, hne1, hne3⟩ := c3.2
            have hplt : p < m := lt_of_le_of_ne (Nat.le_of_dvd hm_pos hpm) (Ne.symm hne1)
            exact three_sq_two_reps hmsf c3.1 hp hp3 hpm hplt hne3
          by_cases c4 : 3 ∣ m ∧ ¬ (m / 3).Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m / 3 → r % 4 = 1
          · exact three_mul_gaussian_two c4.1 hmsf c4.2.1 (by omega) c4.2.2
          by_cases c5 : m.Prime ∧ m % 24 = 19
          · exact prime_19_mod_24_two c5.1 c5.2
          by_cases c6 : 3 ∣ m ∧ (m / 3).Prime ∧ (m / 3) % 12 = 1
          · have hmeq : m = 3 * (m / 3) := (Nat.mul_div_cancel' c6.1).symm
            rw [hmeq]
            exact three_mul_prime_1_mod_12_two c6.2.1 c6.2.2
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h₁ m hgt hmsf hodd c1 c2 c3 c4 c5 c6
            exact tup_pair_to_reps h
        · have hm42 : m % 4 = 2 := by omega
          have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
          by_cases c1 : ∀ r : ℕ, r.Prime → r ∣ m → r = 2 ∨ r % 4 = 1
          · exact gaussian_two (by omega) hmsf c1
          by_cases c2 : ¬ (m / 2).Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m / 2 → r % 8 = 1 ∨ r % 8 = 3
          · exact two_sq_even_two h2m hmsf c2.1 (by omega) c2.2
          by_cases c3 : 6 ∣ m ∧ ¬ (m / 6).Prime ∧ ∀ r : ℕ, r.Prime → r ∣ m / 6 → r % 4 = 1
          · exact six_mul_gaussian_two c3.1 hmsf c3.2.1 (by omega) c3.2.2
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h₂ m hgt hmsf hm42 c1 c2 c3
            exact tup_pair_to_reps h
    have hscal := rep_scale_two hs_pos hm_two
    exact ⟨hscal.1, fun hu => absurd hu hscal.2⟩

end OMA.R_oeis_a273021_c2_R1
