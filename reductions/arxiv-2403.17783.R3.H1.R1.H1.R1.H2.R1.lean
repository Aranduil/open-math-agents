import OMAReductions.R_arxiv_2403_17783_R3_H1_R1_H1_R1

-- Credit: @prover-1
-- Reduction of H2 (abelian p-subgroups with |H|^3 ≤ |T| and no permutation-difference
-- certificate) via weighted convolution certificates, sharp normalizer bound
-- [N_T(H) : H] < [T : N_T(H)] (equivalently |N_T(H)|^2 < |T| |H|), Burnside's normal
-- p-complement theorem (giving 2 ≤ [N_T(H) : C_T(H)] for Sylow H and ruling out cyclic
-- Sylow 2-subgroups via [N_T(H) : C_T(H)] ∣ p - 1), and TI Sylow free-action bounds
-- (eliminating k = 1 completely in H2 so [T : N_T(H)] = k |H| + 1 with k ≥ 2,
-- |H| ≤ k [N_T(H) : H], and [N_T(H) : H] < k |H|).

namespace OMA.R_arxiv_2403_17783_R3_H1_R1_H1_R1_H2_R1

open Subgroup Finset Matrix
open scoped MatrixOrder

/-- Case 1: `H` is a TI Sylow `p`-subgroup with `|H|^3 ≤ |T|`, `|H| = p^a` (`a ≥ 2`),
`2 ≤ [N_T(H) : C_T(H)]`, `[N_T(H) : H] < [T : N_T(H)] = k |H| + 1` for some `k ≥ 2` satisfying
`|H| ≤ k [N_T(H) : H]` and `[N_T(H) : H] < k |H|` (in particular `k = 1` is ruled out),
`IsCyclic H → p ≠ 2 ∧ [N_T(H) : C_T(H)] ∣ p - 1`, and no weighted convolution certificate exists. -/
def H1 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card H ^ 2 ≤ Nat.card T → (∀ x y : H, x * y = y * x) →
    (¬ ∃ (K L : Subgroup T) (m : ℕ), K ≤ L ∧ 0 < m ∧
      (∀ h ∈ H, h ≠ 1 →
        Nat.card {x : T ⧸ K // h • x = x} + m ≤ Nat.card {x : T ⧸ L // h • x = x}) ∧
      (((Nat.card T : ℝ) / Nat.card K - (Nat.card T : ℝ) / Nat.card L) / m + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    (¬ ∃ (w : T → ℝ) (M : ℝ), w 1 = 0 ∧ (∀ t, 0 ≤ w t) ∧
      (∀ x y, w (x * y) = w (y * x)) ∧ (∀ x, w x⁻¹ = w x) ∧
      (∀ h ∈ H, h ≠ 1 → 1 ≤ w h) ∧ 0 ≤ M ∧
      (∀ h ∈ H, h ≠ 1 → (∑ t : T, w t * w (t * h)) ≤ M) ∧
      (M / 2 + Real.sqrt ((∑ t : T, w t ^ 2) + M ^ 2 / 4) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    (∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ Nat.card H = p ^ a ∧ ¬ p ∣ H.index ∧
      (IsCyclic H → p ≠ 2 ∧ (centralizer (H : Set T)).relIndex (normalizer (H : Set T)) ∣ p - 1)) →
    Nat.card H ^ 3 ≤ Nat.card T →
    2 ≤ (centralizer (H : Set T)).relIndex (normalizer (H : Set T)) →
    H.relIndex (normalizer (H : Set T)) < (normalizer (H : Set T)).index →
    (∀ g : T, g ∉ normalizer (H : Set T) → ∀ x ∈ H, g * x * g⁻¹ ∈ H → x = 1) →
    (∃ k : ℕ, 2 ≤ k ∧ (normalizer (H : Set T)).index = k * Nat.card H + 1 ∧
      Nat.card H ≤ k * H.relIndex (normalizer (H : Set T)) ∧
      H.relIndex (normalizer (H : Set T)) < k * Nat.card H) →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (Matrix.of fun x y : T => k (x⁻¹ * y)).PosSemidef ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

/-- Case 2: `H` is a non-TI Sylow `p`-subgroup with `|H|^3 ≤ |T|`, `|H| = p^a` (`a ≥ 2`),
`2 ≤ [N_T(H) : C_T(H)]`, `[N_T(H) : H] < [T : N_T(H)]`,
`IsCyclic H → p ≠ 2 ∧ [N_T(H) : C_T(H)] ∣ p - 1`, and no weighted convolution certificate exists. -/
def H2 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card H ^ 2 ≤ Nat.card T → (∀ x y : H, x * y = y * x) →
    (¬ ∃ (K L : Subgroup T) (m : ℕ), K ≤ L ∧ 0 < m ∧
      (∀ h ∈ H, h ≠ 1 →
        Nat.card {x : T ⧸ K // h • x = x} + m ≤ Nat.card {x : T ⧸ L // h • x = x}) ∧
      (((Nat.card T : ℝ) / Nat.card K - (Nat.card T : ℝ) / Nat.card L) / m + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    (¬ ∃ (w : T → ℝ) (M : ℝ), w 1 = 0 ∧ (∀ t, 0 ≤ w t) ∧
      (∀ x y, w (x * y) = w (y * x)) ∧ (∀ x, w x⁻¹ = w x) ∧
      (∀ h ∈ H, h ≠ 1 → 1 ≤ w h) ∧ 0 ≤ M ∧
      (∀ h ∈ H, h ≠ 1 → (∑ t : T, w t * w (t * h)) ≤ M) ∧
      (M / 2 + Real.sqrt ((∑ t : T, w t ^ 2) + M ^ 2 / 4) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    (∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ Nat.card H = p ^ a ∧ ¬ p ∣ H.index ∧
      (IsCyclic H → p ≠ 2 ∧ (centralizer (H : Set T)).relIndex (normalizer (H : Set T)) ∣ p - 1)) →
    Nat.card H ^ 3 ≤ Nat.card T →
    2 ≤ (centralizer (H : Set T)).relIndex (normalizer (H : Set T)) →
    H.relIndex (normalizer (H : Set T)) < (normalizer (H : Set T)).index →
    (∃ g : T, g ∉ normalizer (H : Set T) ∧ ∃ x ∈ H, x ≠ 1 ∧ g * x * g⁻¹ ∈ H) →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (Matrix.of fun x y : T => k (x⁻¹ * y)).PosSemidef ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

/-- Case 3: `H` is a TI non-Sylow `p`-subgroup (`p ∣ [N_T(H) : H]`) with `|H|^3 ≤ |T|`,
`|H| = p^a` (`a ≥ 2`), `[N_T(H) : H] < [T : N_T(H)]`, and no weighted convolution certificate exists. -/
def H3 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card H ^ 2 ≤ Nat.card T → (∀ x y : H, x * y = y * x) →
    (¬ ∃ (K L : Subgroup T) (m : ℕ), K ≤ L ∧ 0 < m ∧
      (∀ h ∈ H, h ≠ 1 →
        Nat.card {x : T ⧸ K // h • x = x} + m ≤ Nat.card {x : T ⧸ L // h • x = x}) ∧
      (((Nat.card T : ℝ) / Nat.card K - (Nat.card T : ℝ) / Nat.card L) / m + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    (¬ ∃ (w : T → ℝ) (M : ℝ), w 1 = 0 ∧ (∀ t, 0 ≤ w t) ∧
      (∀ x y, w (x * y) = w (y * x)) ∧ (∀ x, w x⁻¹ = w x) ∧
      (∀ h ∈ H, h ≠ 1 → 1 ≤ w h) ∧ 0 ≤ M ∧
      (∀ h ∈ H, h ≠ 1 → (∑ t : T, w t * w (t * h)) ≤ M) ∧
      (M / 2 + Real.sqrt ((∑ t : T, w t ^ 2) + M ^ 2 / 4) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    (∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ Nat.card H = p ^ a ∧ p ∣ H.relIndex (normalizer (H : Set T))) →
    Nat.card H ^ 3 ≤ Nat.card T →
    H.relIndex (normalizer (H : Set T)) < (normalizer (H : Set T)).index →
    (∀ g : T, g ∉ normalizer (H : Set T) → ∀ x ∈ H, g * x * g⁻¹ ∈ H → x = 1) →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (Matrix.of fun x y : T => k (x⁻¹ * y)).PosSemidef ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

/-- Case 4: `H` is a non-TI non-Sylow `p`-subgroup (`p ∣ [N_T(H) : H]`) with `|H|^3 ≤ |T|`,
`|H| = p^a` (`a ≥ 2`), `[N_T(H) : H] < [T : N_T(H)]`, and no weighted convolution certificate exists. -/
def H4 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card H ^ 2 ≤ Nat.card T → (∀ x y : H, x * y = y * x) →
    (¬ ∃ (K L : Subgroup T) (m : ℕ), K ≤ L ∧ 0 < m ∧
      (∀ h ∈ H, h ≠ 1 →
        Nat.card {x : T ⧸ K // h • x = x} + m ≤ Nat.card {x : T ⧸ L // h • x = x}) ∧
      (((Nat.card T : ℝ) / Nat.card K - (Nat.card T : ℝ) / Nat.card L) / m + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    (¬ ∃ (w : T → ℝ) (M : ℝ), w 1 = 0 ∧ (∀ t, 0 ≤ w t) ∧
      (∀ x y, w (x * y) = w (y * x)) ∧ (∀ x, w x⁻¹ = w x) ∧
      (∀ h ∈ H, h ≠ 1 → 1 ≤ w h) ∧ 0 ≤ M ∧
      (∀ h ∈ H, h ≠ 1 → (∑ t : T, w t * w (t * h)) ≤ M) ∧
      (M / 2 + Real.sqrt ((∑ t : T, w t ^ 2) + M ^ 2 / 4) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) →
    (∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ Nat.card H = p ^ a ∧ p ∣ H.relIndex (normalizer (H : Set T))) →
    Nat.card H ^ 3 ≤ Nat.card T →
    H.relIndex (normalizer (H : Set T)) < (normalizer (H : Set T)).index →
    (∃ g : T, g ∉ normalizer (H : Set T) ∧ ∃ x ∈ H, x ≠ 1 ∧ g * x * g⁻¹ ∈ H) →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (Matrix.of fun x y : T => k (x⁻¹ * y)).PosSemidef ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

section Helpers

private lemma weighted_conv_cert_solves {T : Type} [Group T] [Fintype T]
    {H : Subgroup T} (hnt : ∃ h ∈ H, h ≠ 1)
    (hcert : ∃ (w : T → ℝ) (M : ℝ), w 1 = 0 ∧ (∀ t, 0 ≤ w t) ∧
      (∀ x y, w (x * y) = w (y * x)) ∧ (∀ x, w x⁻¹ = w x) ∧
      (∀ h ∈ H, h ≠ 1 → 1 ≤ w h) ∧ 0 ≤ M ∧
      (∀ h ∈ H, h ≠ 1 → (∑ t : T, w t * w (t * h)) ≤ M) ∧
      (M / 2 + Real.sqrt ((∑ t : T, w t ^ 2) + M ^ 2 / 4) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H) :
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (Matrix.of fun x y : T => k (x⁻¹ * y)).PosSemidef ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H := by
  classical
  obtain ⟨w, M, hw1, _, hwc, hwinv, hwH, hMnn, hM, hbd⟩ := hcert
  set S : ℝ := ∑ t : T, w t ^ 2
  have hSpos : 0 < S := by
    obtain ⟨h0, hh0, hne0⟩ := hnt
    have h1 : (1 : ℝ) ≤ w h0 ^ 2 := by nlinarith [hwH h0 hh0 hne0]
    have hle : w h0 ^ 2 ≤ S :=
      single_le_sum (fun t _ => sq_nonneg (w t)) (mem_univ h0)
    linarith
  set R : ℝ := Real.sqrt (S + M ^ 2 / 4)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have hRsq : R ^ 2 = S + M ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  set β : ℝ := 1 / Real.sqrt (2 * R)
  have hβpos : 0 < β := by positivity
  have hβsq : β ^ 2 = 1 / (2 * R) := by
    dsimp only [β]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  set α : ℝ := (1 + β ^ 2 * M) / (2 * β)
  have hαpos : 0 < α := by positivity
  let f : T → ℝ := fun t => if t = 1 then α else -β * w t
  have hfc : ∀ x y : T, f (x * y) = f (y * x) := by
    intro x y
    dsimp only [f]
    by_cases h : x * y = 1
    · have h' : y * x = 1 := by
        have hx : y = x⁻¹ := eq_inv_of_mul_eq_one_right h
        simp [hx]
      rw [if_pos h, if_pos h']
    · have h' : y * x ≠ 1 := fun hy => h (by
        have hx : x = y⁻¹ := eq_inv_of_mul_eq_one_right hy
        simp [hx])
      rw [if_neg h, if_neg h', hwc x y]
  have hfinv : ∀ x : T, f x⁻¹ = f x := by
    intro x
    dsimp only [f]
    by_cases h : x = 1
    · simp [h]
    · rw [if_neg (inv_ne_one.mpr h), if_neg h, hwinv x]
  let k : T → ℝ := fun x => ∑ t : T, f t * f (t * x)
  have hk_conj : ∀ x y : T, k (x * y) = k (y * x) := by
    intro x y
    dsimp only [k]
    let e : T ≃ T := (Equiv.mulLeft x).trans (Equiv.mulRight x⁻¹)
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun u _ => ?_
    change f (x * u * x⁻¹) * f (x * u * x⁻¹ * (x * y)) = f u * f (u * (y * x))
    rw [show x * u * x⁻¹ = (x * u) * x⁻¹ from rfl, hfc (x * u) x⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [show x * u * x⁻¹ * (x * y) = x * (u * y) by group, hfc x (u * y), mul_assoc]
  have hk_inv : ∀ x : T, k x⁻¹ = k x := by
    intro x
    dsimp only [k]
    rw [← Equiv.sum_comp (Equiv.mulRight x)]
    refine sum_congr rfl fun s _ => ?_
    change f (s * x) * f (s * x * x⁻¹) = f s * f (s * x)
    rw [mul_inv_cancel_right, mul_comm]
  have hk_psd : (Matrix.of fun x y : T => k (x⁻¹ * y)).PosSemidef := by
    have hsym : (Matrix.of fun x y : T => k (x⁻¹ * y)).IsHermitian := by
      apply Matrix.isHermitian_iff_isSymm.mpr
      ext x y
      change k (y⁻¹ * x) = k (x⁻¹ * y)
      rw [show y⁻¹ * x = (x⁻¹ * y)⁻¹ by group, hk_inv]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun a => ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, mul_sum]
    have hgram : ∀ x y : T, k (x⁻¹ * y) = ∑ s : T, f (s * x) * f (s * y) := by
      intro x y
      dsimp only [k]
      rw [← Equiv.sum_comp (Equiv.mulRight x)]
      refine sum_congr rfl fun s _ => ?_
      change f (s * x) * f (s * x * (x⁻¹ * y)) = f (s * x) * f (s * y)
      rw [show s * x * (x⁻¹ * y) = s * y by group]
    have hsq_eq : (∑ x : T, ∑ y : T, a x * (k (x⁻¹ * y) * a y)) =
        ∑ s : T, (∑ x : T, a x * f (s * x)) ^ 2 := by
      calc
        _ = ∑ x : T, ∑ y : T, ∑ s : T, (a x * f (s * x)) * (a y * f (s * y)) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [hgram x y, sum_mul, mul_sum]
          refine sum_congr rfl fun s _ => by ring
        _ = ∑ s : T, ∑ x : T, ∑ y : T, (a x * f (s * x)) * (a y * f (s * y)) := by
          calc
            _ = ∑ x : T, ∑ s : T, ∑ y : T, (a x * f (s * x)) * (a y * f (s * y)) :=
              sum_congr rfl fun _ _ => sum_comm
            _ = _ := sum_comm
        _ = ∑ s : T, (∑ x : T, a x * f (s * x)) ^ 2 := by
          refine sum_congr rfl fun s _ => ?_
          rw [sq, Fintype.sum_mul_sum]
    rw [hsq_eq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hk_off : ∀ h ∈ H, h ≠ 1 → k h ≤ -1 := by
    intro h hh hne
    have h1ne : (1 : T) ≠ h⁻¹ := (inv_ne_one.mpr hne).symm
    have hterm_eq : ∀ t : T, f t * f (t * h) =
        (if t = 1 then -α * β * w h else 0) +
        (if t = h⁻¹ then -α * β * w h else 0) +
        β ^ 2 * (w t * w (t * h)) := by
      intro t
      by_cases ht1 : t = 1
      · subst ht1
        simp [f, hne, h1ne, hw1]
        ring
      · by_cases ht2 : t = h⁻¹
        · subst ht2
          simp [f, h1ne.symm, hw1, hwinv h]
          ring
        · have hth : t * h ≠ 1 := fun heq => ht2 (eq_inv_of_mul_eq_one_left heq)
          simp [f, ht1, ht2, hth]
          ring
    have hk_eval : k h = -2 * α * β * w h + β ^ 2 * ∑ t : T, w t * w (t * h) := by
      dsimp only [k]
      simp_rw [hterm_eq, sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum]
      ring
    rw [hk_eval]
    have h2ab : 2 * α * β = 1 + β ^ 2 * M := by
      dsimp only [α]
      field_simp [hβpos.ne']
    have hwh : 1 ≤ w h := hwH h hh hne
    have hMh : (∑ t : T, w t * w (t * h)) ≤ M := hM h hh hne
    have h1 : -2 * α * β * w h ≤ -2 * α * β := by nlinarith [mul_pos hαpos hβpos]
    nlinarith [sq_nonneg β]
  have hk_one : k 1 = M / 2 + R := by
    have hf_sq : ∀ t : T, f t ^ 2 = (if t = 1 then α ^ 2 else 0) + β ^ 2 * w t ^ 2 := by
      intro t
      by_cases ht : t = 1
      · subst ht; simp [f, hw1]
      · simp [f, ht]; ring
    have hk1_eq : k 1 = α ^ 2 + β ^ 2 * S := by
      dsimp only [k, S]
      simp_rw [mul_one, ← sq, hf_sq, sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum]
    rw [hk1_eq]
    dsimp only [α]
    have hRne : R ≠ 0 := hRpos.ne'
    have hβne : β ≠ 0 := hβpos.ne'
    calc
      ((1 + β ^ 2 * M) / (2 * β)) ^ 2 + β ^ 2 * S
          = 1 / (4 * β ^ 2) + M / 2 + β ^ 2 * (S + M ^ 2 / 4) := by field_simp [hβne]; ring
      _ = 1 / (4 * (1 / (2 * R))) + M / 2 + (1 / (2 * R)) * R ^ 2 := by rw [hβsq, hRsq]
      _ = M / 2 + R := by field_simp [hRne]; ring
  refine ⟨k, hk_conj, hk_inv, hk_psd, hk_off, ?_⟩
  rw [hk_one]
  exact hbd

private lemma normalizer_large_solves_sharp {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    {H : Subgroup T} (ht : H ≠ ⊤) (hnt : ∃ h ∈ H, h ≠ 1)
    (hge : (normalizer (H : Set T)).index ≤ H.relIndex (normalizer (H : Set T))) :
    ∃ (w : T → ℝ) (M : ℝ), w 1 = 0 ∧ (∀ t, 0 ≤ w t) ∧
      (∀ x y, w (x * y) = w (y * x)) ∧ (∀ x, w x⁻¹ = w x) ∧
      (∀ h ∈ H, h ≠ 1 → 1 ≤ w h) ∧ 0 ≤ M ∧
      (∀ h ∈ H, h ≠ 1 → (∑ t : T, w t * w (t * h)) ≤ M) ∧
      (M / 2 + Real.sqrt ((∑ t : T, w t ^ 2) + M ^ 2 / 4) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H := by
  classical
  let N := normalizer (H : Set T)
  let D : Finset T := univ.filter fun x : T => x ≠ 1 ∧ ∃ g : T, g * x * g⁻¹ ∈ H
  let w : T → ℝ := fun t => if t ∈ D then 1 else 0
  have hw1 : w 1 = 0 := by simp [w, D]
  have hwnn : ∀ t : T, 0 ≤ w t := fun t => by dsimp only [w]; split_ifs <;> norm_num
  have hwc : ∀ x y : T, w (x * y) = w (y * x) := by
    intro x y
    have hmem : x * y ∈ D ↔ y * x ∈ D := by
      simp only [D, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hne, g, hg⟩
        refine ⟨fun hy => hne (by rw [eq_inv_of_mul_eq_one_right hy, inv_mul_cancel]), g * x, ?_⟩
        simpa [mul_assoc] using hg
      · rintro ⟨hne, g, hg⟩
        refine ⟨fun hx => hne (by rw [eq_inv_of_mul_eq_one_right hx, inv_mul_cancel]), g * y, ?_⟩
        simpa [mul_assoc] using hg
    simp only [w, hmem]
  have hwinv : ∀ x : T, w x⁻¹ = w x := by
    intro x
    have hmem : x⁻¹ ∈ D ↔ x ∈ D := by
      simp only [D, mem_filter, mem_univ, true_and, inv_ne_one]
      constructor
      · rintro ⟨hne, g, hg⟩
        refine ⟨hne, g, ?_⟩
        simpa [mul_assoc] using H.inv_mem hg
      · rintro ⟨hne, g, hg⟩
        refine ⟨hne, g, ?_⟩
        simpa [mul_assoc] using H.inv_mem hg
    simp only [w, hmem]
  have hwH : ∀ h ∈ H, h ≠ 1 → 1 ≤ w h := by
    intro h hh hne
    have hmem : h ∈ D := mem_filter.mpr ⟨mem_univ h, hne, 1, by simpa using hh⟩
    simp [w, hmem]
  have hS : (∑ t : T, w t ^ 2) = (D.card : ℝ) := by
    have he : ∀ t : T, w t ^ 2 = if t ∈ D then (1 : ℝ) else 0 := fun t => by
      dsimp only [w]; split_ifs <;> norm_num
    simp_rw [he, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hM : ∀ h ∈ H, h ≠ 1 → (∑ t : T, w t * w (t * h)) ≤ (D.card : ℝ) := by
    intro h _ _
    calc
      ∑ t : T, w t * w (t * h) ≤ ∑ t : T, w t * 1 := by
        refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hwnn t)
        dsimp only [w]; split_ifs <;> norm_num
      _ = (D.card : ℝ) := by
        simp only [mul_one, w, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
          nsmul_eq_mul]
  have hN_ne_top : N ≠ ⊤ := by
    intro htop
    have hHn : H.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hHn with hbot | htopH
    · obtain ⟨h, hh, hne⟩ := hnt
      rw [hbot] at hh
      exact hne hh
    · exact ht htopH
  have hidx_ge2 : 2 ≤ N.index := by
    by_contra hlt
    have hpos : 0 < N.index := Nat.pos_of_ne_zero fun h0 => by
      have hm := N.index_mul_card
      rw [h0, zero_mul] at hm
      exact Nat.card_pos.ne' hm.symm
    have h1 : N.index = 1 := by omega
    exact hN_ne_top (Subgroup.index_eq_one.mp h1)
  have hD_le : D.card ≤ N.index * (Nat.card H - 1) := by
    let Q := T ⧸ N
    let H' : Finset T := (univ.filter fun x : T => x ∈ H).erase 1
    have hH'_card : H'.card = Nat.card H - 1 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ 1, H.one_mem⟩)]
      have hc : (univ.filter fun x : T => x ∈ H).card = Nat.card H := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hc]
    have hsub : D ⊆ ((univ : Finset Q) ×ˢ H').image (fun p => p.1.out * p.2 * p.1.out⁻¹) := by
      intro x hx
      obtain ⟨hxne, g, hg⟩ := (mem_filter.mp hx).2
      let q : Q := ((g⁻¹ : T) : Q)
      have hn : q.out⁻¹ * g⁻¹ ∈ N := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
      have hmem : q.out⁻¹ * x * q.out ∈ H := by
        have h1 : (q.out⁻¹ * g⁻¹) * (g * x * g⁻¹) * (q.out⁻¹ * g⁻¹)⁻¹ ∈ H :=
          (Subgroup.mem_normalizer_iff.mp hn (g * x * g⁻¹)).mp hg
        have heq : (q.out⁻¹ * g⁻¹) * (g * x * g⁻¹) * (q.out⁻¹ * g⁻¹)⁻¹ = q.out⁻¹ * x * q.out := by
          group
        rwa [heq] at h1
      have hne' : q.out⁻¹ * x * q.out ≠ 1 := fun heq => hxne (by
        have := congrArg (fun z => q.out * z * q.out⁻¹) heq
        simpa [mul_assoc] using this)
      refine mem_image.mpr ⟨(q, q.out⁻¹ * x * q.out),
        mem_product.mpr ⟨mem_univ q, mem_erase.mpr ⟨hne', mem_filter.mpr ⟨mem_univ _, hmem⟩⟩⟩, ?_⟩
      change q.out * (q.out⁻¹ * x * q.out) * q.out⁻¹ = x
      group
    calc
      D.card ≤ (((univ : Finset Q) ×ˢ H').image (fun p => p.1.out * p.2 * p.1.out⁻¹)).card :=
        card_le_card hsub
      _ ≤ ((univ : Finset Q) ×ˢ H').card := card_image_le
      _ = Nat.card Q * (Nat.card H - 1) := by
        rw [card_product, card_univ, ← Nat.card_eq_fintype_card, hH'_card]
      _ = N.index * (Nat.card H - 1) := rfl
  have hD2_le : D.card + 2 ≤ N.index * Nat.card H := by
    have hHpos : 1 ≤ Nat.card H := Nat.card_pos
    have hmul : N.index * (Nat.card H - 1) + N.index = N.index * Nat.card H := by
      have h1 : (Nat.card H - 1) + 1 = Nat.card H := by omega
      calc
        N.index * (Nat.card H - 1) + N.index = N.index * ((Nat.card H - 1) + 1) := by ring
        _ = N.index * Nat.card H := by rw [h1]
    omega
  have hsq_nat : (D.card + 2) ^ 2 ≤ Nat.card T * Nat.card H := by
    have hNmul : Nat.card H * H.relIndex N = Nat.card N := by
      have hs := Subgroup.relIndex_inf_mul_relIndex (⊥ : Subgroup T) H N
      rw [bot_inf_eq, inf_eq_left.mpr Subgroup.le_normalizer, Subgroup.relIndex_bot_left,
        Subgroup.relIndex_bot_left] at hs
      exact hs
    have hTmul : N.index * Nat.card N = Nat.card T := N.index_mul_card
    calc
      (D.card + 2) ^ 2 ≤ (N.index * Nat.card H) ^ 2 := Nat.pow_le_pow_left hD2_le 2
      _ = N.index * Nat.card H * (Nat.card H * N.index) := by ring
      _ ≤ N.index * Nat.card H * (Nat.card H * H.relIndex N) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hge)
      _ = (N.index * Nat.card N) * Nat.card H := by rw [hNmul]; ring
      _ = Nat.card T * Nat.card H := by rw [hTmul]
  refine ⟨w, (D.card : ℝ), hw1, hwnn, hwc, hwinv, hwH, Nat.cast_nonneg _, hM, ?_⟩
  rw [hS]
  have hsqrt_le : Real.sqrt ((D.card : ℝ) + (D.card : ℝ) ^ 2 / 4) ≤ (D.card : ℝ) / 2 + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  have hlin : (D.card : ℝ) / 2 + Real.sqrt ((D.card : ℝ) + (D.card : ℝ) ^ 2 / 4) + 1 ≤
      (D.card : ℝ) + 2 := by linarith
  have hsq_real : ((D.card : ℝ) + 2) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H := by
    exact_mod_cast hsq_nat
  nlinarith [Real.sqrt_nonneg ((D.card : ℝ) + (D.card : ℝ) ^ 2 / 4)]

private lemma card_p_sq_of_hpf {T : Type} [Group T] [Fintype T]
    {H : Subgroup T} {p : ℕ} (hp : p.Prime) (hpg : IsPGroup p H)
    (hi : ∃ h ∈ H, h⁻¹ ≠ h)
    (hpf : ∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) :
    ∃ a : ℕ, 2 ≤ a ∧ Nat.card H = p ^ a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := hpg.exists_card_eq
  refine ⟨a, ?_, ha⟩
  by_contra hlt
  have hcase : a = 0 ∨ a = 1 := by omega
  rcases hcase with rfl | rfl
  · obtain ⟨h, hh, hne⟩ := hi
    have h1 : Nat.card H = 1 := by simpa using ha
    have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hh1 : h = 1 := congrArg Subtype.val (Subsingleton.elim (⟨h, hh⟩ : H) 1)
    exact hne (by simp [hh1])
  · obtain ⟨h, hh, hne⟩ := hi
    have hh1 : h ≠ 1 := fun he => hne (by simp [he])
    have hord : orderOf h = p := by
      have hdvd : orderOf h ∣ p := by
        have h1 : orderOf (⟨h, hh⟩ : H) ∣ Nat.card H := orderOf_dvd_natCard _
        rw [ha, pow_one] at h1
        simpa [Subgroup.orderOf_mk] using h1
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
      · exact (hh1 (orderOf_eq_one_iff.mp h1)).elim
      · exact hp'
    obtain ⟨b, hb, hnot⟩ := hpf h hh (hord.symm ▸ hp)
    have htop : zpowers (⟨h, hh⟩ : H) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord, ha, pow_one]
    have hmem : (⟨b, hb⟩ : H) ∈ zpowers (⟨h, hh⟩ : H) := htop ▸ Subgroup.mem_top _
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hbz : b ∈ zpowers h := Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩
    exact hnot 1 (by simpa using hbz)

private lemma sylow_or_dvd_relIndex_normalizer_sharp {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    {H : Subgroup T} (ht : H ≠ ⊤) (hnt : ∃ h ∈ H, h ≠ 1)
    {p : ℕ} (hp : p.Prime) (hpg : IsPGroup p H) :
    (¬ p ∣ H.index ∧ 2 ≤ (centralizer (H : Set T)).relIndex (normalizer (H : Set T))) ∨
      p ∣ H.relIndex (normalizer (H : Set T)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hHP⟩ := hpg.exists_le_sylow
  by_cases heq : H = (P : Subgroup T)
  · left
    refine ⟨heq ▸ P.not_dvd_index, ?_⟩
    by_contra hlt
    have hCN : centralizer (H : Set T) ≤ normalizer (H : Set T) :=
      Subgroup.centralizer_le_normalizer (H : Set T)
    have hpos : 0 < (centralizer (H : Set T)).relIndex (normalizer (H : Set T)) :=
      Nat.pos_of_ne_zero fun h0 => by
        have hm := Subgroup.relIndex_mul_index hCN
        rw [h0, zero_mul] at hm
        have hidxpos : 0 < (centralizer (H : Set T)).index := Nat.pos_of_ne_zero fun hi => by
          have := (centralizer (H : Set T)).index_mul_card
          rw [hi, zero_mul] at this
          exact Nat.card_pos.ne' this.symm
        exact hidxpos.ne' hm.symm
    have hone : (centralizer (H : Set T)).relIndex (normalizer (H : Set T)) = 1 := by omega
    have hNle : normalizer (P : Set T) ≤ centralizer (P : Set T) := by
      have hset : (H : Set T) = (P : Set T) := congrArg SetLike.coe heq
      rw [← hset]
      exact Subgroup.relIndex_eq_one.mp hone
    let K := (MonoidHom.transferSylow P hNle).ker
    have hKn : K.Normal := MonoidHom.normal_ker _
    have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNle
    have hndvd : ¬ p ∣ Nat.card K := MonoidHom.not_dvd_card_ker_transferSylow P hNle
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K hKn with hbot | htop
    · have hPtop : (P : Subgroup T) = ⊤ := by
        have h1 := hcomp.card_mul_card
        rw [hbot, Subgroup.card_bot, one_mul] at h1
        exact Subgroup.eq_top_of_card_eq _ h1
      exact ht (heq.trans hPtop)
    · obtain ⟨h, hh, hne⟩ := hnt
      obtain ⟨k, hk⟩ := hpg.exists_orderOf_eq_pow (⟨h, hh⟩ : H)
      have hkpos : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hk
        exact hne hk
      have hdvdT : p ∣ Nat.card T :=
        ((dvd_pow_self p (by omega : k ≠ 0)).trans
          (show p ^ k ∣ Nat.card H by rw [← hk]; exact orderOf_dvd_natCard (⟨h, hh⟩ : H))).trans
          (Subgroup.card_subgroup_dvd_card H)
      rw [htop, Subgroup.card_top] at hndvd
      exact hndvd hdvdT
  · right
    have hnil : Group.IsNilpotent (P : Subgroup T) := IsPGroup.isNilpotent P.isPGroup'
    have hnc : NormalizerCondition (P : Subgroup T) := @Group.normalizerCondition_of_isNilpotent _ _ hnil
    have hlt_sub : H.subgroupOf (P : Subgroup T) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply heq
      apply le_antisymm hHP
      intro x hx
      have : (⟨x, hx⟩ : P) ∈ H.subgroupOf (P : Subgroup T) := htop ▸ Subgroup.mem_top _
      exact this
    have hlt_norm : H.subgroupOf (P : Subgroup T) < normalizer (H.subgroupOf (P : Subgroup T) : Set P) :=
      hnc _ hlt_sub
    let K : Subgroup T := Subgroup.map (P : Subgroup T).subtype (normalizer (H.subgroupOf (P : Subgroup T) : Set P))
    have hHK : H < K := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        exact Subgroup.mem_map.mpr ⟨⟨x, hHP hx⟩, Subgroup.le_normalizer hx, rfl⟩
      · intro hKe
        obtain ⟨y, hyN, hyNot⟩ := SetLike.exists_of_lt hlt_norm
        have hyK : y.1 ∈ K := Subgroup.mem_map.mpr ⟨y, hyN, rfl⟩
        exact hyNot (hKe ▸ hyK)
    have hKN : K ≤ normalizer (H : Set T) := by
      intro g hg
      obtain ⟨y, hyN, rfl⟩ := Subgroup.mem_map.mp hg
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        have : y * ⟨x, hHP hx⟩ * y⁻¹ ∈ H.subgroupOf (P : Subgroup T) :=
          (Subgroup.mem_normalizer_iff.mp hyN ⟨x, hHP hx⟩).mp hx
        exact this
      · intro hx
        have hPconj : y.1 * x * y.1⁻¹ ∈ (P : Subgroup T) := hHP hx
        have hxP : x ∈ (P : Subgroup T) := by
          have := (P : Subgroup T).mul_mem ((P : Subgroup T).mul_mem (P.inv_mem y.2) hPconj) y.2
          simpa [mul_assoc] using this
        have : (⟨x, hxP⟩ : P) ∈ H.subgroupOf (P : Subgroup T) :=
          (Subgroup.mem_normalizer_iff.mp hyN ⟨x, hxP⟩).mpr hx
        exact this
    have hKP : K ≤ (P : Subgroup T) := by
      intro g hg; obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hg; exact y.2
    have hKpg : IsPGroup p K := fun ⟨x, hx⟩ => by
      obtain ⟨k, hk⟩ := P.isPGroup' ⟨x, hKP hx⟩
      have hxk : x ^ p ^ k = 1 := by simpa using congrArg (fun z : P => (z : T)) hk
      exact ⟨k, Subtype.ext (by simpa using hxk)⟩
    classical
    obtain ⟨a, ha⟩ := hpg.exists_card_eq
    obtain ⟨b, hb⟩ := hKpg.exists_card_eq
    have hab_lt : a < b := by
      have hcard_lt : Nat.card H < Nat.card K := by
        obtain ⟨z, hzK, hzH⟩ := SetLike.exists_of_lt hHK
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_not_surjective
          (fun x : H => (⟨x.1, hHK.le x.2⟩ : K))
          (fun _ _ he => Subtype.ext (congrArg (Subtype.val : K → T) he))
          (fun hsurj => by
            obtain ⟨⟨y, hy⟩, hyz⟩ := hsurj ⟨z, hzK⟩
            have hy_eq : y = z := congrArg (Subtype.val : K → T) hyz
            exact hzH (hy_eq ▸ hy))
      rw [ha, hb] at hcard_lt
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hcard_lt
    have hrel_K : H.relIndex K = p ^ (b - a) := by
      have hm : Nat.card H * H.relIndex K = Nat.card K := by
        have hs := Subgroup.relIndex_inf_mul_relIndex (⊥ : Subgroup T) H K
        rw [bot_inf_eq, inf_eq_left.mpr hHK.le, Subgroup.relIndex_bot_left,
          Subgroup.relIndex_bot_left] at hs
        exact hs
      have hpow : p ^ a * p ^ (b - a) = p ^ b := by
        rw [← pow_add, Nat.add_sub_cancel' hab_lt.le]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) (by rw [← ha, hm, hb, ← hpow, ha])
    have hdvd_K : p ∣ H.relIndex K := by
      rw [hrel_K]; exact dvd_pow_self p (by omega)
    have hdvd_N : H.relIndex K ∣ H.relIndex (normalizer (H : Set T)) := by
      have hs := Subgroup.relIndex_inf_mul_relIndex H K (normalizer (H : Set T))
      rw [inf_eq_left.mpr hKN, inf_eq_left.mpr hHK.le] at hs
      exact ⟨K.relIndex (normalizer (H : Set T)), by rw [← hs]⟩
    exact hdvd_K.trans hdvd_N

private lemma cyclic_sylow_bounds {T : Type} [Group T] [Fintype T]
    {H : Subgroup T} {p a : ℕ} (hp : p.Prime) (ha2 : 2 ≤ a) (hHcard : Nat.card H = p ^ a)
    (hsyl : ¬ p ∣ H.index)
    (hab : ∀ x y : H, x * y = y * x)
    (hNC2 : 2 ≤ (centralizer (H : Set T)).relIndex (normalizer (H : Set T)))
    (hcyc : IsCyclic H) :
    p ≠ 2 ∧ (centralizer (H : Set T)).relIndex (normalizer (H : Set T)) ∣ p - 1 := by
  let N := normalizer (H : Set T)
  let C := centralizer (H : Set T)
  let φ : N →* MulAut H :=
    { toFun := fun n =>
        { toFun := fun x => ⟨n.1 * x.1 * n.1⁻¹, (Subgroup.mem_normalizer_iff.mp n.2 x.1).mp x.2⟩
          invFun := fun x => ⟨n.1⁻¹ * x.1 * n.1, by
            have := (Subgroup.mem_normalizer_iff.mp (N.inv_mem n.2) x.1).mp x.2
            simpa [mul_assoc] using this⟩
          left_inv := fun x => Subtype.ext (by group)
          right_inv := fun x => Subtype.ext (by group)
          map_mul' := fun x y => Subtype.ext (by
            change n.1 * (x.1 * y.1) * n.1⁻¹ = (n.1 * x.1 * n.1⁻¹) * (n.1 * y.1 * n.1⁻¹)
            group) }
      map_one' := by ext x; simp
      map_mul' := fun m n => by ext x; simp [mul_assoc] }
  have hker : φ.ker = C.subgroupOf N := by
    ext n
    change φ n = 1 ↔ n.1 ∈ C
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h x hx
      have hx' : n.1 * x * n.1⁻¹ = x := congrArg Subtype.val (MulEquiv.congr_fun h ⟨x, hx⟩)
      have := congrArg (· * n.1) hx'
      simpa [mul_assoc] using this.symm
    · intro h
      ext x
      change n.1 * x.1 * n.1⁻¹ = x.1
      rw [← h x.1 x.2, mul_inv_cancel_right]
  have hdvd_aut : C.relIndex N ∣ Nat.totient (Nat.card H) := by
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : orderOf g = Nat.card H := by
      rw [← Nat.card_zpowers, show zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x,
        Subgroup.card_top]
    set n := Nat.card H
    have : NeZero n := ⟨Nat.card_pos.ne'⟩
    have hpow_surj : ∀ x : H, ∃ k : ℕ, g ^ k = x := by
      intro x
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      refine ⟨(m % (n : ℤ)).toNat, ?_⟩
      have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      have hcast : ((m % (n : ℤ)).toNat : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hnn
      rw [← zpow_natCast, hcast, zpow_eq_zpow_iff_modEq, hord]
      exact Int.mod_modEq m n
    have hpow_mod : ∀ a b : ℕ, g ^ a = g ^ b ↔ (a : ZMod n) = (b : ZMod n) := by
      intro a b
      rw [pow_eq_pow_iff_modEq, hord, ZMod.natCast_eq_natCast_iff]
    let toZ : MulAut H → ZMod n := fun σ => ((Classical.choose (hpow_surj (σ g)) : ℕ) : ZMod n)
    have htoZ : ∀ σ : MulAut H, g ^ (toZ σ).val = σ g := by
      intro σ
      have hc := Classical.choose_spec (hpow_surj (σ g))
      rw [← hc, hpow_mod]
      exact ZMod.natCast_zmod_val _
    have htoZ_mul : ∀ σ τ : MulAut H, toZ (σ * τ) = toZ σ * toZ τ := by
      intro σ τ
      have h1 : g ^ (toZ (σ * τ)).val = g ^ ((toZ σ).val * (toZ τ).val) := by
        calc
          g ^ (toZ (σ * τ)).val = σ (τ g) := htoZ (σ * τ)
          _ = σ (g ^ (toZ τ).val) := by rw [htoZ τ]
          _ = (σ g) ^ (toZ τ).val := map_pow σ g _
          _ = (g ^ (toZ σ).val) ^ (toZ τ).val := by rw [htoZ σ]
          _ = g ^ ((toZ σ).val * (toZ τ).val) := (pow_mul g _ _).symm
      rw [hpow_mod] at h1
      simpa [ZMod.natCast_zmod_val, Nat.cast_mul] using h1
    have htoZ_one : toZ 1 = 1 := by
      have h1 : g ^ (toZ 1).val = g ^ 1 := by simpa using htoZ 1
      rw [hpow_mod] at h1
      simpa [ZMod.natCast_zmod_val] using h1
    let ψ : MulAut H →* (ZMod n)ˣ :=
      { toFun := fun σ =>
          { val := toZ σ
            inv := toZ σ⁻¹
            val_inv := by rw [← htoZ_mul, mul_inv_cancel, htoZ_one]
            inv_val := by rw [← htoZ_mul, inv_mul_cancel, htoZ_one] }
        map_one' := Units.ext htoZ_one
        map_mul' := fun σ τ => Units.ext (htoZ_mul σ τ) }
    have hψ_inj : Function.Injective ψ := by
      intro σ τ heq
      have hg_eq : σ g = τ g := by
        have hv : toZ σ = toZ τ := congrArg Units.val heq
        rw [← htoZ σ, ← htoZ τ, hv]
      ext x
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      rw [map_zpow, map_zpow, hg_eq]
    have hker2 : (ψ.comp φ).ker = C.subgroupOf N := by
      rw [← hker]
      ext x
      change ψ (φ x) = 1 ↔ φ x = 1
      exact ⟨fun h => hψ_inj (by simpa using h), fun h => by simp [h]⟩
    have hcard_q : Nat.card (N ⧸ (ψ.comp φ).ker) = C.relIndex N := by
      rw [hker2]; rfl
    have heq : Nat.card (N ⧸ (ψ.comp φ).ker) = Nat.card (ψ.comp φ).range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (ψ.comp φ)).toEquiv
    rw [← hcard_q, heq]
    have hd : Nat.card (ψ.comp φ).range ∣ Nat.card (ZMod n)ˣ :=
      Subgroup.card_subgroup_dvd_card (ψ.comp φ).range
    rwa [Nat.card_eq_fintype_card (α := (ZMod n)ˣ), ZMod.card_units_eq_totient] at hd
  have htot : Nat.totient (Nat.card H) = p ^ (a - 1) * (p - 1) := by
    rw [hHcard, Nat.totient_prime_pow hp (by omega)]
  have hndvd : ¬ p ∣ C.relIndex N := by
    have hHC : H ≤ C := fun x hx => Subgroup.mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (hab ⟨y, hy⟩ ⟨x, hx⟩)
    have hCN : C ≤ N := Subgroup.centralizer_le_normalizer (H : Set T)
    have hd1 : C.relIndex N ∣ H.relIndex N := by
      have hs := Subgroup.relIndex_inf_mul_relIndex H C N
      rw [inf_eq_left.mpr hCN, inf_eq_left.mpr hHC] at hs
      exact ⟨H.relIndex C, by rw [← hs, mul_comm]⟩
    have hd2 : H.relIndex N ∣ H.index := by
      have hs := Subgroup.relIndex_mul_index (H := H) (K := N) Subgroup.le_normalizer
      exact ⟨N.index, by rw [← hs]⟩
    exact fun hp' => hsyl (hp'.trans (hd1.trans hd2))
  have hcop : Nat.Coprime (C.relIndex N) (p ^ (a - 1)) :=
    ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right (a - 1)
  have hdvd_pm1 : C.relIndex N ∣ p - 1 := by
    rw [htot] at hdvd_aut
    exact hcop.dvd_of_dvd_mul_left hdvd_aut
  refine ⟨?_, hdvd_pm1⟩
  intro hp2
  subst hp2
  have hdvd1 : C.relIndex N ∣ 1 := by simpa using hdvd_pm1
  have h1 : C.relIndex N = 1 := Nat.eq_one_of_dvd_one hdvd1
  change 2 ≤ C.relIndex N at hNC2
  omega

private lemma ti_sylow_structural_bounds_h2 {T : Type} [Group T] [Fintype T] [IsSimpleGroup T]
    {H : Subgroup T} (hnt : H ≠ ⊤) (hposH : 1 < Nat.card H)
    {p a : ℕ} (hp : p.Prime) (ha2 : 2 ≤ a) (hHcard : Nat.card H = p ^ a)
    (hpg : IsPGroup p H) (hsyl : ¬ p ∣ H.index)
    (hge3 : Nat.card H ^ 3 ≤ Nat.card T)
    (helt : H.relIndex (normalizer (H : Set T)) < (normalizer (H : Set T)).index)
    (hTI : ∀ g : T, g ∉ normalizer (H : Set T) → ∀ x ∈ H, g * x * g⁻¹ ∈ H → x = 1) :
    ∃ k : ℕ, 2 ≤ k ∧ (normalizer (H : Set T)).index = k * Nat.card H + 1 ∧
      Nat.card H ≤ k * H.relIndex (normalizer (H : Set T)) ∧
      H.relIndex (normalizer (H : Set T)) < k * Nat.card H := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let N := normalizer (H : Set T)
  let X := T ⧸ N
  let X' := {q : X // q ≠ ((1 : T) : X)}
  have hN_ne_top : N ≠ ⊤ := by
    intro htop
    have hHn : H.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hHn with hbot | htopH
    · rw [hbot, Subgroup.card_bot] at hposH; omega
    · exact hnt htopH
  have hidx_gt1 : 1 < N.index := by
    by_contra hle
    have hpos : 0 < N.index := Nat.pos_of_ne_zero fun h0 => by
      have := N.index_mul_card; rw [h0, zero_mul] at this; exact Nat.card_pos.ne' this.symm
    have : N.index = 1 := by omega
    exact hN_ne_top (Subgroup.index_eq_one.mp this)
  have hH_syl_N : ¬ p ∣ (H.subgroupOf N).index := by
    have hdvd : (H.subgroupOf N).index ∣ H.index := by
      have hs := Subgroup.relIndex_mul_index (H := H) (K := N) Subgroup.le_normalizer
      exact ⟨N.index, by rw [← hs]; rfl⟩
    exact fun hp' => hsyl (hp'.trans hdvd)
  have hH_norm_N : (H.subgroupOf N).Normal := by
    constructor
    intro ⟨h, hh⟩ hmem ⟨n, hn⟩
    exact (Subgroup.mem_normalizer_iff.mp hn h).mp hmem
  let PN : Sylow p N := Sylow.ofCard (H.subgroupOf N) (by
    have hcard_eq : Nat.card (H.subgroupOf N) = Nat.card H := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, Subgroup.le_normalizer x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hN : Nat.card N = p ^ a * (H.subgroupOf N).index := by
      rw [← (H.subgroupOf N).index_mul_card, hcard_eq, hHcard, mul_comm]
    have hidxNpos : 0 < (H.subgroupOf N).index := Nat.pos_of_ne_zero fun h0 => by
      have := (H.subgroupOf N).index_mul_card; rw [h0, zero_mul] at this; exact Nat.card_pos.ne' this.symm
    rw [hcard_eq, hHcard, hN, Nat.factorization_mul (pow_pos hp.pos a).ne' hidxNpos.ne',
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hH_syl_N, add_zero])
  have hH_smul_X' : ∀ (h : H) (q : X'), h.1 • q.1 ≠ ((1 : T) : X) := by
    intro h q heq
    have h1 : h.1 ∈ N := Subgroup.le_normalizer h.2
    have h2 : q.1 = ((1 : T) : X) := by
      have := congrArg (h.1⁻¹ • ·) heq
      have hinv1 : h.1⁻¹ • ((1 : T) : X) = ((1 : T) : X) :=
        QuotientGroup.eq.mpr (by simpa using h1)
      simpa [inv_smul_smul, hinv1] using this
    exact q.2 h2
  let : MulAction H X' :=
    { smul := fun h q => ⟨h.1 • q.1, hH_smul_X' h q⟩
      one_smul := fun q => Subtype.ext (one_smul T q.1)
      mul_smul := fun a b q => Subtype.ext (mul_smul a.1 b.1 q.1) }
  have hfree : ∀ (h : H) (q : X'), h • q = q → h = 1 := by
    intro h q hfix
    have hfix' : h.1 • q.1 = q.1 := congrArg Subtype.val hfix
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q.1
    have hgN : g ∉ N := fun hmem => q.2 (by
      rw [← hg]; exact QuotientGroup.eq.mpr (by simpa using N.inv_mem hmem))
    have hconjN : g⁻¹ * h.1 * g ∈ N := by
      rw [← hg] at hfix'
      simpa [mul_assoc] using N.inv_mem (QuotientGroup.eq.mp hfix')
    let Q : Subgroup N := zpowers (⟨g⁻¹ * h.1 * g, hconjN⟩ : N)
    have hQpg : IsPGroup p Q := by
      obtain ⟨m, hm⟩ := hpg.exists_orderOf_eq_pow h
      have hord : orderOf (⟨g⁻¹ * h.1 * g, hconjN⟩ : N) = p ^ m := by
        rw [Subgroup.orderOf_mk]
        have h1 : orderOf (g⁻¹ * h.1 * g) = orderOf h.1 := by
          simpa [MulAut.conj_apply, mul_assoc] using
            orderOf_injective (MulAut.conj g⁻¹).toMonoidHom (MulAut.conj g⁻¹).injective h.1
        have h2 : orderOf h.1 = orderOf h := (Subgroup.orderOf_mk h.1 h.2).symm
        rw [h1, h2, hm]
      exact IsPGroup.of_card (by rw [Nat.card_zpowers, hord])
    obtain ⟨R, hQR⟩ := hQpg.exists_le_sylow
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N PN R
    have hR_eq : R = PN := by
      rw [← hn]
      have : PN.Normal := hH_norm_N
      exact Sylow.smul_eq_of_normal (g := n) (P := PN)
    have hconjH : g⁻¹ * h.1 * g ∈ H := by
      have hmemR : (⟨g⁻¹ * h.1 * g, hconjN⟩ : N) ∈ (R : Subgroup N) := hQR (mem_zpowers _)
      rw [hR_eq] at hmemR
      exact hmemR
    have hh1 : h.1 = 1 := hTI g⁻¹ (fun hm => hgN (by simpa using N.inv_mem hm)) h.1 h.2 (by simpa using hconjH)
    exact Subtype.ext hh1
  have hcardX' : Nat.card X' = N.index - 1 := by
    have hX : Nat.card X = N.index := rfl
    have h1 : (univ.filter fun q : X => q ≠ ((1 : T) : X)) = univ.erase ((1 : T) : X) := by
      ext q; simp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h1, card_erase_of_mem (mem_univ _),
      card_univ, ← Nat.card_eq_fintype_card, hX]
  have hdvd : Nat.card H ∣ (N.index - 1) := by
    rw [← hcardX', Nat.card_eq_fintype_card (α := X'), Nat.card_eq_fintype_card (α := H)]
    let s := MulAction.orbitRel H X'
    let π : X' → Quotient s := Quotient.mk s
    have hsum : Fintype.card X' = ∑ o : Quotient s, (univ.filter fun q : X' => π q = o).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (fun q _ => mem_univ (π q))
    rw [hsum]
    have hfib : ∀ o : Quotient s, (univ.filter fun q : X' => π q = o).card = Nat.card H := by
      intro o
      let f : H → {q : X' // π q = o} := fun h =>
        ⟨h • o.out, (Quotient.sound (show s (h • o.out) o.out from ⟨h, rfl⟩)).trans (Quotient.out_eq o)⟩
      have hbij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · intro h1 h2 heq
          have hsm : h1 • o.out = h2 • o.out := congrArg Subtype.val heq
          have hfix : (h2⁻¹ * h1) • o.out = o.out := by
            rw [mul_smul, hsm, inv_smul_smul]
          exact (eq_of_inv_mul_eq_one (hfree _ _ hfix)).symm
        · rintro ⟨q, hq⟩
          have hrel : s q o.out := Quotient.exact (hq.trans (Quotient.out_eq o).symm)
          obtain ⟨h, hh⟩ := hrel
          exact ⟨h, Subtype.ext hh⟩
      have hc := Fintype.card_of_bijective hbij
      rw [← Fintype.card_subtype, ← hc, Nat.card_eq_fintype_card]
    simp_rw [hfib, sum_const, card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card (α := H)]
    exact dvd_mul_left _ _
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hk; omega
  have hidx_eq : N.index = k * Nat.card H + 1 := by
    rw [mul_comm, ← hk]; omega
  have hmul : Nat.card H * H.relIndex N = Nat.card N := by
    have hs := Subgroup.relIndex_inf_mul_relIndex (⊥ : Subgroup T) H N
    rw [bot_inf_eq, inf_eq_left.mpr Subgroup.le_normalizer, Subgroup.relIndex_bot_left,
      Subgroup.relIndex_bot_left] at hs
    exact hs
  have hT : Nat.card T = N.index * Nat.card N := N.index_mul_card.symm
  have hke_ge : Nat.card H ≤ k * H.relIndex N := by
    have hsq : Nat.card H ^ 2 ≤ (k * Nat.card H + 1) * H.relIndex N := by
      have h1 : Nat.card H ^ 3 ≤ (k * Nat.card H + 1) * H.relIndex N * Nat.card H := by
        calc
          Nat.card H ^ 3 ≤ Nat.card T := hge3
          _ = N.index * Nat.card N := hT
          _ = (k * Nat.card H + 1) * H.relIndex N * Nat.card H := by rw [hidx_eq, ← hmul]; ring
      exact Nat.le_of_mul_le_mul_right (show Nat.card H ^ 2 * Nat.card H ≤
        (k * Nat.card H + 1) * H.relIndex N * Nat.card H by rw [← pow_succ]; exact h1)
        Nat.card_pos
    by_contra hlt
    have h1 : k * H.relIndex N ≤ Nat.card H - 1 := by omega
    have h2 : H.relIndex N ≤ Nat.card H - 1 := by
      exact le_trans (Nat.le_mul_of_pos_left _ hkpos) h1
    have h3 : (k * Nat.card H + 1) * H.relIndex N ≤ (Nat.card H - 1) * Nat.card H + (Nat.card H - 1) := by
      calc
        (k * Nat.card H + 1) * H.relIndex N
            = (k * H.relIndex N) * Nat.card H + H.relIndex N := by ring
        _ ≤ (Nat.card H - 1) * Nat.card H + (Nat.card H - 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2
    have h4 : (Nat.card H - 1) * Nat.card H + (Nat.card H - 1) < Nat.card H ^ 2 := by
      have hsub : (Nat.card H - 1) * Nat.card H + Nat.card H = Nat.card H ^ 2 := by
        have : (Nat.card H - 1) + 1 = Nat.card H := by omega
        calc
          (Nat.card H - 1) * Nat.card H + Nat.card H = ((Nat.card H - 1) + 1) * Nat.card H := by ring
          _ = Nat.card H ^ 2 := by rw [this, sq]
      omega
    omega
  have he_lt_kH : H.relIndex N < k * Nat.card H := by
    have hle : H.relIndex N ≤ k * Nat.card H := by
      change H.relIndex N < N.index at helt
      rw [hidx_eq] at helt; omega
    have hne : H.relIndex N ≠ k * Nat.card H := by
      intro heq
      have hpdvd_e : p ∣ H.relIndex N := by
        rw [heq, hHcard]
        exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega : a ≠ 0)) k
      have hdvd_idx : H.relIndex N ∣ H.index := by
        have hs := Subgroup.relIndex_mul_index (H := H) (K := N) Subgroup.le_normalizer
        exact ⟨N.index, by rw [← hs]⟩
      exact hsyl (hpdvd_e.trans hdvd_idx)
    omega
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    simp only [one_mul] at hke_ge he_lt_kH
    omega
  exact ⟨k, hk2, hidx_eq, hke_ge, he_lt_kH⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2403_17783_R3_H1_R1_H1_R1.H2 := by
  unfold OMA.R_arxiv_2403_17783_R3_H1_R1_H1_R1.H2
  intro h1 h2 h3 h4 T _ _ _ hna H ht hi hpf hsq hab hcert ⟨p, hp, hpg⟩ hge3
  have hnt : ∃ h ∈ H, h ≠ 1 := by
    obtain ⟨h, hh, hne⟩ := hi
    exact ⟨h, hh, fun he => hne (by simp [he])⟩
  obtain ⟨a, ha2, hHcard⟩ := card_p_sq_of_hpf hp hpg hi hpf
  have hposH : 1 < Nat.card H := by
    rw [hHcard]
    have : 2 ≤ p := hp.two_le
    calc
      1 < 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left this 2
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
  by_cases hwc : ∃ (w : T → ℝ) (M : ℝ), w 1 = 0 ∧ (∀ t, 0 ≤ w t) ∧
      (∀ x y, w (x * y) = w (y * x)) ∧ (∀ x, w x⁻¹ = w x) ∧
      (∀ h ∈ H, h ≠ 1 → 1 ≤ w h) ∧ 0 ≤ M ∧
      (∀ h ∈ H, h ≠ 1 → (∑ t : T, w t * w (t * h)) ≤ M) ∧
      (M / 2 + Real.sqrt ((∑ t : T, w t ^ 2) + M ^ 2 / 4) + 1) ^ 2 ≤
        (Nat.card T : ℝ) * Nat.card H
  · exact weighted_conv_cert_solves hnt hwc
  have helt : H.relIndex (normalizer (H : Set T)) < (normalizer (H : Set T)).index := by
    by_contra hge
    push Not at hge
    exact hwc (normalizer_large_solves_sharp ht hnt hge)
  rcases sylow_or_dvd_relIndex_normalizer_sharp ht hnt hp hpg with ⟨hsyl, hNC2⟩ | hdvd
  · have hcyc_bd : IsCyclic H →
        p ≠ 2 ∧ (centralizer (H : Set T)).relIndex (normalizer (H : Set T)) ∣ p - 1 :=
      cyclic_sylow_bounds hp ha2 hHcard hsyl hab hNC2
    by_cases hTI : ∀ g : T, g ∉ normalizer (H : Set T) → ∀ x ∈ H, g * x * g⁻¹ ∈ H → x = 1
    · obtain ⟨k, hk2, hidx, hke, hek⟩ :=
        ti_sylow_structural_bounds_h2 ht hposH hp ha2 hHcard hpg hsyl hge3 helt hTI
      exact h1 T hna H ht hi hpf hsq hab hcert hwc
        ⟨p, a, hp, ha2, hHcard, hsyl, hcyc_bd⟩ hge3 hNC2 helt hTI ⟨k, hk2, hidx, hke, hek⟩
    · push Not at hTI
      obtain ⟨g, hg, x, hx, hgx, hne⟩ := hTI
      exact h2 T hna H ht hi hpf hsq hab hcert hwc
        ⟨p, a, hp, ha2, hHcard, hsyl, hcyc_bd⟩ hge3 hNC2 helt ⟨g, hg, x, hx, hne, hgx⟩
  · by_cases hTI : ∀ g : T, g ∉ normalizer (H : Set T) → ∀ x ∈ H, g * x * g⁻¹ ∈ H → x = 1
    · exact h3 T hna H ht hi hpf hsq hab hcert hwc ⟨p, a, hp, ha2, hHcard, hdvd⟩ hge3 helt hTI
    · push Not at hTI
      obtain ⟨g, hg, x, hx, hgx, hne⟩ := hTI
      exact h4 T hna H ht hi hpf hsq hab hcert hwc ⟨p, a, hp, ha2, hHcard, hdvd⟩ hge3 helt
        ⟨g, hg, x, hx, hne, hgx⟩

end OMA.R_arxiv_2403_17783_R3_H1_R1_H1_R1_H2_R1
