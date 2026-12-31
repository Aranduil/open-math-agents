import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H2_R2
import Mathlib.Tactic

/-!
# Splitting small-prime digit obstructions by exponent threshold

For any threshold `r ≥ 3`, split primes `y < p` with `p ^ 3 ≤ 2 * n` into the
mid-range `p ^ 3 ≤ 2 * n < p ^ r` (where the cofactor digit condition only
constrains the first `r` places) and the small-prime tail `p ^ r ≤ 2 * n`.

* `H1`: `kept` occupies a positive fraction of `range X`.
* `H2`: removing mid-range primes with the finite-digit (`e < r`) obstruction
  loses at most a polynomial factor `C * r ^ d` in `r`.
* `H3`: the small-prime tail `p ^ r ≤ 2 * n` covers at most `B * (3 / 5) ^ r`
  of `range X`, decoupled from `smooth` and `quadratic`.

Choosing `r` large enough that `(5 / 3) ^ r` beats the polynomial loss in `r`
yields a positive surviving fraction of `kept`.
-/

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R1.H2.R2.H2.R1 of step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R1.H2.R2.H2
-- Credit: @Carson1903

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H2_R2_H2_R1

open Finset
open scoped Classical

/-- `kept` has positive density in `range X`. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ A Y : ℕ, 0 < A ∧ ∀ y ≥ Y, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
    let quadratic := fun (t : ℕ) =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∃ p i a b : ℕ, p.Prime ∧ y < p ∧ i ≤ k ∧ 2 * n < p ^ 3 ∧
        n - i = p * (a * p + b) ∧ 0 < a ∧ 2 * a < p ∧ 2 * b < p ∧
        ((∃ c : ℕ, b ^ 2 = 4 * a * (i + 1) + c ^ 2) ∨
          y < b ^ 2 - 4 * a * (i + 1) ∨ y < 4 * (4 * a * (i + 1) - b ^ 2) - 1)
    let kept := smooth.filter fun t => ¬ quadratic t
    X ≤ A * kept.card

/-- Avoiding mid-range primes `p ^ 3 ≤ 2 * n < p ^ r` with low digits (`e < r`)
retains at least an inverse-polynomial fraction in `r` of `kept`. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ C d Y : ℕ, 0 < C ∧ ∀ r : ℕ, 3 ≤ r → ∀ y ≥ Y, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
    let quadratic := fun (t : ℕ) =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∃ p i a b : ℕ, p.Prime ∧ y < p ∧ i ≤ k ∧ 2 * n < p ^ 3 ∧
        n - i = p * (a * p + b) ∧ 0 < a ∧ 2 * a < p ∧ 2 * b < p ∧
        ((∃ c : ℕ, b ^ 2 = 4 * a * (i + 1) + c ^ 2) ∨
          y < b ^ 2 - 4 * a * (i + 1) ∨ y < 4 * (4 * a * (i + 1) - b ^ 2) - 1)
    let kept := smooth.filter fun t => ¬ quadratic t
    let midPrime := fun (t : ℕ) =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 3 ≤ 2 * n ∧ 2 * n < p ^ r ∧
        (∃ i ≤ k, p ∣ n - i) ∧ ∀ e < r, 2 * ((n / p) % p ^ e) < p ^ e
    kept.card ≤ C * r ^ d * (kept.filter fun t => ¬ midPrime t).card

/-- The small-prime tail `p ^ r ≤ 2 * n` has density decaying like `(3 / 5) ^ r`
across `range X`. -/
def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ B Y : ℕ, ∀ r : ℕ, 3 ≤ r → ∀ y ≥ Y, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let tinyPrime := fun (t : ℕ) =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ r ≤ 2 * n ∧
        (∃ i ≤ k, p ∣ n - i) ∧ ∀ e : ℕ, 2 * ((n / p) % p ^ e) < p ^ e
    5 ^ r * ((range X).filter tinyPrime).card ≤ B * 3 ^ r * X

lemma two_pow_beats_poly : ∀ d C : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, C * m ^ d ≤ 2 ^ m := by
  intro d
  induction d with
  | zero =>
    intro C
    refine ⟨C, fun m hm => ?_⟩
    simp only [pow_zero, mul_one]
    exact hm.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  | succ d ih =>
    intro C
    obtain ⟨n₀, hn₀⟩ := ih (C * 3 ^ (d + 1))
    refine ⟨max 2 (2 * n₀), fun m hm => ?_⟩
    set n := m / 2
    have hn1 : 1 ≤ n := by omega
    have hnn₀ : n₀ ≤ n := by omega
    have hm3 : m ≤ 3 * n := by omega
    have h2n : 2 * n ≤ m := by omega
    have hpow : m ^ (d + 1) ≤ (3 * n) ^ (d + 1) := Nat.pow_le_pow_left hm3 (d + 1)
    have h1 : C * 3 ^ (d + 1) * n ^ d ≤ 2 ^ n := hn₀ n hnn₀
    have h2 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    calc
      C * m ^ (d + 1) ≤ C * (3 * n) ^ (d + 1) := Nat.mul_le_mul_left C hpow
      _ = (C * 3 ^ (d + 1) * n ^ d) * n := by ring
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h1 h2
      _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) h2n

lemma exists_exp_beats_poly (M d : ℕ) : ∃ r : ℕ, 3 ≤ r ∧ M * r ^ d * 3 ^ r ≤ 5 ^ r := by
  obtain ⟨m₀, hm₀⟩ := two_pow_beats_poly d (M * 2 ^ d)
  let m := max 2 m₀
  refine ⟨2 * m, by omega, ?_⟩
  have hm : (M * 2 ^ d) * m ^ d ≤ 2 ^ m := hm₀ m (le_max_right _ _)
  have h1 : M * (2 * m) ^ d ≤ 2 ^ m := by
    calc
      M * (2 * m) ^ d = (M * 2 ^ d) * m ^ d := by ring
      _ ≤ 2 ^ m := hm
  calc
    M * (2 * m) ^ d * 3 ^ (2 * m) ≤ 2 ^ m * 3 ^ (2 * m) :=
      Nat.mul_le_mul_right _ h1
    _ = 18 ^ m := by
      rw [pow_mul]
      norm_num
      rw [← mul_pow]
      norm_num
    _ ≤ 25 ^ m := Nat.pow_le_pow_left (by decide : 18 ≤ 25) m
    _ = 5 ^ (2 * m) := by
      rw [pow_mul]
      norm_num

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H2_R2.H2 := by
  intro h1 h2 h3 k hk
  obtain ⟨A, Y₁, hA, h1k⟩ := h1 k hk
  obtain ⟨C₀, d, Y₂, hC₀, h2k⟩ := h2 k hk
  obtain ⟨B, Y₃, h3k⟩ := h3 k hk
  obtain ⟨r, hr, hdom⟩ := exists_exp_beats_poly (2 * A * C₀ * B) d
  refine ⟨2 * C₀ * r ^ d, max Y₁ (max Y₂ Y₃), ?_⟩
  intro y hy
  obtain ⟨X₁, hX₁⟩ := h1k y (le_trans (le_max_left _ _) hy)
  obtain ⟨X₂, hX₂⟩ := h2k r hr y (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy)
  obtain ⟨X₃, hX₃⟩ := h3k r hr y (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy)
  refine ⟨max X₁ (max X₂ X₃), ?_⟩
  intro X hX
  let smooth := (range X).filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
  let quadratic := fun (t : ℕ) =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p i a b : ℕ, p.Prime ∧ y < p ∧ i ≤ k ∧ 2 * n < p ^ 3 ∧
      n - i = p * (a * p + b) ∧ 0 < a ∧ 2 * a < p ∧ 2 * b < p ∧
      ((∃ c : ℕ, b ^ 2 = 4 * a * (i + 1) + c ^ 2) ∨
        y < b ^ 2 - 4 * a * (i + 1) ∨ y < 4 * (4 * a * (i + 1) - b ^ 2) - 1)
  let kept := smooth.filter fun t => ¬ quadratic t
  let midPrime := fun (t : ℕ) =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 3 ≤ 2 * n ∧ 2 * n < p ^ r ∧
      (∃ i ≤ k, p ∣ n - i) ∧ ∀ e < r, 2 * ((n / p) % p ^ e) < p ^ e
  let tinyPrime := fun (t : ℕ) =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ r ≤ 2 * n ∧
      (∃ i ≤ k, p ∣ n - i) ∧ ∀ e : ℕ, 2 * ((n / p) % p ^ e) < p ^ e
  let lowerPrime := fun (t : ℕ) =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 3 ≤ 2 * n ∧
      (∃ i ≤ k, p ∣ n - i) ∧ ∀ e : ℕ, 2 * ((n / p) % p ^ e) < p ^ e
  let M := kept.filter fun t => ¬ midPrime t
  let T := (range X).filter tinyPrime
  let G := kept.filter fun t => ¬ lowerPrime t
  change kept.card ≤ (2 * C₀ * r ^ d) * G.card
  have hd1 : X ≤ A * kept.card := hX₁ X (le_trans (le_max_left _ _) hX)
  have hd2 : kept.card ≤ C₀ * r ^ d * M.card :=
    hX₂ X (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX)
  have hd3 : 5 ^ r * T.card ≤ B * 3 ^ r * X :=
    hX₃ X (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX)
  have hXM : X ≤ A * C₀ * r ^ d * M.card := by
    calc
      X ≤ A * kept.card := hd1
      _ ≤ A * (C₀ * r ^ d * M.card) := Nat.mul_le_mul_left A hd2
      _ = A * C₀ * r ^ d * M.card := by ring
  have hpos1 : 0 < 5 ^ r := pow_pos (by decide : 0 < 5) r
  have hpos2 : 0 < A * C₀ * r ^ d := by
    have hrpos : 0 < r ^ d := pow_pos (by omega : 0 < r) d
    exact Nat.mul_pos (Nat.mul_pos hA hC₀) hrpos
  have hscaled : 5 ^ r * (A * C₀ * r ^ d) * (2 * T.card) ≤ 5 ^ r * (A * C₀ * r ^ d) * M.card := by
    calc
      5 ^ r * (A * C₀ * r ^ d) * (2 * T.card)
          = (2 * A * C₀ * r ^ d) * (5 ^ r * T.card) := by ring
      _ ≤ (2 * A * C₀ * r ^ d) * (B * 3 ^ r * X) := Nat.mul_le_mul_left _ hd3
      _ = (2 * A * C₀ * B * r ^ d * 3 ^ r) * X := by ring
      _ ≤ 5 ^ r * X := Nat.mul_le_mul_right X hdom
      _ ≤ 5 ^ r * (A * C₀ * r ^ d * M.card) := Nat.mul_le_mul_left _ hXM
      _ = 5 ^ r * (A * C₀ * r ^ d) * M.card := by ring
  have hTM : 2 * T.card ≤ M.card :=
    Nat.le_of_mul_le_mul_left hscaled (Nat.mul_pos hpos1 hpos2)
  have hsub : M \ T ⊆ G := by
    intro t ht
    obtain ⟨hM, hnotT⟩ := mem_sdiff.mp ht
    obtain ⟨hkept, hnotMid⟩ := mem_filter.mp hM
    refine mem_filter.mpr ⟨hkept, ?_⟩
    intro hlow
    obtain ⟨p, hp, hpy, hp3, hdiv, hdig⟩ := hlow
    let n := y.factorial ^ 2 * (t + 1) - 1
    by_cases hlt : 2 * n < p ^ r
    · exact hnotMid ⟨p, hp, hpy, hp3, hlt, hdiv, fun e _ => hdig e⟩
    · have hge : p ^ r ≤ 2 * n := by omega
      have hrange : t ∈ range X := (mem_filter.mp (mem_filter.mp hkept).1).1
      exact hnotT (mem_filter.mpr ⟨hrange, ⟨p, hp, hpy, hge, hdiv, hdig⟩⟩)
  have hMunion : M ⊆ (M \ T) ∪ T := by
    intro t ht
    by_cases htT : t ∈ T
    · exact mem_union_right _ htT
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ht, htT⟩)
  have hMcard : M.card ≤ G.card + T.card := by
    calc
      M.card ≤ ((M \ T) ∪ T).card := card_le_card hMunion
      _ ≤ (M \ T).card + T.card := card_union_le _ _
      _ ≤ G.card + T.card := Nat.add_le_add_right (card_le_card hsub) _
  have hMG : M.card ≤ 2 * G.card := by omega
  calc
    kept.card ≤ C₀ * r ^ d * M.card := hd2
    _ ≤ C₀ * r ^ d * (2 * G.card) := Nat.mul_le_mul_left _ hMG
    _ = (2 * C₀ * r ^ d) * G.card := by ring

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H2_R2_H2_R1
