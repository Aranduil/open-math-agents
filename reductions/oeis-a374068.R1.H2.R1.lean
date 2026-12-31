import OMAReductions.R_oeis_a374068_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- OEIS A374068, step R1.H2. Compare two permutations by their band
-- multiplicities under one arrangement, without evaluating the swapped one.
namespace OMA.R_oeis_a374068_R1_H2_R1

open Finset OMA.S_oeis_a374068

-- Opposite occurrences cancel in pairs. A surplus of x has a quadratic
-- gain; a surplus of y has a loss bounded using just its first two cases.
def H1 : Prop :=
  ∀ x y a b : ℕ, 0 < x → x < y →
    let d := y - x
    let p := a - b
    let q := b - a
    let G := y^2 * (x*p + d*p.choose 2) + x^2 * d * (q-1)
    let L := x^2 * y * q
    (x*y)^2 * (x^a * y^b) + d * ((x^a * y^b) * G) ≤
      (x*y)^2 * (y^a * x^b) + d * ((x^a * y^b) * L)

-- Only survivors of the earlier product test need be compared. A survivor
-- is eliminated when another survivor beats it by the integer exchange test.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    let live := fun σ : Equiv.Perm (Fin n) =>
      Nat.card (derangements (Fin (n+1))) ^ n *
        (∏ i, ∏ j ∈ univ.erase i, toeplitz n σ j i) < (toeplitz n (Equiv.refl _)).permanent ^ n
    let weight := fun (A : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) (π : Equiv.Perm (Fin (n+1))) => ∏ i, A (π i) i
    let count := fun (A : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) (π : Equiv.Perm (Fin (n+1))) (x : ℕ) =>
      (univ.filter fun i => A (π i) i = x).card
    let surplus := fun (A : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) (π : Equiv.Perm (Fin (n+1))) (x y : ℕ) =>
      count A π x - count A π y
    let gain := fun (A : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) (x y : ℕ) => ∑ π : Equiv.Perm (Fin (n+1)),
      weight A π * (y^2 * (x * surplus A π x y + (y-x)*(surplus A π x y).choose 2)
        + x^2 * (y-x) * (surplus A π y x - 1))
    let loss := fun (A : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) (x y : ℕ) => ∑ π : Equiv.Perm (Fin (n+1)),
      weight A π * (x^2 * y * surplus A π y x)
    ∀ σ, live σ → σ ≠ Equiv.refl _ →
    (∀ τ, live τ → ∀ x y : ℕ, 0 < x → x < y →
      (∀ i j, toeplitz n σ i j = if toeplitz n τ i j = x then y
        else if toeplitz n τ i j = y then x else toeplitz n τ i j) →
      gain (toeplitz n τ) x y ≤ loss (toeplitz n τ) x y) →
    (toeplitz n (Equiv.refl _)).permanent ≤ (toeplitz n σ).permanent

-- Factor the product along a permutation into powers of x and y and
-- one common factor. Zero entries outside the two bands cause no problem.
lemma factor {ι : Type} [Fintype ι] (f g : ι → ℕ) {x y : ℕ} (h : x < y)
    (e : ∀ i, g i = if f i = x then y else if f i = y then x else f i) :
    let a := (univ.filter fun i => f i = x).card
    let b := (univ.filter fun i => f i = y).card
    ∃ r : ℕ, (∏ i, f i) = x^a * y^b * r ∧ (∏ i, g i) = y^a * x^b * r := by
  let rest := fun i => if f i = x ∨ f i = y then 1 else f i
  refine ⟨∏ i, rest i, ?_, ?_⟩
  · have eq (i : ι) : f i =
        (if f i = x then x else 1) * (if f i = y then y else 1) * rest i := by
      unfold rest
      split_ifs <;> (try simp only [mul_one, one_mul]) <;> omega
    calc
      _ = ∏ i, (if f i = x then x else 1) * (if f i = y then y else 1) * rest i :=
        prod_congr rfl fun i _ => eq i
      _ = _ := by simp only [prod_mul_distrib, ← prod_filter, prod_const]
  · have eq (i : ι) : g i =
        (if f i = x then y else 1) * (if f i = y then x else 1) * rest i := by
      rw [e]
      unfold rest
      split_ifs <;> (try simp only [mul_one, one_mul]) <;> omega
    calc
      _ = ∏ i, (if f i = x then y else 1) * (if f i = y then x else 1) * rest i :=
        prod_congr rfl fun i _ => eq i
      _ = _ := by simp only [prod_mul_distrib, ← prod_filter, prod_const]

-- The proof works over arbitrary finite natural-valued matrices.
lemma exchange (scalar : H1) {ι : Type} [Fintype ι] [DecidableEq ι] :
  let weight := fun (A : Matrix ι ι ℕ) (π : Equiv.Perm ι) => ∏ i, A (π i) i
  let count := fun (A : Matrix ι ι ℕ) (π : Equiv.Perm ι) (x : ℕ) =>
    (univ.filter fun i => A (π i) i = x).card
  let surplus := fun (A : Matrix ι ι ℕ) (π : Equiv.Perm ι) (x y : ℕ) =>
    count A π x - count A π y
  let gain := fun (A : Matrix ι ι ℕ) (x y : ℕ) => ∑ π : Equiv.Perm ι,
    weight A π * (y^2 * (x * surplus A π x y + (y-x)*(surplus A π x y).choose 2)
      + x^2 * (y-x) * (surplus A π y x - 1))
  let loss := fun (A : Matrix ι ι ℕ) (x y : ℕ) => ∑ π : Equiv.Perm ι,
    weight A π * (x^2 * y * surplus A π y x)
  ∀ (A B : Matrix ι ι ℕ) (x y : ℕ), 0 < x → x < y →
    (∀ i j, B i j = if A i j = x then y else if A i j = y then x else A i j) →
    loss A x y < gain A x y → A.permanent < B.permanent := by
  intro weight count surplus gain loss A B x y hx hy swap cert
  let d := y - x
  let G := fun π => y^2 * (x * surplus A π x y + d * (surplus A π x y).choose 2)
    + x^2 * d * (surplus A π y x - 1)
  let L := fun π => x^2 * y * surplus A π y x
  have term (π : Equiv.Perm ι) :
      (x*y)^2 * weight A π + d * (weight A π * G π) ≤
        (x*y)^2 * weight B π + d * (weight A π * L π) := by
    obtain ⟨r, ea, eb⟩ :=
      factor (fun i => A (π i) i) (fun i => B (π i) i) hy (fun i => swap _ _)
    change weight A π = x^(count A π x) * y^(count A π y) * r at ea
    change weight B π = y^(count A π x) * x^(count A π y) * r at eb
    rw [ea, eb]
    have h := scalar x y (count A π x) (count A π y) hx hy
    change (x*y)^2 * _ + d * (_ * G π) ≤ (x*y)^2 * _ + d * (_ * L π) at h
    convert Nat.mul_le_mul_right r h using 1 <;> ring
  have total := sum_le_sum (s := univ) (fun π _ => term π)
  simp only [sum_add_distrib, ← mul_sum] at total
  change (x*y)^2 * A.permanent + d * gain A x y ≤
    (x*y)^2 * B.permanent + d * loss A x y at total
  by_contra! h
  exact (not_lt_of_ge total) (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ h)
    (Nat.mul_lt_mul_of_pos_left cert (Nat.sub_pos_of_lt hy)))

theorem main : H1 → H2 → OMA.R_oeis_a374068_R1.H2 := by
  classical
  intro scalar residual n σ hn hs
  let live := fun τ : Equiv.Perm (Fin n) =>
    Nat.card (derangements (Fin (n+1))) ^ n *
      (∏ i, ∏ j ∈ univ.erase i, toeplitz n τ j i) < (toeplitz n (Equiv.refl _)).permanent ^ n
  let pool := univ.filter live
  have mem (τ) : τ ∈ pool ↔ live τ := by simp [pool]
  have hσ := (mem σ).mpr hs
  obtain ⟨s, h, best⟩ := exists_min_image pool (fun τ => (toeplitz n τ).permanent) ⟨σ, hσ⟩
  apply le_trans _ (best σ hσ)
  by_cases e : s = Equiv.refl _
  · rw [e]
  apply residual n hn s ((mem s).mp h) e
  intro τ hτ x y hx hy swap
  by_contra! hgt
  exact (not_lt_of_ge (best τ ((mem τ).mpr hτ)))
    (exchange scalar (toeplitz n τ) (toeplitz n s) x y hx hy swap hgt)

end OMA.R_oeis_a374068_R1_H2_R1
