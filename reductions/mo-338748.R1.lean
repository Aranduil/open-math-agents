import OMAStatements.S_mo_338748

-- Sun's crossing conjecture. Uses: #492097 (arc lengths), #749526 (residue sums).
-- Extend inversion to zero. For d(i,j) the residue of i-j, the mixed moment
-- ∑ d(i,j) d(u j,u i) counts inversions after an explicit centering correction.
-- The ratio t=i/j then separates the two nonzero coordinates.

namespace OMA.R_mo_338748_R1

open Finset OMA.S_mo_338748

/-- For an involution, total displacement is the sum of crossings, inversions
and transpositions. Here the two nonzero fixed points are 1 and p-1. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
  let u := inv p
  let s := range p
  (cr p : ℤ) +
      (∑ i ∈ s, ∑ j ∈ s, if i < j ∧ u j < u i then (1 : ℤ) else 0) +
      (((p - 3) / 2 : ℕ) : ℤ) =
    ∑ i ∈ s, |(i : ℤ) - u i|

/-- Group the mixed moment by t = i/j. Away from both axes and the diagonal,
x = i-j runs through the nonzero residues and x (1/j - 1/i) = t + 1/t - 2.
The diagonal contributes zero, and each axis contributes D(-1). -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
  let u := inv p
  let s := range p
  let d := fun i j : ℕ => (i : ℤ) - j + (if i < j then (p : ℤ) else 0)
  let D := fun a : ℤ => ∑ x ∈ s, (x : ℤ) * ((a * u x) % (p : ℤ))
  (∑ i ∈ s, ∑ j ∈ s, d i j * d (u j) (u i)) =
    2 * D (-1) + ∑ t ∈ Ico 1 p, D ((t : ℤ) + u t - 2)

/-- Purely arithmetic obstruction. Only one-dimensional inverse sums appear,
with the same weighted residue function D evaluated at different parameters. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
  let u := inv p
  let s := range p
  let D := fun a : ℤ => ∑ x ∈ s, (x : ℤ) * ((a * u x) % (p : ℤ))
  let A := ∑ i ∈ s, |(i : ℤ) - u i|
  let S := ∑ i ∈ s, (i : ℤ)
  let M := ∑ i ∈ s, (i : ℤ) * u i
  ¬ (p : ℤ) ^ 3 ∣
    (p : ℤ) ^ 2 * (A - (((p - 3) / 2 : ℕ) : ℤ)) - 2 * S ^ 2 + 2 * (p : ℤ) * M -
      (2 * D (-1) + ∑ t ∈ Ico 1 p, D ((t : ℤ) + u t - 2))

theorem sum_inverse (p : ℕ) (hp : p.Prime) (f : ℕ → ℤ) :
    (∑ i ∈ range p, f (inv p i)) = ∑ i ∈ range p, f i := by
  letI : Fact p.Prime := ⟨hp⟩
  have maps (i : ℕ) (_hi : i ∈ range p) : inv p i ∈ range p :=
    mem_range.mpr (ZMod.val_lt ((i : ZMod p)⁻¹))
  have twice (i : ℕ) (hi : i ∈ range p) : inv p (inv p i) = i := by
    unfold inv
    rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_natCast_of_lt (mem_range.mp hi)]
  exact Finset.sum_bij' (fun i _ => inv p i) (fun i _ => inv p i)
    maps maps twice twice (fun _ _ => rfl)

/-- Reflection j ↦ 2i-j modulo p interchanges the row and column at i. -/
theorem row_column (p i : ℕ) (hi : i < p) :
    let d := fun a b : ℕ => (a : ℤ) - b + (if a < b then (p : ℤ) else 0)
    (∑ j ∈ range p, d i j) = ∑ j ∈ range p, d j i := by
  let k := if 2*i < p then 2*i else 2*i-p
  have hk : k < p := by unfold k; split <;> omega
  have hk' : k = 2*i ∨ k + p = 2*i := by unfold k; split <;> omega
  let r := fun j : ℕ => if j ≤ k then k-j else k+p-j
  have maps (j : ℕ) (hj : j ∈ range p) : r j ∈ range p := by
    rw [mem_range] at hj ⊢
    unfold r
    split <;> omega
  have twice (j : ℕ) (hj : j ∈ range p) : r (r j) = j := by
    rw [mem_range] at hj
    dsimp only [r]
    split_ifs <;> omega
  dsimp only
  refine Finset.sum_bij' (fun j _ => r j) (fun j _ => r j) maps maps twice twice ?_
  intro j hj
  rw [mem_range] at hj
  dsimp only [r]
  split_ifs <;> omega

/-- Pairing against a difference of weights kills a balanced matrix. -/
theorem cancel (s : Finset ℕ) (w : ℕ → ℤ) (F : ℕ → ℕ → ℤ)
    (h : ∀ i ∈ s, (∑ j ∈ s, F i j) = ∑ j ∈ s, F j i) :
    (∑ i ∈ s, ∑ j ∈ s, (w i - w j) * F i j) = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, ← Finset.mul_sum, h i hi]

theorem difference_product (p : ℕ) (a b : ℕ → ℤ) :
    (∑ i ∈ range p, ∑ j ∈ range p, (a i - a j) * (b j - b i)) =
      2 * (∑ i ∈ range p, a i) * (∑ i ∈ range p, b i) -
        2 * (p : ℤ) * (∑ i ∈ range p, a i * b i) := by
  calc
    _ = ∑ i ∈ range p, ∑ j ∈ range p,
        (a i * b j - a i * b i - a j * b j + b i * a j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring

set_option maxHeartbeats 800000 in
/-- The factors p*[i<j] and p*[u(j)<u(i)] are the two carries. The linear
terms vanish separately on summing, leaving a cyclic moment and a covariance. -/
theorem carry_moment (p : ℕ) (hp : p.Prime) :
    let u := inv p
    let s := range p
    let d := fun i j : ℕ => (i : ℤ) - j + (if i < j then (p : ℤ) else 0)
    (p : ℤ) ^ 2 * (∑ i ∈ s, ∑ j ∈ s, if i < j ∧ u j < u i then (1 : ℤ) else 0) =
      (∑ i ∈ s, ∑ j ∈ s, d i j * d (u j) (u i)) +
      (2 * (∑ i ∈ s, (i : ℤ)) ^ 2 - 2 * (p : ℤ) * (∑ i ∈ s, (i : ℤ) * u i)) := by
  let s := range p
  let u := inv p
  let a := fun i : ℕ => (i : ℤ)
  let b := fun i : ℕ => (u i : ℤ)
  let d := fun i j : ℕ => (i : ℤ) - j + (if i < j then (p : ℤ) else 0)
  let e := fun i j : ℕ => d (u j) (u i)
  have hd (i : ℕ) (hi : i ∈ s) : (∑ j ∈ s, d i j) = ∑ j ∈ s, d j i :=
    row_column p i (mem_range.mp hi)
  have he (i : ℕ) (_hi : i ∈ s) : (∑ j ∈ s, e i j) = ∑ j ∈ s, e j i := by
    letI : Fact p.Prime := ⟨hp⟩
    calc
      _ = ∑ j ∈ s, d j (u i) := sum_inverse p hp (fun j => d j (u i))
      _ = ∑ j ∈ s, d (u i) j := (row_column p (u i) (ZMod.val_lt ((i : ZMod p)⁻¹))).symm
      _ = _ := (sum_inverse p hp (fun j => d (u i) j)).symm
  have hb : (∑ i ∈ s, b i) = ∑ i ∈ s, a i := sum_inverse p hp a
  have diff : (∑ i ∈ s, ∑ j ∈ s, (a i - a j) * (b j - b i)) =
      2 * (∑ i ∈ s, a i) * (∑ i ∈ s, b i) -
        2 * (p : ℤ) * (∑ i ∈ s, a i * b i) := difference_product p a b
  change (p : ℤ) ^ 2 * (∑ i ∈ s, ∑ j ∈ s, if i < j ∧ u j < u i then (1 : ℤ) else 0) =
    (∑ i ∈ s, ∑ j ∈ s, d i j * e i j) +
      (2 * (∑ i ∈ s, a i) ^ 2 - 2 * (p : ℤ) * (∑ i ∈ s, a i * b i))
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s,
        (d i j * e i j + (a i - a j) * (b j - b i) -
          (a i - a j) * e i j + (b i - b j) * d i j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (p : ℤ) ^ 2 * (if i < j ∧ u j < u i then (1 : ℤ) else 0) = _
      by_cases h : i < j <;> by_cases k : u j < u i <;>
        simp [a, b, e, d, h, k] <;> ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [cancel s a e he, cancel s b d hd, diff, hb]
      ring

theorem obstruction {p c k I T A W R S M : ℤ}
    (arc : c + I + T = A) (ratio : W = R)
    (carry : p ^ 2 * I = W + (2 * S ^ 2 - 2 * p * M)) (div : c = p * k) :
    p ^ 3 ∣ p ^ 2 * (A - T) - 2 * S ^ 2 + 2 * p * M - R := by
  refine ⟨k, ?_⟩
  rw [← arc, ← ratio, div]
  linear_combination carry

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_338748.main := by
  intro h₁ h₂ h₃ p hp h5 hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hk' : (cr p : ℤ) = (p : ℤ) * (k : ℤ) := by exact_mod_cast hk
  exact h₃ p hp h5 (obstruction (h₁ p hp h5) (h₂ p hp h5) (carry_moment p hp) hk')

end OMA.R_mo_338748_R1
