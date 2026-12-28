import OMAStatements.S_mo_459343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_459343.main := by
  intro a b c ha hb hc hab k
  obtain ⟨u, v, h⟩ := Nat.isCoprime_iff_coprime.2 hab
  let X : ℕ → ℤ := fun j => c * u + b * (|c * u| + |c * v| + 1 + j)
  let Y : ℕ → ℤ := fun j => a * (|c * u| + |c * v| + 1 + j) - c * v
  have hX (j : ℕ) : 0 < X j ∧ 0 < Y j := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have := abs_nonneg ((c : ℤ) * u)
    have := abs_nonneg ((c : ℤ) * v)
    have := neg_abs_le ((c : ℤ) * u)
    have := le_abs_self ((c : ℤ) * v)
    have : (0 : ℤ) ≤ j := by positivity
    dsimp only [X, Y]
    constructor <;> nlinarith
  have hN : ∏ j ∈ Finset.range k, (X j).toNat * (Y j).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => by have := hX j; simp; omega
  refine ⟨_, Nat.pos_of_ne_zero hN, (Finset.card_range k).symm.le.trans
    (Finset.card_le_card_of_injOn (fun j => ((X j).toNat, (Y j).toNat)) (fun j hj => ?_) fun i _ j _ e => ?_)⟩
  · have := Finset.dvd_prod_of_mem (fun j => (X j).toNat * (Y j).toNat) hj
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Nat.mem_divisors.2 ⟨(dvd_mul_right _ _).trans this, hN⟩,
      Nat.mem_divisors.2 ⟨(dvd_mul_left _ _).trans this, hN⟩⟩, ?_⟩
    dsimp only
    rw [Int.toNat_of_nonneg (hX j).1.le, Int.toNat_of_nonneg (hX j).2.le]
    linear_combination (c : ℤ) * h
  · have := congrArg ((↑) : ℕ → ℤ) (Prod.mk.inj e).1
    rw [Int.toNat_of_nonneg (hX i).1.le, Int.toNat_of_nonneg (hX j).1.le] at this
    simpa [X, hb.ne'] using this
