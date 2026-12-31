import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1

/-!
Adjacent-rank switches for odd orders greater than 600.
Credit: @iKzN
Source: Xia, Gomes, Selman and Szeider, arXiv:2603.08322.
We build on the half-shift criterion cyclic_half in the merged R1.H2.R3 file.

A template pairs positions for ranks {0,1}, {2,3}, ..., with the lower rank
first in each pair. The largest rank is a singleton at position zero.
One binary variable per pair chooses its orientation. H2 uses only two
linear inequalities per half-shift once the template has been chosen.
The proof below computes the coefficients and removes the apparent
middle value of the window by a telescoping parity argument.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H2_R1

open Finset

-- Disjoint adjacent switches realize another permutation.
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → ∀ (σ : Fin n ≃ Fin n) (y : ℕ → ℤ),
    (∀ j, y j = 0 ∨ y j = 1) → y (n / 2) = 0 →
    ∃ τ : Fin n ≃ Fin n, ∀ i, ((τ i).val : ℤ) =
      (σ i).val + (1 - 2 * (((σ i).val % 2 : ℕ) : ℤ)) * y ((σ i).val / 2)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n % 6 = 1 →
    ∃ (σ : Fin n ≃ Fin n) (y : ℕ → ℤ),
      let a := fun i => ((σ i).val : ℤ)
      let b := fun i => (σ i).val / 2
      let d := fun i => 1 - 2 * (((σ i).val % 2 : ℕ) : ℤ)
      let u := fun j i => if b i = j then d i else 0
      let c := fun i k => if b i < b k then (-1 : ℤ) else if b k < b i then 1 else 0
      let K := ((n : ℤ) - 1) * (n + 2) / 3
      (∀ i, (σ i).val = n - 1 → i.val = 0) ∧
      (∀ i k, i < k → b i = b k → σ i < σ k) ∧
      (∀ j, y j = 0 ∨ y j = 1) ∧ y (n / 2) = 0 ∧
      ∀ t : Fin n, t.val ≠ 0 → 2 * t.val ≤ n →
        let D := ∑ i, |a i - a (i + t)|
        let A := fun j => ∑ i, c i (i + t) * (u j i - u j (i + t))
        |D + (∑ j ∈ range (n / 2), A j * y j) - (K + 1)| ≤ 1

-- Edges within a block keep their length. Other edges keep their sign.
lemma edge (r s : ℕ) (u v : ℤ)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (he : r / 2 = s / 2 → u = v) :
    let x := (1 - 2 * ((r % 2 : ℕ) : ℤ)) * u
    let y := (1 - 2 * ((s % 2 : ℕ) : ℤ)) * v
    |((r : ℤ) + x) - (s + y)| =
      |(r : ℤ) - s| + (if r / 2 < s / 2 then (-1 : ℤ)
        else if s / 2 < r / 2 then 1 else 0) * (x - y) := by
  dsimp only
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    split_ifs <;> simp only [mul_zero, mul_one, zero_mul, one_mul, neg_one_mul,
      abs_eq_max_neg] <;> omega

lemma shift_even {n : ℕ} (a : Fin n → ℤ) (t : Fin n) :
    Even (∑ i, |a i - a (i + t)|) := by
  have : NeZero n := ⟨by have := t.isLt; omega⟩
  have h (z : ℤ) : |z| = z + 2 * max (-z) 0 := by
    rw [abs_eq_max_neg]
    omega
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have e : ∑ i, a (i + t) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight t) a
  rw [e, sub_self, zero_add]
  exact even_two_mul _

lemma endpoints {n : ℕ} (hn : n % 6 = 1) (z : ℤ) (he : Even z)
    (h : |z - (((n : ℤ) - 1) * (n + 2) / 3 + 1)| ≤ 1) :
    z = ((n : ℤ) - 1) * (n + 2) / 3 ∨ z = ((n : ℤ) - 1) * (n + 2) / 3 + 2 := by
  have eq : ((n : ℤ) - 1) * (n + 2) = 6 * (↑(n / 6) * ((n : ℤ) + 2)) := by
    have e : (n : ℤ) - 1 = 6 * ↑(n / 6) := by omega
    rw [e, mul_assoc]
  obtain ⟨k, hk⟩ := he
  rw [abs_le] at h
  omega

-- Moving the sum over edges inside the sum over switches produces the
-- matrix of the binary problem. Position i uses only switch b i.
lemma collect {n m : ℕ} (a z d : Fin n → ℤ) (b : Fin n → ℕ)
    (c : Fin n → Fin n → ℤ) (y : ℕ → ℤ) (hb : ∀ i, b i ≤ m) (hm : y m = 0)
    (h : ∀ i k, |z i - z k| =
      |a i - a k| + c i k * (d i * y (b i) - d k * y (b k))) (t : Fin n) :
    let u := fun j i => if b i = j then d i else 0
    ∑ i, |z i - z (i + t)| = (∑ i, |a i - a (i + t)|) +
      ∑ j ∈ range m, (∑ i, c i (i + t) * (u j i - u j (i + t))) * y j := by
  intro u
  have one (i) : ∑ j ∈ range m, u j i * y j = d i * y (b i) := by
    rw [sum_eq_single (b i)]
    · simp [u]
    · intro j _ hj
      simp [u, Ne.symm hj]
    · intro hnot
      have hi := hb i
      rw [mem_range] at hnot
      rw [show b i = m by omega, hm, mul_zero]
  simp_rw [h, sum_add_distrib, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_assoc, sub_mul, ← mul_sum, sum_sub_distrib, one]

-- Ordering the pairs loses no anchored permutation. Applying the very
-- same switches again recovers the input point by point.
lemma canonical (h₁ : H1) {n : ℕ} (hn : n % 2 = 1) (τ : Fin n ≃ Fin n)
    (ht : ∀ i, (τ i).val = n - 1 → i.val = 0) :
    ∃ (σ : Fin n ≃ Fin n) (y : ℕ → ℤ),
      (∀ i, (σ i).val = n - 1 → i.val = 0) ∧
      (∀ i k, i < k → (σ i).val / 2 = (σ k).val / 2 → σ i < σ k) ∧
      (∀ j, y j = 0 ∨ y j = 1) ∧ y (n / 2) = 0 ∧
      ∀ i, ((τ i).val : ℤ) =
        (σ i).val + (1 - 2 * (((σ i).val % 2 : ℕ) : ℤ)) * y ((σ i).val / 2) := by
  classical
  let y := fun j : ℕ => if ∃ p q, p < q ∧ (τ p).val = 2*j+1 ∧ (τ q).val = 2*j
    then (1 : ℤ) else 0
  have hy (j) : y j = 0 ∨ y j = 1 := by unfold y; split <;> simp
  have hm : y (n / 2) = 0 := by
    apply if_neg
    rintro ⟨p, q, _, hp, _⟩
    have := (τ p).isLt
    omega
  obtain ⟨σ, hs⟩ := h₁ n hn τ y hy hm
  have hb (i) : (σ i).val / 2 = (τ i).val / 2 := by
    have h := hs i
    rcases hy ((τ i).val / 2) with e | e <;> rw [e] at h <;>
      simp only [mul_zero, mul_one] at h <;> omega
  refine ⟨σ, y, ?_, ?_, hy, hm, ?_⟩
  · intro i hi
    apply ht
    have h := hb i
    have := (τ i).isLt
    omega
  · intro i k hik he
    rw [hb, hb] at he
    have ne : (τ i).val ≠ (τ k).val := fun e => hik.ne (τ.injective (Fin.ext e))
    have a := hs i
    have b := hs k
    rw [← he] at b
    change (σ i).val < (σ k).val
    by_cases h : (τ i).val < (τ k).val
    · have h0 : y ((τ i).val / 2) = 0 := by
        apply if_neg
        rintro ⟨p, q, hpq, hp, hq⟩
        have hpk : p = k := τ.injective (Fin.ext (by omega))
        have hqi : q = i := τ.injective (Fin.ext (by omega))
        subst p q
        exact (not_lt.mpr hik.le) hpq
      rw [h0, mul_zero] at a b
      omega
    · have h1 : y ((τ i).val / 2) = 1 :=
        if_pos ⟨i, k, hik, by omega, by omega⟩
      rw [h1, mul_one] at a b
      omega
  · intro i
    rw [hb]
    have h := hs i
    rcases hy ((τ i).val / 2) with e | e <;> rw [e] at h ⊢ <;>
      simp only [mul_zero, mul_one] at h ⊢ <;> omega

lemma linearize {n : ℕ} (σ τ : Fin n ≃ Fin n) (y : ℕ → ℤ)
    (hy : ∀ j, y j = 0 ∨ y j = 1) (hm : y (n / 2) = 0)
    (hτ : ∀ i, ((τ i).val : ℤ) =
      (σ i).val + (1 - 2 * (((σ i).val % 2 : ℕ) : ℤ)) * y ((σ i).val / 2)) (t : Fin n) :
    let a := fun i => ((σ i).val : ℤ)
    let b := fun i => (σ i).val / 2
    let d := fun i => 1 - 2 * (((σ i).val % 2 : ℕ) : ℤ)
    let u := fun j i => if b i = j then d i else 0
    let c := fun i k => if b i < b k then (-1 : ℤ) else if b k < b i then 1 else 0
    ∑ i, |((τ i).val : ℤ) - (τ (i + t)).val| = (∑ i, |a i - a (i + t)|) +
      ∑ j ∈ range (n / 2), (∑ i, c i (i + t) * (u j i - u j (i + t))) * y j := by
  intro a b d u c
  let z := fun i => ((τ i).val : ℤ)
  have hb (i) : b i ≤ n / 2 := Nat.div_le_div_right (σ i).isLt.le
  have he (i k) : |z i - z k| =
      |a i - a k| + c i k * (d i * y (b i) - d k * y (b k)) := by
    unfold z
    rw [hτ, hτ]
    exact edge (σ i).val (σ k).val _ _ (hy (b i)) (hy (b k)) (congrArg y)
  exact collect a z d b c y hb hm he t

-- Exactness within the cyclic construction, including rotation of the
-- singleton to zero. No claim that every optimal square is cyclic.
theorem exact_window (h₁ : H1) :
    H2 ↔ ∀ n : ℕ, 600 < n → n % 6 = 1 →
      ∃ τ : Fin n ≃ Fin n, ∀ t : Fin n, t.val ≠ 0 → 2 * t.val ≤ n →
        let D := ∑ i, |((τ i).val : ℤ) - (τ (i + t)).val|
        let K := ((n : ℤ) - 1) * (n + 2) / 3
        D = K ∨ D = K + 2 := by
  constructor
  · intro h₂ n hn h6
    obtain ⟨σ, y, _, _, hy, hm, hw⟩ := h₂ n hn h6
    obtain ⟨τ, hτ⟩ := h₁ n (by omega) σ y hy hm
    refine ⟨τ, ?_⟩
    intro t ht ht'
    apply endpoints h6 _ (shift_even (fun i => (τ i).val) t)
    rw [linearize σ τ y hy hm hτ t]
    exact hw t ht ht'
  · intro h n hn h6
    have : NeZero n := ⟨by omega⟩
    obtain ⟨π, hp⟩ := h n hn h6
    let top : Fin n := ⟨n - 1, by omega⟩
    let v := π.symm top
    let τ := (Equiv.addRight v).trans π
    have ha (i) (hi : (τ i).val = n - 1) : i.val = 0 := by
      have e : τ i = τ 0 := by
        change τ i = π (0 + π.symm top)
        rw [zero_add, Equiv.apply_symm_apply]
        exact Fin.ext hi
      rw [τ.injective e]
      rfl
    obtain ⟨σ, y, h0, ho, hy, hm, ht⟩ := canonical h₁ (by omega) τ ha
    refine ⟨σ, y, h0, ho, hy, hm, ?_⟩
    intro t ht0 htl
    have eq : ∑ i, |((τ i).val : ℤ) - (τ (i + t)).val| =
        ∑ i, |((π i).val : ℤ) - (π (i + t)).val| := by
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight v)
        (fun i => |((π i).val : ℤ) - (π (i + t)).val|))
      apply sum_congr rfl
      intro i _
      change |((π (i + v)).val : ℤ) - (π (i + t + v)).val| =
        |((π (i + v)).val : ℤ) - (π (i + v + t)).val|
      rw [add_right_comm i t v]
    rw [linearize σ τ y hy hm ht t] at eq
    dsimp only at eq ⊢
    rw [eq, abs_le]
    have w := hp t ht0 htl
    dsimp only at w
    omega

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn h6 _
  obtain ⟨τ, hτ⟩ := (exact_window h₁).mp h₂ n hn h6
  exact OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3.cyclic_half (by omega) τ τ.bijective hτ

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H2_R1
