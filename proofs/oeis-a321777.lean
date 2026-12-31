import OMAStatements.S_oeis_a321777
import Mathlib

open OMA.S_oeis_a321777 Finset PowerSeries Function

variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] (w : V → R)

theorem N {m} (f : (Fin (m + 1) → V) → R) : ∑ x, f x = ∑ v, ∑ y, f (Fin.cons v y) := by
  rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
  rfl

def u {s : ℕ} (g : Fin s → V) (m : Fin s → ℕ) (v : V) : ℕ := ∑ i, m i * if g i = v then 1 else 0

def B : ℕ → (V → ℕ) → R
  | 0, u => if ∀ x, u x ≠ 0 → ∀ y, u y ≠ 0 → x ≠ y → u x ≠ u y then 1 else 0
  | r + 1, u => ∑ x, w x ^ 1 * B r fun v => u v + if x = v then 1 else 0

theorem B1 : ∀ (r : ℕ) (t : V → ℕ), ∑ y : Fin r → V, (∏ i, w (y i)) * B w 0 (fun v => t v + #{i | y i = v}) = B w r t
  | 0, t => by simp
  | r + 1, t => by
    rw [N, B]
    congr with x
    rw [← B1 r, mul_sum]
    congr with y
    simp [Fin.prod_univ_succ, Fin.card_filter_univ_succ, mul_assoc]
    congr! 4
    split_ifs <;> ring

def A (f : (V → ℕ) → R) {s} (m : Fin s → ℕ) : R := ∑ g : Fin s → V, if g.Injective then (∏ i, w (g i) ^ m i) * f (u g m) else 0

def p (m : ℕ) : R := ∑ x, w x ^ m

theorem Y {s} {g : Fin s → V} (h : g.Injective) (F : V → R) : ∑ x, F x = ∑ i, F (g i) + ∑ x, if ∀ i, g i ≠ x then F x else 0 := by
  rw [← sum_add_sum_compl (univ.image g), sum_image h.injOn, ← sum_filter]
  congr
  ext
  simp

theorem U {s} (m : Fin s → ℕ) (i a) : update m i (m i + a) = m + Pi.single i a := by
  ext j
  obtain rfl | h := eq_or_ne j i <;> simp [*]

theorem A1 (f) (a) {s} (m : Fin s → ℕ) : A w (fun u => ∑ x, w x ^ a * f fun v => u v + if x = v then a else 0) m = ∑ i, A w f (update m i (m i + a)) + A w f (Fin.cons a m : Fin (s + 1) → ℕ) := by
  simp only [A, N, U]
  rw [sum_comm, sum_comm (s := univ (α := V)), ← sum_add_distrib]
  congr with g
  by_cases h : g.Injective
  · simp [h, Fin.cons_injective_iff, Fin.prod_univ_succ, pow_add, prod_mul_distrib, Pi.single_apply, pow_ite, -mul_ite]
    rw [Y h, mul_add, mul_sum, mul_sum]
    congr with x
    · rw [show (fun v => u g m v + if g x = v then a else 0) = u g (m + Pi.single x a) by ext; simp [u, add_mul, sum_add_distrib, Pi.single_apply, -mul_ite]; simp]
      ring
    · rw [show (fun v => u g m v + if x = v then a else 0) = u (Fin.cons x g : Fin (s + 1) → V) (Fin.cons a m : Fin (s + 1) → ℕ) by ext; simp [u, Fin.sum_univ_succ, add_comm]]
      split_ifs <;> ring
  · simp [h, Fin.cons_injective_iff]

theorem A0 {s} (m : Fin s → ℕ) : A w (B w 0) m = if ∀ i, m i ≠ 0 → ∀ j, m j ≠ 0 → i ≠ j → m i ≠ m j then A w 1 m else 0 := by
  have k {g : Fin s → V} (h : g.Injective) : (∀ x, u g m x ≠ 0 → ∀ y, u g m y ≠ 0 → x ≠ y → u g m x ≠ u g m y) ↔ ∀ i, m i ≠ 0 → ∀ j, m j ≠ 0 → i ≠ j → m i ≠ m j := by
    have e (i) : u g m (g i) = m i := by simp [u, h.eq_iff]
    have z (x) : (∃ i, g i = x) ∨ u g m x = 0 := or_iff_not_imp_left.2 fun h => sum_eq_zero (by grind)
    grind [Injective]
  rw [A, A]
  split_ifs with i
  · congr! 3 with g _ j
    rw [B, if_pos ((k j).2 i)]
    rfl
  · apply sum_eq_zero
    intro g _
    split_ifs with j
    · rw [B, if_neg (mt (k j).1 i), mul_zero]
    · rfl

theorem Q1 {s} (a) (m : Fin s → ℕ) : A w 1 (Fin.cons a m : Fin (s + 1) → ℕ) = p w a * A w 1 m - ∑ i, A w 1 (update m i (m i + a)) := by
  rw [eq_sub_iff_add_eq', ← A1]
  simp [A, p, mul_sum, mul_comm]
  done

theorem E0 {s} (a) (m : Fin s → ℕ) : A w (B w 0) (Fin.cons (a + 1) (Fin.cons (a + 1) m : Fin (s + 1) → ℕ) : Fin (s + 2) → ℕ) = 0 := by
  rw [A0, if_neg]
  exact fun h => h 0 (by simp) 1 (by simp) (by simp) rfl

theorem Q0 : A w 1 Fin.elim0 = 1 := by simp [A, injective_of_subsingleton]

theorem F6 : ∑ y : Fin 7 → V, (∏ i, w (y i)) * B w 0 (fun v => #{i | y i = v}) = 105 * p w 4 * p w 2 * p w 1 - 98 * p w 6 * p w 1 - 84 * p w 5 * p w 2 - 70 * p w 4 * p w 3 + 148 * p w 7 := by
  have := B1 w 7 fun _ => 0
  simp only [zero_add] at this
  rw [this]
  trans A w (B w 7) Fin.elim0
  · simp [A, injective_of_subsingleton]
    rfl
  have k (r) {s} (m : Fin s → ℕ) : A w (B w (r + 1)) m = _ := A1 w (B w r) 1 m
  simp only [k, Fin.sum_univ_succ, Fin.update_cons_zero, ← Fin.cons_update, Fin.cons_zero, Fin.cons_succ, univ_eq_empty, sum_empty, Nat.reduceAdd, add_zero, zero_add]
  simp only [E0]
  simp [A0, Fin.forall_fin_succ]
  simp only [ Q1, Q0, Fin.sum_univ_succ, Fin.update_cons_zero, ← Fin.cons_update, Fin.cons_zero, Fin.cons_succ, univ_eq_empty, sum_empty, Nat.reduceAdd, add_zero, mul_one, sub_zero]
  ring


noncomputable def ω (n) (v : Fin (n + 1)) : ℚ⟦X⟧ := if v ≠ 0 then X ^ v.1 else 0

noncomputable def g (m : ℕ) : ℚ⟦X⟧ := X ^ m * (1 - X ^ m)⁻¹

theorem g1 (m : ℕ) : (1 - X ^ (m + 1) : ℚ⟦X⟧) * (1 - X ^ (m + 1))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)

theorem g2 (n m : ℕ) : X ^ (n + 1) ∣ p (ω n) (m + 1) - g (m + 1) := by
  have k : p (ω n) (m + 1) = ∑ i ∈ range n, (X ^ (m + 1)) ^ i * X ^ (m + 1) := by
    simp [p, ω, Fin.sum_univ_succ, sum_range]
    congr with x
    ring
  rw [k, ← sum_mul, g]
  use -X ^ (m * (n + 1)) * (1 - X ^ (m + 1))⁻¹
  linear_combination -X ^ (m + 1) * (∑ i ∈ range n, (X ^ (m + 1)) ^ i) * g1 m - X ^ (m + 1) * (1 - X ^ (m + 1))⁻¹ * geom_sum_mul (X ^ (m + 1) : ℚ⟦X⟧) n

theorem E (m) : (1 - X ^ (m + 1)) * g (m + 1) = X ^ (m + 1) := by rw [g, mul_left_comm, g1, mul_one]

theorem H : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = 105 * g 4 * g 2 * g 1 - 98 * g 6 * g 1 - 84 * g 5 * g 2 - 70 * g 4 * g 3 + 148 * g 7 := by
  ext n
  rw [coeff_mk]
  split_ifs with h
  · simp [g, h]
  refine .trans ?_ ((congrArg (coeff n) (F6 (ω n))).trans ?_)
  · rw [a, card_filter, map_sum]
    push_cast
    congr with c
    simp only [ω, good, prod_ite_zero, prod_pow_eq_pow_sum, B]
    simp [ite_and, Fin.pos_iff_ne_zero]
    split_ifs <;> simp_all [coeff_X_pow, eq_comm]
  rw [← sub_eq_zero, ← map_sub]
  apply X_pow_dvd_iff.1 _ n n.lt_succ_self
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  simp only [map_add, map_sub, map_mul, map_pow, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (g2 n _))]

theorem OMA.solution : type_of% @OMA.S_oeis_a321777.main := by
  refine (and_iff_left_of_imp fun l => ?_).2 ?_
  · intro n k
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
    ring_nf at l
    apply_fun coeff (n + 28) at l
    simp [coeff_mul_X_pow', coeff_X_pow, ← map_ofNat C] at l
    qify
    simp [-map_ofNat]
    linarith
  · rw [H]
    apply mul_left_cancel₀ (sub_ne_zero.2 fun h => by simpa using congrArg constantCoeff h : (1 - X : ℚ⟦X⟧) ≠ 0)
    linear_combination 105 * (1 + X ^ 2 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) * (1 - X ^ 7) * congr($(E 3) * $(E 1) * $(E 0)) - 98 * (1 - X ^ 7) * (1 - X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) * congr($(E 5) * $(E 0)) - 84 * (1 - X ^ 7) * (1 - X ^ 4) * (1 + X ^ 2 + X ^ 4) * congr($(E 4) * $(E 1)) - 70 * (1 - X ^ 7) * (1 - X ^ 5) * (1 + X ^ 3) * congr($(E 3) * $(E 2)) + 148 * (1 - X ^ 5) * (1 - X ^ 4) * (1 - X ^ 6) * E 6
