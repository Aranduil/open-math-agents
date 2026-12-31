import OMAStatements.S_oeis_a330024_c2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A330024 (eventual value conjecture of Pontus von Brömssen)
namespace OMA.R_oeis_a330024_c2_R1
open OMA.S_oeis_a330024_c2 Finset

private lemma centered (w : List ℕ) :
    (∑ i ∈ range w.length, if w.getD i 0 = 0 then (9:ℤ) else -1) =
      10 * (w.count 0 : ℤ) - w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, ih, List.getD_cons_zero]
    by_cases hx : x = 0
    · subst x
      simp
      omega
    · simp [hx]
      omega

private lemma shift_sum (f : ℕ → ℤ) (M L h : ℕ) (hh : h ≤ M) :
    (∑ i ∈ range (M+L), if h ≤ i ∧ i-h < L then f (i-h) else 0) =
      ∑ i ∈ range L, f i := by
  have he : M+L = h+(L+(M-h)) := by omega
  rw [he, sum_range_add]
  have hz : (∑ i ∈ range h, if h ≤ i ∧ i-h < L then f (i-h) else 0) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    exact if_neg fun a => (Nat.not_le_of_lt (mem_range.mp hi)) a.1
  rw [hz, zero_add, sum_range_add]
  simp only [Nat.le_add_right, true_and, Nat.add_sub_cancel_left]
  rw [sum_eq_zero (s := range (M-h)) (f := fun i => if L+i < L then f (L+i) else 0)
    (fun i _ => if_neg (by omega)), add_zero]
  exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)

private lemma diagonal (M L : ℕ) (w : List ℕ) (h : ℕ) (hh : h ≤ M) :
    (∑ i ∈ range (M+L), (if h ≤ i ∧ i-h < L then
      (if w.getD (i-h) 0 = 0 then (9:ℤ) else -1) else 0)^2) ≤ 81 * L := by
  have he := shift_sum (fun j => (if w.getD j 0 = 0 then (9:ℤ) else -1)^2) M L h hh
  simp only [ite_pow, zero_pow (by decide : (2:ℕ) ≠ 0)] at he ⊢
  rw [he]
  calc
    _ ≤ ∑ _i ∈ range L, (81:ℤ) := by
      apply sum_le_sum
      intro i _
      split <;> norm_num
    _ = _ := by simp [mul_comm]
private lemma expand_window (M : ℕ) (u : ℕ → ℤ) :
    (∑ h ∈ range M, u h)^2 =
    (∑ h ∈ range M, u h^2) +
    (∑ h ∈ range M, ∑ k ∈ range M,
      if h ≠ k ∧ h%2 = k%2 then u h * u k else 0) +
    (∑ h ∈ range M, ∑ k ∈ range M,
      if h%2 ≠ k%2 then u h * u k else 0) := by
  rw [sq, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun h hh => ?_
  have hd : u h ^ 2 = ∑ k ∈ range M, if h = k then u h * u k else 0 := by
    simp [hh, sq]
  rw [mul_sum, hd, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : h = k
  · subst k
    simp
  · by_cases hp : h%2 = k%2 <;> simp [hk,hp]

private lemma decimal_length (n : ℕ) (hn : 10^9 ≤ n) :
    3*n < 10*(Nat.digits 10 (2 ^ n)).length ∧
    500*(Nat.digits 10 (2 ^ n)).length ≤ 151*n := by
  let L := (Nat.digits 10 (2 ^ n)).length
  have up : 10^L ≤ 10*2^n :=
    Nat.base_pow_length_digits_le 10 (2^n) (by decide) (by positivity)
  have dn : 2^n < 10^L := Nat.lt_base_pow_length_digits (by decide)
  have a1 : 10^(3*n) < 10^(L*10) := by
    rw [pow_mul, pow_mul]
    exact lt_of_le_of_lt (by exact Nat.pow_le_pow_left (by decide : 10^3 ≤ 2^10) n)
      (by rw [← pow_mul, Nat.mul_comm, pow_mul]; exact Nat.pow_lt_pow_left dn (by decide))
  have a2 : 10^(L*53) ≤ 10^(53+16*n) := by
    rw [pow_mul, pow_add, pow_mul]
    refine le_trans (Nat.pow_le_pow_left up 53) ?_
    rw [mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2^53 ≤ 10^16) _)
  have h1 : 3*n < L*10 := by
    by_contra h
    exact (Nat.not_lt_of_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : L*10 ≤ 3*n))) a1
  have h2 : L*53 ≤ 53+16*n := by
    by_contra h
    exact (Nat.not_lt_of_le a2) (Nat.pow_lt_pow_right (by decide) (by omega))
  change 3*n < 10*L ∧ 500*L ≤ 151*n
  omega

private lemma frequency (M L : ℕ) (v : ℕ → ℕ → ℤ) (z : ℕ)
    (hm : M = 10000000) (hl : 10*M ≤ L)
    (hs : ∀ h ∈ range M, (∑ i ∈ range (M+L), v i h) = 10 * (z:ℤ) - L)
    (hd : ∀ h ∈ range M, (∑ i ∈ range (M+L), (v i h)^2) ≤ 81 * L)
    (he : (∑ i ∈ range (M+L), ∑ h ∈ range M, ∑ k ∈ range M,
      if h ≠ k ∧ h%2 = k%2 then v i h * v i k else 0) ≤ 9 * (M:ℤ) * L)
    (ho : (∑ i ∈ range (M+L), ∑ h ∈ range M, ∑ k ∈ range M,
      if h%2 ≠ k%2 then v i h * v i k else 0) ≤ 9 * (M:ℤ) * L) :
    - (L:ℤ) < 300*(10*(z:ℤ) - L) ∧ 300*(10*(z:ℤ) - L) < L := by
  have hD : (∑ i ∈ range (M+L), ∑ h ∈ range M, (v i h)^2) ≤ 81*(M:ℤ)*L := by
    rw [sum_comm]
    refine le_trans (sum_le_sum hd) ?_
    simp only [sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hS : (∑ i ∈ range (M+L), ∑ h ∈ range M, v i h) = (M:ℤ)*(10*(z:ℤ)-L) := by
    rw [sum_comm, sum_congr rfl hs]
    simp only [sum_const,card_range,nsmul_eq_mul]
  have hE : (∑ i ∈ range (M+L), (∑ h ∈ range M, v i h)^2) ≤ 99*(M:ℤ)*L := by
    simp_rw [expand_window M (v _)]
    rw [sum_add_distrib, sum_add_distrib]
    linarith only [hD, he, ho]
  have hC := sum_mul_sq_le_sq_mul_sq (range (M+L))
    (fun _ => (1:ℤ)) (fun i => ∑ h ∈ range M, v i h)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, hS] at hC
  have hc := le_trans hC (mul_le_mul_of_nonneg_left hE (by positivity))
  push_cast at hc
  rw [hm] at hc hl
  norm_num at hc
  have hL : (100000000:ℤ) ≤ L := by omega
  have hb : (300*(10*(z:ℤ) - L))^2 < (L:ℤ)^2 := by
    nlinarith only [hc, mul_nonneg (sub_nonneg.mpr hL) (show (0:ℤ) ≤ L by omega),
      show (0:ℤ) < L by omega]
  constructor <;> nlinarith only [hb, hL, sq_nonneg ((300:ℤ)*(10*z - L) - L),
    sq_nonneg ((300:ℤ)*(10*z - L) + L)]

/- A fixed-window test. No hypothesis about the mean, normality or even the
   existence of a limiting frequency is used. The two tests below only see
   products at distinct positions. At lag r the sum of products is counted
   2*(10000000-r) times. Zero extension avoids a circular boundary term. -/

/-- Upper bound on the aggregate centered correlations at positive even lags. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let w := Nat.digits 10 (2 ^ n)
    let L := w.length
    let M : ℕ := 10000000
    let v := fun i h : ℕ =>
      if h ≤ i ∧ i - h < L then (if w.getD (i-h) 0 = 0 then (9:ℤ) else -1) else 0
    (∑ i ∈ range (M + L), ∑ h ∈ range M, ∑ k ∈ range M,
      if h ≠ k ∧ h % 2 = k % 2 then v i h * v i k else 0) ≤ 9 * (M:ℤ) * L

/-- Upper bound on the aggregate centered correlations at odd lags. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let w := Nat.digits 10 (2 ^ n)
    let L := w.length
    let M : ℕ := 10000000
    let v := fun i h : ℕ =>
      if h ≤ i ∧ i - h < L then (if w.getD (i-h) 0 = 0 then (9:ℤ) else -1) else 0
    (∑ i ∈ range (M + L), ∑ h ∈ range M, ∑ k ∈ range M,
      if h % 2 ≠ k % 2 then v i h * v i k else 0) ≤ 9 * (M:ℤ) * L


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330024_c2.main := by
  rintro ⟨a₁, he⟩ ⟨a₂, ho⟩
  refine ⟨a₁+a₂+10^9, ?_⟩
  intro n hn
  let w := Nat.digits 10 (2 ^ n)
  let L := w.length
  let M : ℕ := 10000000
  let v := fun i h : ℕ =>
    if h ≤ i ∧ i - h < L then (if w.getD (i-h) 0 = 0 then (9:ℤ) else -1) else 0
  have hlen : 3*n < 10*L ∧ 500*L ≤ 151*n := decimal_length n (by omega)
  have f := frequency M L v (w.count 0) rfl (by dsimp only [M]; omega)
    (fun h hh => (shift_sum (fun j => if w.getD j 0 = 0 then (9:ℤ) else -1)
      M L h (mem_range.mp hh).le).trans (centered w))
    (fun h hh => diagonal M L w h (mem_range.mp hh).le)
    (he n (by omega)) (ho n (by omega))
  change n / w.count 0 = 33
  have hz : 0 < w.count 0 := by omega
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hz).2 (by omega))
  · exact (Nat.le_div_iff_mul_le hz).2 (by omega)

end OMA.R_oeis_a330024_c2_R1
