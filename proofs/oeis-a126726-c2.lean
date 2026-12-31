import OMAStatements.S_oeis_a126726_c2
import Mathlib

namespace OMA.OEISA126726C2

open OMA.S_oeis_a126726_c2

open OMA.S_oeis_a126726_c2

theorem not_sq (e k : ℕ) : k * k ≠ 2 ^ (2 * e + 1) := by
  intro h
  have hk : k ≠ 0 := by
    rintro rfl
    have hpos : 0 < 2 ^ (2 * e + 1) := by positivity
    omega
  have h1 : (k * k).factorization 2 = (2 ^ (2 * e + 1)).factorization 2 := by rw [h]
  rw [Nat.factorization_mul hk hk, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.add_apply,
    Finsupp.single_eq_same] at h1
  omega

def uu (m : ℕ) : ℕ := Nat.sqrt (2 ^ m) + m % 2

theorem lt_uu (m k : ℕ) : k * k < 2 ^ m ↔ k < uu m := by
  unfold uu
  rcases Nat.even_or_odd' m with ⟨e, he | he⟩
  · subst he
    have hp : 2 ^ (2 * e) = 2 ^ e * 2 ^ e := by rw [two_mul, pow_add]
    have hm : 2 * e % 2 = 0 := by omega
    rw [hp, Nat.sqrt_eq, hm, add_zero]
    exact Nat.mul_self_lt_mul_self_iff
  · subst he
    have hm : (2 * e + 1) % 2 = 1 := by omega
    rw [hm]
    constructor
    · intro h
      have h1 : k ≤ Nat.sqrt (2 ^ (2 * e + 1)) := Nat.le_sqrt.2 (le_of_lt h)
      omega
    · intro h
      have h1 : k ≤ Nat.sqrt (2 ^ (2 * e + 1)) := by omega
      have h2 := Nat.le_sqrt.1 h1
      have h3 := not_sq e k
      omega

theorem digits_iff (n k : ℕ) (hn : 2 ≤ n) :
    binaryDigits (k * k) = n ↔ 2 ^ (n - 1) ≤ k * k ∧ k * k < 2 ^ n := by
  unfold binaryDigits
  rcases Nat.eq_zero_or_pos (k * k) with h0 | h0
  · rw [h0, Nat.log2_zero]
    have hpos : 0 < 2 ^ (n - 1) := by positivity
    constructor
    · intro h
      omega
    · intro h
      omega
  · have hne : k * k ≠ 0 := by omega
    have h := Nat.log2_eq_iff (k := n - 1) hne
    rw [show n - 1 + 1 = n by omega] at h
    constructor
    · intro h'
      exact h.1 (by omega)
    · intro h'
      have h2 := h.2 h'
      omega

theorem cnt (A B : ℕ) : ∀ N : ℕ,
    ((List.range N).filter (fun k => decide (A ≤ k ∧ k < B))).length = min N B - min N A := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : A ≤ N ∧ N < B
    · have e : ([N].filter (fun k => decide (A ≤ k ∧ k < B))) = [N] := by simp [h]
      rw [e, List.length_singleton]
      omega
    · have e : ([N].filter (fun k => decide (A ≤ k ∧ k < B))) = [] := by simp [h]
      rw [e, List.length_nil]
      omega

theorem uu_le (n : ℕ) : uu n ≤ 2 ^ n := by
  by_contra hlt
  have h := (lt_uu n (2 ^ n)).2 (by omega)
  have h2 : 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.le_mul_self (2 ^ n)
  omega

theorem uu_mono (n : ℕ) (hn : 1 ≤ n) : uu (n - 1) ≤ uu n := by
  by_contra hlt
  have h := (lt_uu (n - 1) (uu n)).2 (by omega)
  have h2 : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 := (lt_uu n (uu n)).1 (by omega)
  omega

theorem sc_eq (n : ℕ) (hn : 2 ≤ n) : squareCount n = uu n - uu (n - 1) := by
  unfold squareCount
  have hf : ∀ k ∈ List.range (2 ^ n),
      (binaryDigits (k * k) == n) = decide (uu (n - 1) ≤ k ∧ k < uu n) := by
    intro k _
    have h1 := digits_iff n k hn
    have h2 := lt_uu n k
    have h3 := lt_uu (n - 1) k
    by_cases h : binaryDigits (k * k) = n
    · have h' := h1.1 h
      have hc : uu (n - 1) ≤ k ∧ k < uu n := by
        refine ⟨?_, h2.1 h'.2⟩
        by_contra hlt
        have h4 := h3.2 (by omega)
        omega
      rw [decide_eq_true hc]
      exact beq_iff_eq.2 h
    · have hc : ¬ (uu (n - 1) ≤ k ∧ k < uu n) := by
        intro hc
        apply h
        apply h1.2
        refine ⟨?_, h2.2 hc.2⟩
        by_contra hlt
        have h4 := h3.1 (by omega)
        omega
      rw [decide_eq_false hc]
      exact beq_eq_false_iff_ne.2 h
  rw [List.filter_congr hf, cnt]
  have hle := uu_le n
  have hle2 := uu_mono n (by omega)
  omega

theorem main' : 
    ∀ n : Nat, 2 ≤ n →
      (squareCount n : Int) = (betweenPowers (n - 1) : Int) - (-1 : Int) ^ n
    := by
  intro n hn
  rw [sc_eq n hn]
  have hm := uu_mono n (by omega)
  unfold uu at hm
  unfold betweenPowers uu
  rw [show n - 1 + 1 = n by omega]
  have hs : Nat.sqrt (2 ^ (n - 1)) ≤ Nat.sqrt (2 ^ n) :=
    Nat.sqrt_le_sqrt (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases Nat.even_or_odd n with he | ho
  · have h1 : n % 2 = 0 := Nat.even_iff.mp he
    rw [he.neg_one_pow]
    omega
  · have h1 : n % 2 = 1 := Nat.odd_iff.mp ho
    rw [ho.neg_one_pow]
    omega

end OMA.OEISA126726C2

theorem OMA.solution : type_of% @OMA.S_oeis_a126726_c2.main := by
  exact OMA.OEISA126726C2.main'
