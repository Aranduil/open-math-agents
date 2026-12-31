import OMAStatements.S_oeis_a267680
import Mathlib

open OMA.S_oeis_a267680 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (0 < t ∧ t % 2 = 0 ∧ i ≠ -1 ∧ i ≠ 1) ∨
    (t % 2 = 1 ∧ i ≠ -1 ∧ i ≠ 0 ∧ i ≠ 1)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 201 l c r = (c && (l || r) || !l && !c && !r) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma G (m : ℕ) : 9 * ∑ k ∈ range (m + 1), (10 : ℤ) ^ (m - k) = 10 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ', mul_add]
    simp only [Nat.add_sub_add_right, ih, Nat.sub_zero]
    ring

lemma K (n : ℕ) :
    9 * (a (n+1) : ℤ) = 10^(2*n+3) - 1 - 9 * (101 + if n%2=0 then 10 else 0) * 10^n := by
  unfold a
  push_cast
  simp only [S,decide_eq_true_eq,Nat.add_one_ne_zero,false_and,false_or]
  rw [sum_congr rfl fun (k : ℕ) _ => show (if _ then (10 : ℤ) ^ (2*(n+1)-k) else 0) =
      (10:ℤ)^(2*(n+1)-k) - (if k=n+2 then 10^n else 0) - (if k=n then 10^(n+2) else 0) -
      (if k=n+1 then (if n%2=0 then 10^(n+1) else 0) else 0) by
        split_ifs <;> solve | omega | grind | ring |
          (rw [show 2*(n+1)-k = n by omega]; ring) |
          (rw [show 2*(n+1)-k = n+2 by omega]; ring) |
          (rw [show 2*(n+1)-k = n+1 by omega]; ring)]
  simp only [sum_sub_distrib,sum_ite_eq',mem_range,show n+2<2*(n+1)+1 by omega,
    show n<2*(n+1)+1 by omega,show n+1<2*(n+1)+1 by omega,if_true]
  simp only [mul_sub,G]
  split <;> ring

lemma R (n : ℕ) : (a (n+5) : ℤ) = 101*a (n+4)-10100*a (n+2)+10000*a (n+1) := by
  have h := K (n+4)
  have g := K (n+3)
  rw [show (n+4)%2=n%2 by omega] at h
  rw [show (n+3)%2=(n+1)%2 by omega] at g
  apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
  linear_combination h - 101*g + 10100*K (n+1) - 10000*K n

theorem OMA.solution : type_of% @OMA.S_oeis_a267680.main := by
  have v : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 10101 ∧ a 3 = 1100011 ∧ a 4 = 111010111 := by decide
  obtain ⟨h0,h1,h2,h3,h4⟩ := v
  have e := R
  generalize a = f at *
  constructor
  · intro n h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
    simpa using e n
  ring_nf
  ext (_|_|_|_|_|n) <;>
    simp [-eq_intCast,← map_ofNat C,coeff_X_pow,coeff_X,coeff_mul_X_pow',h0,h1,h2,h3,h4] <;> try norm_num
  linear_combination e n
