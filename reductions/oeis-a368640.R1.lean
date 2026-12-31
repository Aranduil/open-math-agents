import OMAStatements.S_oeis_a368640
import Mathlib

/-!
# Reduction oeis-a368640.R1 of A368640

Split at `n = 18`. `H1` is the finite range `1 ≤ n ≤ 18`; it is proved below as `H1_holds`.
For each such `n` the kernel checks four consecutive primes `a < b < c < d` below `10000`
(primality and the absence of primes in between by trial division) with `c - b = 2 n`,
`b - a ≠ 2 n` and `d - c ≠ 2 n`. The index is `k = π(b) - 1`, i.e. `Nat.count Nat.Prime b`.
`H2` is the open tail `18 < n`.
-/

namespace OMA.R_oeis_a368640_R1

open OMA.S_oeis_a368640

/-- The finite range `1 ≤ n ≤ 18`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 18 → ∃ k : ℕ,
    gap k = 2 * n ∧ (k = 0 ∨ gap (k - 1) ≠ 2 * n) ∧ gap (k + 1) ≠ 2 * n

/-- The open tail `18 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 18 < n → ∃ k : ℕ,
    gap k = 2 * n ∧ (k = 0 ∨ gap (k - 1) ≠ 2 * n) ∧ gap (k + 1) ≠ 2 * n

theorem prime_of_trial {p B : ℕ} (h2 : 2 ≤ p) (hb : p < B * B)
    (h : ∀ d < B, d ≤ 1 ∨ p < d * d ∨ p % d ≠ 0) : Nat.Prime p := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hsq : m * m ≤ p := Nat.le_sqrt.mp hms
  have hB : m < B := by
    by_contra! h'
    have : B * B ≤ m * m := Nat.mul_le_mul h' h'
    omega
  rcases h m hB with h1 | h1 | h1
  · omega
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

theorem count_next {a b : ℕ} (ha : a.Prime) (hab : a < b)
    (h : ∀ j < 37, a + j + 1 < b →
      ∃ e < 100, 2 ≤ e ∧ e < a + j + 1 ∧ (a + j + 1) % e = 0)
    (hgap : b ≤ a + 37) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  have key : ∀ t, t ≤ b - a - 1 →
      Nat.count Nat.Prime (a + 1 + t) = Nat.count Nat.Prime a + 1 := by
    intro t
    induction t with
    | zero => intro _; simp [Nat.count_succ, ha]
    | succ t ih =>
      intro ht
      rw [show a + 1 + (t + 1) = (a + 1 + t) + 1 by ring, Nat.count_succ, ih (by omega)]
      obtain ⟨e, -, he2, hel, hem⟩ := h t (by omega) (by omega)
      have hnp : ¬ Nat.Prime (a + 1 + t) := by
        rw [show a + 1 + t = a + t + 1 by ring]
        exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hem) he2 hel
      simp [hnp]
  have := key (b - a - 1) le_rfl
  rwa [show a + 1 + (b - a - 1) = b by omega] at this

theorem table_gaps : ∀ n < 19, n = 0 ∨ ∃ w ∈ ([(1, 7, 11, 13, 17), (2, 5, 7, 11, 13),
    (3, 19, 23, 29, 31), (4, 83, 89, 97, 101), (5, 137, 139, 149, 151), (6, 463, 467, 479, 487),
    (7, 109, 113, 127, 131), (8, 1823, 1831, 1847, 1861), (9, 521, 523, 541, 547),
    (10, 883, 887, 907, 911), (11, 1123, 1129, 1151, 1153), (12, 1667, 1669, 1693, 1697),
    (13, 2473, 2477, 2503, 2521), (14, 2969, 2971, 2999, 3001), (15, 4289, 4297, 4327, 4337),
    (16, 5581, 5591, 5623, 5639), (17, 1321, 1327, 1361, 1367), (18, 9547, 9551, 9587, 9601)] :
      List (ℕ × ℕ × ℕ × ℕ × ℕ)),
    w.1 = n ∧ w.2.1 < w.2.2.1 ∧ w.2.2.1 < w.2.2.2.1 ∧ w.2.2.2.1 < w.2.2.2.2 ∧
    w.2.2.2.2 < 10000 ∧
    w.2.2.1 ≤ w.2.1 + 37 ∧ w.2.2.2.1 ≤ w.2.2.1 + 37 ∧ w.2.2.2.2 ≤ w.2.2.2.1 + 37 ∧
    w.2.2.1 - w.2.1 ≠ 2 * n ∧ w.2.2.2.1 - w.2.2.1 = 2 * n ∧
    w.2.2.2.2 - w.2.2.2.1 ≠ 2 * n := by
  set_option maxHeartbeats 0 in
  decide +kernel

theorem table_primes : ∀ w ∈ ([(1, 7, 11, 13, 17), (2, 5, 7, 11, 13),
    (3, 19, 23, 29, 31), (4, 83, 89, 97, 101), (5, 137, 139, 149, 151), (6, 463, 467, 479, 487),
    (7, 109, 113, 127, 131), (8, 1823, 1831, 1847, 1861), (9, 521, 523, 541, 547),
    (10, 883, 887, 907, 911), (11, 1123, 1129, 1151, 1153), (12, 1667, 1669, 1693, 1697),
    (13, 2473, 2477, 2503, 2521), (14, 2969, 2971, 2999, 3001), (15, 4289, 4297, 4327, 4337),
    (16, 5581, 5591, 5623, 5639), (17, 1321, 1327, 1361, 1367), (18, 9547, 9551, 9587, 9601)] :
      List (ℕ × ℕ × ℕ × ℕ × ℕ)),
    (2 ≤ w.2.1 ∧ ∀ e < 100, e ≤ 1 ∨ w.2.1 < e * e ∨ w.2.1 % e ≠ 0) ∧
    (2 ≤ w.2.2.1 ∧ ∀ e < 100, e ≤ 1 ∨ w.2.2.1 < e * e ∨ w.2.2.1 % e ≠ 0) ∧
    (2 ≤ w.2.2.2.1 ∧ ∀ e < 100, e ≤ 1 ∨ w.2.2.2.1 < e * e ∨ w.2.2.2.1 % e ≠ 0) ∧
    (2 ≤ w.2.2.2.2 ∧ ∀ e < 100, e ≤ 1 ∨ w.2.2.2.2 < e * e ∨ w.2.2.2.2 % e ≠ 0) := by
  set_option maxHeartbeats 0 in
  decide +kernel

theorem table_between : ∀ w ∈ ([(1, 7, 11, 13, 17), (2, 5, 7, 11, 13),
    (3, 19, 23, 29, 31), (4, 83, 89, 97, 101), (5, 137, 139, 149, 151), (6, 463, 467, 479, 487),
    (7, 109, 113, 127, 131), (8, 1823, 1831, 1847, 1861), (9, 521, 523, 541, 547),
    (10, 883, 887, 907, 911), (11, 1123, 1129, 1151, 1153), (12, 1667, 1669, 1693, 1697),
    (13, 2473, 2477, 2503, 2521), (14, 2969, 2971, 2999, 3001), (15, 4289, 4297, 4327, 4337),
    (16, 5581, 5591, 5623, 5639), (17, 1321, 1327, 1361, 1367), (18, 9547, 9551, 9587, 9601)] :
      List (ℕ × ℕ × ℕ × ℕ × ℕ)),
    (∀ j < 37, w.2.1 + j + 1 < w.2.2.1 →
      ∃ e < 100, 2 ≤ e ∧ e < w.2.1 + j + 1 ∧ (w.2.1 + j + 1) % e = 0) ∧
    (∀ j < 37, w.2.2.1 + j + 1 < w.2.2.2.1 →
      ∃ e < 100, 2 ≤ e ∧ e < w.2.2.1 + j + 1 ∧ (w.2.2.1 + j + 1) % e = 0) ∧
    (∀ j < 37, w.2.2.2.1 + j + 1 < w.2.2.2.2 →
      ∃ e < 100, 2 ≤ e ∧ e < w.2.2.2.1 + j + 1 ∧ (w.2.2.2.1 + j + 1) % e = 0) := by
  set_option maxHeartbeats 0 in
  decide +kernel

theorem H1_holds : H1 := by
  intro n hn hle
  rcases table_gaps n (by omega) with h | ⟨w, hmem, hw⟩
  · omega
  · have hp := table_primes w hmem
    have hn' := table_between w hmem
    obtain ⟨n', a, b, c, d⟩ := w
    dsimp only at hw hp hn'
    obtain ⟨-, hab, hbc, hcd, hd, hab37, hbc37, hcd37, hgab, hgbc, hgcd⟩ := hw
    obtain ⟨⟨ha2, hta⟩, ⟨hb2, htb⟩, ⟨hc2, htc⟩, ⟨hd2, htd⟩⟩ := hp
    obtain ⟨hnab, hnbc, hncd⟩ := hn'
    have ha := prime_of_trial (B := 100) ha2 (by omega) hta
    have hb := prime_of_trial (B := 100) hb2 (by omega) htb
    have hc := prime_of_trial (B := 100) hc2 (by omega) htc
    have hd' := prime_of_trial (B := 100) hd2 (by omega) htd
    have cab := count_next ha hab hnab hab37
    have cbc := count_next hb hbc hnbc hbc37
    have ccd := count_next hc hcd hncd hcd37
    have na : Nat.nth Nat.Prime (Nat.count Nat.Prime a) = a := Nat.nth_count ha
    have nb : Nat.nth Nat.Prime (Nat.count Nat.Prime b) = b := Nat.nth_count hb
    have nc : Nat.nth Nat.Prime (Nat.count Nat.Prime c) = c := Nat.nth_count hc
    have nd : Nat.nth Nat.Prime (Nat.count Nat.Prime d) = d := Nat.nth_count hd'
    refine ⟨Nat.count Nat.Prime b, ?_, Or.inr ?_, ?_⟩
    · unfold gap
      rw [← cbc, nc, nb]
      exact hgbc
    · unfold gap
      rw [cab, Nat.add_sub_cancel, ← cab, nb, na]
      exact hgab
    · unfold gap
      rw [← cbc, ← ccd, nd, nc]
      exact hgcd

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368640.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 18
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a368640_R1
