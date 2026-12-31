import OMAStatements.S_oeis_a137996_c2
import Mathlib

/-!
# Splitting A137996 at `n = 90000`

Source: https://oeis.org/A137996

The root asks that every `n > 88956` is `p + k(k+1)/2` with `p = 0` or `p` a prime `≡ 1 (mod 4)`.
For `88956 < n < 90000` this is a finite kernel computation: for each `n` the kernel searches
`k = 0, 1, 2, ...` and certifies `n - k(k+1)/2` prime by trial division up to its square root.
It is proved in this file as `H1_holds`. The integers `n ≥ 90000` are the open part `H2`.
-/

namespace OMA.R_oeis_a137996_c2_R1

open OMA.S_oeis_a137996_c2

/-- Trial division: no divisor of `p` in `[d, sqrt p]`, with fuel `f`. -/
private def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => decide (p < d * d) || (decide (p % d ≠ 0) && noDiv p (d + 1) f)

private lemma noDiv_spec (p : ℕ) : ∀ f d, noDiv p d f = true →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h2 m hlt hmm hdiv

private lemma prime_of_noDiv {p f : ℕ} (h2 : 2 ≤ p) (h : noDiv p 2 f = true) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hle => noDiv_spec p f 2 h m hm ?_⟩
  exact Nat.le_sqrt.mp hle

/-- `n - k(k+1)/2` is zero or a certified prime `≡ 1 (mod 4)`. -/
private def ok (n k : ℕ) : Bool :=
  decide (k * (k + 1) / 2 ≤ n) &&
    (decide (n - k * (k + 1) / 2 = 0) ||
      (decide (5 ≤ n - k * (k + 1) / 2) && decide ((n - k * (k + 1) / 2) % 4 = 1) && noDiv (n - k * (k + 1) / 2) 2 500))

/-- Search `k, k+1, ...` with fuel `f`. -/
private def find (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | k, f + 1 => ok n k || find n (k + 1) f

private lemma ok_sound {n k : ℕ} (h : ok n k = true) : IsTriangularPlus n := by
  simp only [ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, h | ⟨⟨h5, h4⟩, hp⟩⟩ := h
  · exact ⟨0, k, Or.inl rfl, by omega⟩
  · refine ⟨n - k * (k + 1) / 2, k, Or.inr ⟨prime_of_noDiv (by omega) hp, h4⟩, by omega⟩

private lemma find_sound (n : ℕ) : ∀ f k, find n k f = true → IsTriangularPlus n := by
  intro f
  induction f with
  | zero => intro k h; simp [find] at h
  | succ f ih =>
    intro k h
    simp only [find, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ok_sound h
    · exact ih (k + 1) h

set_option maxHeartbeats 4000000 in
/-- The kernel table of representations. -/
private lemma table : ∀ i < 1043, find (i + 88957) 0 600 = true := by
  set_option maxRecDepth 90000 in decide +kernel

/-- The finite range `88956 < n < 90000`. -/
def H1 : Prop := ∀ n : ℕ, 88956 < n → n < 90000 → IsTriangularPlus n

/-- The tail `n ≥ 90000`. -/
def H2 : Prop := ∀ n : ℕ, 90000 ≤ n → IsTriangularPlus n

theorem H1_holds : H1 := by
  intro n h1 h2
  have t := table (n - 88957) (by omega)
  rw [show n - 88957 + 88957 = n by omega] at t
  exact find_sound n 600 0 t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137996_c2.main := by
  intro h1 h2 n hn
  by_cases hlt : n < 90000
  · exact h1 n hn hlt
  · exact h2 n (by omega)

end OMA.R_oeis_a137996_c2_R1
