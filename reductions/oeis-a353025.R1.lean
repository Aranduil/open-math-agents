import OMAStatements.S_oeis_a353025
import Mathlib

/-!
A permutation of 1..k has a perfect-power concatenation only in five residue
classes of k modulo nine. On those classes the only exponents that need to be
excluded are four and odd primes smaller than four times the decimal length.
The mod-nine obstruction is recorded in the original OEIS entry.
-/
namespace OMA.R_oeis_a353025_R1

open OMA.S_oeis_a353025

private theorem concat_sum (l : List ℕ) : concat l ≡ l.sum [MOD 9] := by
  induction l with
  | nil => decide
  | cons a l ih =>
    simp only [concat, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Nat.ofDigits_append, Nat.ofDigits_digits,
      List.sum_cons] at *
    have h : (10 : ℕ) ≡ 1 [MOD 9] := by decide
    have hh := ((h.pow ((l.reverse.flatMap (Nat.digits 10)).length)).mul (Nat.ModEq.refl a))
    rw [Nat.add_comm a l.sum]
    exact ih.add (by simpa only [one_pow, one_mul] using hh)

private theorem triangular_period (k : ℕ) :
    (List.range' 1 k).sum % 9 = (List.range' 1 (k % 9)).sum % 9 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 9
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 9 := ⟨k-9, by omega⟩
      rw [← List.range'_append_1 (s := 1) (m := m) (n := 9), List.sum_append]
      have s : (List.range' (1+m) 9).sum = 9*m+45 := by rw [List.sum_range']; omega
      rw [s]
      simpa [Nat.add_mod, Nat.mul_mod] using ih m (by omega)

private theorem allowed {k b j : ℕ} {l : List ℕ} (hp : l.Perm (List.range' 1 k))
    (hj : 2 ≤ j) (he : concat l = b^j) : k % 9 ∈ ([0, 1, 4, 7, 8] : List ℕ) := by
  have h := concat_sum l
  rw [hp.sum_eq, he] at h
  change b ^ j % 9 = _ at h
  rw [triangular_period] at h
  by_contra hn
  have hk : k % 9 < 9 := Nat.mod_lt _ (by decide)
  have bad : (List.range' 1 (k % 9)).sum % 9 = 3 ∨
      (List.range' 1 (k % 9)).sum % 9 = 6 := by
    generalize k % 9 = t at *
    revert hn
    interval_cases t <;> decide
  have hd : 3 ∣ b ^ j := by
    have hm : b ^ j % 9 = 3 ∨ b ^ j % 9 = 6 := h ▸ bad
    omega
  obtain ⟨v,hv⟩ := Nat.prime_three.dvd_of_dvd_pow hd
  obtain ⟨t,ht⟩ : ∃ t, j = 2 + t := ⟨j-2,by omega⟩
  have hz : b ^ j % 9 = 0 := Nat.mod_eq_zero_of_dvd (by
    rw [ht, pow_add, hv]
    exact ⟨v^2 * (3*v)^t, by ring⟩)
  omega

/-- Exclude fourth powers in the viable congruence classes. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k % 9 ∈ ([0, 1, 4, 7, 8] : List ℕ) → ∀ l : List ℕ,
    l.Perm (List.range' 1 k) → ∀ b : ℕ, 1 < b → concat l ≠ b^4

/-- Exclude odd prime powers up to the digit-length bound. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → k % 9 ∈ ([0, 1, 4, 7, 8] : List ℕ) → ∀ l : List ℕ,
    l.Perm (List.range' 1 k) → ∀ b p : ℕ, 1 < b → p.Prime → 2 < p →
    p < 4 * (Nat.digits 10 (concat l)).length → concat l ≠ b^p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353025.main := by
  intro h4 hodd N hN ⟨k,hk,l,hl,he⟩ ⟨b,j,hj,hb⟩
  subst N
  have ha := allowed hl hj hb
  have excl (a p : ℕ) (hp : p.Prime) (hgt : 2 < p) (h : concat l = a^p) : False := by
    have aa : 1 < a := by
      by_contra! h'
      have hh := Nat.pow_le_pow_left h' p
      rw [one_pow, ← h] at hh
      omega
    apply hodd k hk ha l hl a p aa hp hgt _ h
    have hd := Nat.lt_base_pow_length_digits (m := concat l) (by decide : 1 < 10)
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2^p ≤ a^p := Nat.pow_le_pow_left aa p
      _ = concat l := h.symm
      _ < 10 ^ _ := hd
      _ ≤ 2^(4 * (Nat.digits 10 (concat l)).length) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  let p := j.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t,ht⟩ := Nat.minFac_dvd j
  have hh : concat l = (b^t)^p := by
    calc
      concat l = b^j := hb
      _ = b^(t*p) := congrArg (b ^ ·) (ht.trans (Nat.mul_comm p t))
      _ = _ := pow_mul _ _ _
  by_cases htwo : p = 2
  · rw [htwo] at hh
    refine ⟨b^t, hh, ?_⟩
    rintro ⟨c,s,hs,hc⟩
    let q := s.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    obtain ⟨u,hu⟩ := Nat.minFac_dvd s
    have hh' : concat l = ((c^u)^2)^q := by
      rw [hh,hc,hu]
      simp only [← pow_mul, q]
      congr 1
      ring
    by_cases hq2 : q = 2
    · rw [hq2] at hh'
      have hv : concat l = (c^u)^4 := by rw [hh', ← pow_mul (c^u)]
      apply h4 k hk ha l hl (c^u) _ hv
      by_contra! hx
      have hhx := Nat.pow_le_pow_left hx 4
      rw [one_pow, ← hv] at hhx
      omega
    · exact excl _ _ hq (by have := hq.two_le; omega) hh'
  · exact (excl _ _ hp (by have := hp.two_le; omega) hh).elim

end OMA.R_oeis_a353025_R1
