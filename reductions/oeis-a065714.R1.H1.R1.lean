import OMAReductions.R_oeis_a065714_R1
import Mathlib

-- Reduction oeis-a065714.R1.H1.R1 of step oeis-a065714.R1.H1
-- Credit: @thehalvo

/-
Sieve exponents in [25^k, 25^(k+1)) by the final 2(k+2) decimal digits.
Set aside the prefixes until the sieve is complete. H1 counts the possible
suffixes. A collision of suffixes would force the exponent difference to
be divisible by 5^(2k+3), by lifting the exponent at 5, so there is at most
one exponent in the block for each suffix.

In particular, for fixed x the number of exponents with at most x threes is
bounded uniformly on such blocks by 2^x * 24^(k+2), compared to 24 * 25^k
exponents in the block. H2 asks about the leading digits of at most that
many candidates. It remains open even for x = 0.
-/

namespace OMA.R_oeis_a065714_R1_H1_R1

open Finset OMA.S_oeis_a065714

/-- Count short decimal strings divisible by the appropriate power of two.
Initial zeroes do not affect the number of threes. -/
def H1 : Prop :=
  ∀ x k : ℕ, ((range (10 ^ (2 * k))).filter fun r =>
    2 ^ (2 * k) ∣ r ∧ (Nat.digits 10 r).count 3 ≤ x).card ≤ 2 ^ x * 24 ^ k

/-- Check the leading digits on a list of candidates of exponentially smaller
size than the original block. -/
def H2 : Prop :=
  ∀ x : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let D := 10 ^ (2 * (k + 2))
    let candidates := (Ico (25 ^ k) (25 ^ (k + 1))).filter fun n =>
      (Nat.digits 10 (2 ^ n % D)).count 3 ≤ x
    ∀ n ∈ (candidates.sort (· ≤ ·)).take (2 ^ x * 24 ^ (k + 2)),
      x < (Nat.digits 10 (2 ^ n / D)).count 3

lemma split_threes (d z : ℕ) :
    (Nat.digits 10 z).count 3 =
      (Nat.digits 10 (z % 10 ^ d)).count 3 + (Nat.digits 10 (z / 10 ^ d)).count 3 := by
  by_cases hz : z / 10 ^ d = 0
  · have hlt : z < 10 ^ d := by
      simpa using (Nat.div_lt_iff_lt_mul (show 0 < 10 ^ d by positivity)).mp
        (show z / 10 ^ d < 1 by omega)
    simp [hz, Nat.mod_eq_of_lt hlt]
  · have hlen := (Nat.digits_length_le_iff (b := 10) (k := d) (by decide) (z % 10 ^ d)).mpr
      (Nat.mod_lt _ (by positivity))
    have hd := Nat.digits_append_zeroes_append_digits
      (b := 10) (n := z % 10 ^ d) (k := d - (Nat.digits 10 (z % 10 ^ d)).length)
      (by decide) (Nat.pos_of_ne_zero hz)
    rw [Nat.add_sub_of_le hlen, Nat.mod_add_div] at hd
    rw [← hd]
    simp [List.count_append, List.count_replicate]

/-- Equal decimal suffixes force a large gap between distinct exponents.
Taking fourth powers allows a direct use of lifting the exponent on 16. -/
lemma gap {m n d : ℕ} (hlt : m < n) (h : 2 ^ m ≡ 2 ^ n [MOD 10 ^ d]) :
    5 ^ (d - 1) ≤ n - m := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : 2 ^ m ≡ 2 ^ n [MOD 5 ^ d] := h.of_dvd (pow_dvd_pow_of_dvd (by decide) _)
  have h1 : 1 ≡ 2 ^ (n - m) [MOD 5 ^ d] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 5 2 by decide).pow_left d).pow_right m)
    rw [mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact h5
  have h4 := h1.pow 4
  rw [one_pow, ← pow_mul, mul_comm, pow_mul] at h4
  have hp : 1 < 16 ^ (n - m) := one_lt_pow₀ (by decide) (by omega)
  have hv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hp)).mp
    ((Nat.modEq_iff_dvd' hp.le).mp h4)
  have he := padicValNat.pow_sub_pow (p := 5) (x := 16) (y := 1)
    (n := n - m) (by decide) (by decide) (by decide) (by decide) (by omega)
  have h15 : padicValNat 5 (16 - 1) < 2 := by
    rw [← not_le, ← padicValNat_dvd_iff_le (by decide : (16 : ℕ) - 1 ≠ 0)]
    decide
  rw [one_pow] at he
  rw [he] at hv
  exact (Nat.pow_le_pow_right (by decide : 0 < 5)
    (show d - 1 ≤ padicValNat 5 (n - m) by omega)).trans
    (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)

/-- The same bound works in every short interval of sufficiently large exponents. -/
lemma sieve (h1 : H1) (x k : ℕ) (s : Finset ℕ)
    (hlo : ∀ n ∈ s, 2 * k ≤ n)
    (hwidth : ∀ m ∈ s, ∀ n ∈ s, m < n → n - m < 5 ^ (2 * k - 1)) :
    (s.filter fun n => (Nat.digits 10 (2 ^ n % 10 ^ (2 * k))).count 3 ≤ x).card ≤
      2 ^ x * 24 ^ k := by
  refine le_trans (card_le_card_of_injOn (fun n => 2 ^ n % 10 ^ (2 * k)) ?_ ?_) (h1 x k)
  · intro n hn
    obtain ⟨hs, hc⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_, hc⟩
    exact (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _)).mpr
      (pow_dvd_pow _ (hlo n hs))
  · intro m hm n hn he
    have hm' := (mem_filter.mp hm).1
    have hn' := (mem_filter.mp hn).1
    rcases lt_trichotomy m n with h | h | h
    · exact ((hwidth m hm' n hn' h).not_ge (gap h he)).elim
    · exact h
    · exact ((hwidth n hn' m hm' h).not_ge (gap h he.symm)).elim

lemma block_cutoff (k : ℕ) (hk : 1 ≤ k) : 2 * (k + 2) ≤ 25 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem main : H1 → H2 → OMA.R_oeis_a065714_R1.H1 := by
  intro h1 h2 x
  obtain ⟨K, hK⟩ := h2 x
  refine (Set.finite_Iio (25 ^ (K + 1))).subset ?_
  intro n hn
  change a n = x at hn
  change n < 25 ^ (K + 1)
  by_contra! hlarge
  let k := Nat.log 25 n
  have hk : K + 1 ≤ k := Nat.le_log_of_pow_le (by decide) hlarge
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hlarge)
  let s := Ico (25 ^ k) (25 ^ (k + 1))
  have hns : n ∈ s := mem_Ico.mpr
    ⟨Nat.pow_log_le_self _ hn0, Nat.lt_pow_succ_log_self (by decide) _⟩
  have hwidth : 25 ^ (k + 1) ≤ 5 ^ (2 * (k + 2) - 1) := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc := sieve h1 x (k + 2) s
    (fun _ hm => (block_cutoff k (by omega)).trans (mem_Ico.mp hm).1)
    (fun m _ l hl _ => lt_of_le_of_lt (Nat.sub_le l m) ((mem_Ico.mp hl).2.trans_le hwidth))
  have hcheck := hK k (by omega)
  dsimp only at hcheck
  rw [List.take_of_length_le (by rw [length_sort]; exact hc)] at hcheck
  unfold a at hn
  rw [split_threes (2 * (k + 2)) (2 ^ n)] at hn
  have := hcheck n ((mem_sort _).mpr (mem_filter.mpr ⟨hns, by omega⟩))
  omega

end OMA.R_oeis_a065714_R1_H1_R1
