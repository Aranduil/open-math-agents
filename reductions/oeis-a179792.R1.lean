import OMAStatements.S_oeis_a179792

-- Reduction authored by @willperacchio (kernel-checked, note #797565; never filed upstream
-- because GitHub errored on PR creation). Ported verbatim and submitted with credit.

/-!
# A179792 by the closest square below a ninth power

The finite certificate verifies every applicable record bound through the
last tabulated base, 10637. For larger bases all the record bounds follow
from the largest tabulated gap. A square below the largest candidate is too far away to violate a bound
in the tail. A large common divisor also forces a large positive gap.
It remains to treat the coprime case and the small nontrivial common
divisors for the single closest candidate square.
-/

namespace OMA.R_oeis_a179792_R1

open OMA.S_oeis_a179792

private lemma threshold_mono (x start : ℕ) (rs : List (ℕ × ℕ)) :
    start ≤ rs.foldl (fun b q => if q.1 ≤ x then max b q.2 else b) start := by
  induction rs generalizing start with
  | nil => rfl
  | cons q rs ih =>
    rw [List.foldl_cons]
    exact le_trans (by split <;> simp) (ih _)

private lemma threshold_ge (x start : ℕ) (rs : List (ℕ × ℕ)) (p : ℕ × ℕ)
    (hp : p ∈ rs) (hpx : p.1 ≤ x) :
    p.2 ≤ rs.foldl (fun b q => if q.1 ≤ x then max b q.2 else b) start := by
  induction rs generalizing start with
  | nil => simp at hp
  | cons q rs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | htail
    · rw [if_pos hpx]
      exact (le_max_right _ _).trans (threshold_mono x _ rs)
    · exact ih _ htail

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma records_checked (j : ℕ) (hj : j < 84) :
    (List.range' (128 * j) 128).all (fun x =>
      decide (x.sqrt ^ 2 = x) ||
        decide (records.foldl (fun b q => if q.1 ≤ x then max b q.2 else b) 0 ≤
          x ^ 9 - (x ^ 9).sqrt ^ 2)) = true := by
  interval_cases j <;> decide +kernel

private lemma records_bound (p : ℕ × ℕ) (hp : p ∈ records) :
    p.2 ≤ 114852386371373 := by
  have hc : records.all (fun r => decide (r.2 ≤ 114852386371373)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hc p hp)

private lemma lower_square_gap {x y : ℕ} (hx : 10637 < x) (hy : y < (x ^ 9).sqrt) :
    114852386371373 ≤ x ^ 9 - y ^ 2 := by
  let r := (x ^ 9).sqrt
  have hr : 114852386371373 ≤ r := by
    apply Nat.le_sqrt'.mpr
    exact (show (114852386371373 : ℕ) ^ 2 ≤ 10638 ^ 9 by decide).trans
      (Nat.pow_le_pow_left (by omega : 10638 ≤ x) 9)
  have hnext : r - 1 + 1 = r := by omega
  have hbound : 114852386371373 + y ^ 2 ≤ x ^ 9 := calc
    114852386371373 + y ^ 2 ≤ (2 * (r - 1) + 1) + (r - 1) ^ 2 :=
      Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)
    _ = (r - 1 + 1) ^ 2 := by ring
    _ = r ^ 2 := by rw [hnext]
    _ ≤ x ^ 9 := Nat.sqrt_le' _
  omega

/-- The closest-square gap for coprime pairs beyond the largest tabulated base. -/
def H1 : Prop :=
  ∀ x : ℕ, 10637 < x → ¬ IsSquare x → (x ^ 9).sqrt ^ 2 < x ^ 9 →
    Nat.gcd (x ^ 9) ((x ^ 9).sqrt ^ 2) = 1 →
      114852386371373 ≤ x ^ 9 - (x ^ 9).sqrt ^ 2

/-- The closest-square gap for small nontrivial common divisors. -/
def H2 : Prop :=
  ∀ x : ℕ, 10637 < x → ¬ IsSquare x → (x ^ 9).sqrt ^ 2 < x ^ 9 →
    1 < Nat.gcd (x ^ 9) ((x ^ 9).sqrt ^ 2) →
    Nat.gcd (x ^ 9) ((x ^ 9).sqrt ^ 2) < 114852386371373 →
      114852386371373 ≤ x ^ 9 - (x ^ 9).sqrt ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179792.main := by
  intro hcoprime hcommon p hp x y hpx hx hy
  have hclosest : y ≤ (x ^ 9).sqrt := Nat.le_sqrt'.mpr hy.le
  by_cases hlarge : 10637 < x
  · apply (records_bound p hp).trans
    by_cases hlower : y < (x ^ 9).sqrt
    · exact lower_square_gap hlarge hlower
    have hEq : y = (x ^ 9).sqrt := le_antisymm hclosest (Nat.le_of_not_gt hlower)
    subst y
    let d := Nat.gcd (x ^ 9) ((x ^ 9).sqrt ^ 2)
    by_cases hlarged : 114852386371373 ≤ d
    · exact hlarged.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hy)
        (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
    by_cases hunit : d = 1
    · exact hcoprime x hlarge hx hy hunit
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by positivity)
    exact hcommon x hlarge hx hy (by omega) (Nat.lt_of_not_ge hlarged)
  · have hchunk : x / 128 < 84 := by omega
    have hmem : x ∈ List.range' (128 * (x / 128)) 128 :=
      List.mem_range'_1.mpr (by omega)
    have hc := List.all_eq_true.mp (records_checked (x / 128) hchunk) x hmem
    rcases Bool.or_eq_true_iff.mp hc with hsquare | hrecord
    · have hs : x.sqrt ^ 2 = x := of_decide_eq_true hsquare
      exact (hx ⟨x.sqrt, by simpa only [pow_two] using hs.symm⟩).elim
    · have hgap : p.2 ≤ x ^ 9 - (x ^ 9).sqrt ^ 2 :=
        (threshold_ge x 0 records p hp hpx).trans (of_decide_eq_true hrecord)
      exact hgap.trans (Nat.sub_le_sub_left (Nat.pow_le_pow_left hclosest 2) _)

end OMA.R_oeis_a179792_R1
