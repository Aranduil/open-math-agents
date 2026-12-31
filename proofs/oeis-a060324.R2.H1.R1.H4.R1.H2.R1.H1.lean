import OMAReductions.R_oeis_a060324_R2_H1_R1_H4_R1_H2_R1

namespace OMA.A060324Band

private def candidates : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 113, 131, 137, 139, 149, 167, 173, 179]

private def M : ℕ := Nat.factorial 2000

private lemma largePrime {p : ℕ} (lo : 2 ≤ p) (hi : p < 2000 ^ 2)
    (hc : Nat.gcd p M = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro d hd hs hdiv
  have bound : Nat.sqrt p < 2000 := Nat.sqrt_lt.mpr hi
  have hfac : d ∣ Nat.factorial 2000 := Nat.dvd_factorial (by omega) (by omega)
  have hf : d ∣ M := hfac
  have h := Nat.dvd_gcd hdiv hf
  rw [hc] at h
  have := Nat.dvd_one.mp h
  omega

private def test (n q : ℕ) : Bool :=
  let p := n * (q + 1) - 1
  decide (2 ≤ p) && decide (p < 2000 ^ 2) && decide (Nat.gcd p M = 1)

private def search (n : ℕ) : List ℕ → Bool
  | [] => false
  | q :: qs => if test n q then true else search n qs

private lemma search_sound (n : ℕ) : ∀ qs : List ℕ,
    (∀ q ∈ qs, q.Prime) → search n qs = true → ∃ q, OMA.S_oeis_a060324.Good n q := by
  intro qs
  induction qs with
  | nil =>
    intro _ h
    simp [search] at h
  | cons q qs ih =>
    intro hp h
    by_cases ht : test n q = true
    · simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ⟨q, hp q (by simp), largePrime ht.1.1 ht.1.2 ht.2⟩
    · have hs : search n qs = true := by simpa [search, ht] using h
      exact ih (fun p hp' => hp p (by simp [hp'])) hs

private def walk : ℕ → ℕ → Bool
  | _, 0 => true
  | n, k + 1 => search n candidates && walk (n + 2) k

private lemma walk_sound : ∀ k n : ℕ, walk n k = true →
    (∀ q ∈ candidates, q.Prime) →
    ∀ i : ℕ, i < k → ∃ q, OMA.S_oeis_a060324.Good (n + 2 * i) q := by
  intro k
  induction k with
  | zero =>
    intro n _ _ i hi
    omega
  | succ k ih =>
    intro n h hp i hi
    simp only [walk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simpa using search_sound n candidates hp h.1
    | succ i =>
      have t := ih (n + 2) h.2 hp i (by omega)
      rw [show n + 2 + 2 * i = n + 2 * (i + 1) by omega] at t
      exact t

private lemma cand_check : candidates.all (fun q => decide (2 ≤ q ∧ q.minFac = q)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private lemma verified : walk 12002 6000 = true := by
  decide +kernel

end OMA.A060324Band

open OMA.A060324Band in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H1_R1_H4_R1_H2_R1.H1 := by
  delta OMA.R_oeis_a060324_R2_H1_R1_H4_R1_H2_R1.H1
  rintro n hlo hhi ⟨k, hk⟩
  have hp : ∀ q ∈ candidates, q.Prime := by
    intro q hq
    have h := List.all_eq_true.mp cand_check q hq
    exact Nat.prime_def_minFac.mpr (of_decide_eq_true h)
  have h := walk_sound 6000 12002 verified hp ((n - 12002) / 2) (by omega)
  rwa [show 12002 + 2 * ((n - 12002) / 2) = n by omega] at h
