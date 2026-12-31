import OMAReductions.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1_H2_R1

/-!
A first-occurrence bound for the normalized digit sums of powers of three.

For every value above 301 with least prime factor below 25, that factor
occurs by index 99, while the value cannot occur in the first 616 places.
This covers all composites in the requested interval even after dropping
the lower bound on the least prime factor.
-/

open OeisA250131
open OMA.R_OeisA250131_conjecture_1_R2_H2_R1

private lemma stripped {m : ℕ} (h : 0 < a m) : ¬ 2 ∣ a m ∧ ¬ 3 ∣ a m := by
  let d := (Nat.digits 10 (3 ^ m)).sum
  let u := 3 ^ padicValNat 3 d
  let v := 2 ^ padicValNat 2 d
  change 0 < d / (u * v) at h
  have hd : d ≠ 0 := by
    intro e
    rw [e, Nat.zero_div] at h
    exact (Nat.lt_irrefl 0) h
  have hu : u ∣ d := (Nat.pow_dvd_iff_le_padicValNat (by decide) hd).mpr le_rfl
  have hv : v ∣ d := (Nat.pow_dvd_iff_le_padicValNat (by decide) hd).mpr le_rfl
  have cop : Nat.Coprime u v :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have eq : u * v * a m = d := Nat.mul_div_cancel' (cop.mul_dvd_of_dvd_of_dvd hu hv)
  constructor
  · intro htwo
    have hpow : 2 ^ (padicValNat 2 d + 1) ∣ d := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul (dvd_mul_left v u) htwo).trans (dvd_of_eq eq)
    exact Nat.not_succ_le_self _ ((Nat.pow_dvd_iff_le_padicValNat (by decide) hd).mp hpow)
  · intro hthree
    have hpow : 3 ^ (padicValNat 3 d + 1) ∣ d := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul (dvd_mul_right u v) hthree).trans (dvd_of_eq eq)
    exact Nat.not_succ_le_self _ ((Nat.pow_dvd_iff_le_padicValNat (by decide) hd).mp hpow)

private lemma small_hits {p : ℕ} (hp : p.Prime) (lo : 3 < p) (hi : p < 25) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 99 ∧ a j = p := by
  have primes : ∀ q : Fin 25, q.val.Prime → 3 < q.val →
      q.val = 5 ∨ q.val = 7 ∨ q.val = 11 ∨ q.val = 13 ∨
      q.val = 17 ∨ q.val = 19 ∨ q.val = 23 := by decide +kernel
  rcases primes ⟨p, hi⟩ hp lo with e | e | e | e | e | e | e <;> simp only at e <;> subst p
  · exact ⟨14, by decide, by decide, a_14⟩
  · exact ⟨25, by decide, by decide, by decide +kernel⟩
  · exact ⟨34, by decide, by decide, by decide +kernel⟩
  · exact ⟨48, by decide, by decide, by decide +kernel⟩
  · exact ⟨62, by decide, by decide, by decide +kernel⟩
  · exact ⟨74, by decide, by decide, by decide +kernel⟩
  · exact ⟨99, by decide, by decide, by decide +kernel⟩

private lemma separated {x : ℕ} (lo : 301 < x) (small : x.minFac < 25)
    (occ : ∃ m : ℕ, 1 ≤ m ∧ a m = x) :
    (∃ j : ℕ, 1 ≤ j ∧ a j = x.minFac) ∧
    sInf {j : ℕ | 1 ≤ j ∧ a j = x.minFac} ≤ 99 ∧
    616 < sInf {m : ℕ | 1 ≤ m ∧ a m = x} := by
  let A := {m : ℕ | 1 ≤ m ∧ a m = x}
  have hit : 1 ≤ sInf A ∧ a (sInf A) = x := Nat.sInf_mem (s := A) occ
  have late : 616 < sInf A := by
    by_contra! h
    have hn : 2 ≤ sInf A := by
      by_contra! h'
      have he : sInf A = 1 := by omega
      have hx := hit.2
      rw [he, a_1] at hx
      omega
    have bound := (a_le_length hn).trans (length_blocks (by decide : 0 < 14) (by omega))
    rw [hit.2] at bound
    omega
  have pp := Nat.minFac_prime (show x ≠ 1 by omega)
  have pd := Nat.minFac_dvd x
  have large : 3 < x.minFac := by
    have hf := stripped (show 0 < a (sInf A) by rw [hit.2]; omega)
    rw [hit.2] at hf
    have h2 := pp.two_le
    by_contra! h
    rcases (show x.minFac = 2 ∨ x.minFac = 3 by omega) with e | e
    · exact hf.1 (e ▸ pd)
    · exact hf.2 (e ▸ pd)
  obtain ⟨j, hj, hj', hjx⟩ := small_hits pp large small
  exact ⟨⟨j, hj, hjx⟩, (Nat.sInf_le (s := {i : ℕ | 1 ≤ i ∧ a i = x.minFac})
    (show j ∈ {i : ℕ | 1 ≤ i ∧ a i = x.minFac} from ⟨hj, hjx⟩)).trans hj', late⟩

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x lo hi hc _ occ
  have small : x.minFac < 25 := by
    by_contra! h
    have bad := (Nat.pow_le_pow_left h 2).trans
      (Nat.minFac_sq_le_self (show 0 < x by omega) hc)
    omega
  obtain ⟨hit, early, late⟩ := separated lo small occ
  exact ⟨x.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd x, hit,
    lt_of_le_of_lt early (lt_trans (by decide : 99 < 616) late)⟩
