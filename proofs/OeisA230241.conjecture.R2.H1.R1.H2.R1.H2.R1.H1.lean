import OMAReductions.R_OeisA230241_conjecture_R2_H1_R1_H2_R1_H2_R1

/-
For every n = 3 * i with 205 <= i <= 408, there is an explicit witness prime
p <= 193 with p.Prime, (3 * p - 10).Prime, and ((p - 1) * (n - p) - 1).Prime,
certified by structural odd trial division.
-/

namespace OMA.A230241Range1224

private def noDivFrom (m d : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => if m < d * d then true else if m % d == 0 then false else noDivFrom m (d + 2) k

private lemma noDivFrom_spec (m d k : ℕ) (hodd : d % 2 = 1)
    (h : noDivFrom m d k = true) : ∀ q, d ≤ q → q * q ≤ m → q % 2 = 1 → ¬ q ∣ m := by
  induction k generalizing d with
  | zero => simp [noDivFrom] at h
  | succ k ih =>
    intro q hdq hqm hqodd hdvd
    unfold noDivFrom at h
    split_ifs at h with hlt hmod
    · nlinarith
    · rcases eq_or_lt_of_le hdq with rfl | hgt
      · simp only [beq_iff_eq] at hmod
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 2) (by omega) h q (by omega) hqm hqodd hdvd

private def fastPrime (m : ℕ) : Bool :=
  decide (2 < m) && (m % 2 == 1) && noDivFrom m 3 210

private lemma fastPrime_spec {m : ℕ} (h : fastPrime m = true) : m.Prime := by
  simp only [fastPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hm, h2⟩, hnd⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun q hq2 hqm hdvd => ?_⟩
  by_cases hqle : q * q ≤ m
  · have hqodd : q % 2 = 1 := by
      have : ¬ 2 ∣ q := fun h2q => by
        have := Nat.mod_eq_zero_of_dvd (dvd_trans h2q hdvd)
        omega
      omega
    exact noDivFrom_spec m 3 210 (by omega) hnd q (by omega) hqle hqodd hdvd
  · let r := m / q
    have hrq : r * q = m := Nat.div_mul_cancel hdvd
    have hr2 : 2 ≤ r := by nlinarith
    have hrle : r * r ≤ m := by nlinarith
    have hrodd : r % 2 = 1 := by
      have : ¬ 2 ∣ r := fun h2r => by
        have : 2 ∣ m := dvd_trans h2r ⟨q, hrq.symm⟩
        have := Nat.mod_eq_zero_of_dvd this
        omega
      omega
    exact noDivFrom_spec m 3 210 (by omega) hnd r (by omega) hrle hrodd ⟨q, hrq.symm⟩

private lemma witness {n : ℕ} (p : ℕ)
    (h : 1 ≤ p ∧ p < n ∧ p.Prime ∧ (3*p - 10).Prime ∧ ((p-1)*(n-p)-1).Prime) :
    0 < OeisA230241.a n := by
  unfold OeisA230241.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨p, Finset.mem_Ico.mpr ⟨h.1, h.2.1⟩, ?_⟩
  rw [if_pos h.2.2]
  decide

private def okEntry (i p : ℕ) : Bool :=
  let n := 3 * i
  decide (1 ≤ p) && decide (p < n) && fastPrime p &&
    fastPrime (3 * p - 10) && fastPrime ((p - 1) * (n - p) - 1)

private def okList : ℕ → List ℕ → Bool
  | _, [] => true
  | i, p :: ps => okEntry i p && okList (i + 1) ps

private lemma okList_spec (start : ℕ) (ps : List ℕ) (h : okList start ps = true) :
    ∀ i, start ≤ i → i < start + ps.length → 0 < OeisA230241.a (3 * i) := by
  induction ps generalizing start with
  | nil =>
    intro i h1 h2
    simp at h2
    omega
  | cons p ps ih =>
    simp only [okList, Bool.and_eq_true] at h
    intro i h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · simp only [okEntry, Bool.and_eq_true, decide_eq_true_eq] at h
      exact witness p ⟨h.1.1.1.1.1, h.1.1.1.1.2, fastPrime_spec h.1.1.1.2,
        fastPrime_spec h.1.1.2, fastPrime_spec h.1.2⟩
    · exact ih (start + 1) h.2 i (by omega) (by simp at h2 ⊢; omega)

private def ws0 : List ℕ := [31, 19, 37, 7, 7, 37, 31, 31, 19, 13, 13, 19, 7, 7, 13, 7, 31, 37, 19, 7, 7, 61, 61, 19, 7, 13, 151, 7, 13, 31, 19, 19, 31, 7]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block0 : okList 205 ws0 = true := by decide +kernel

private def ws1 : List ℕ := [7, 193, 19, 31, 31, 7, 13, 13, 37, 7, 13, 7, 61, 7, 13, 31, 7, 13, 7, 163, 79, 7, 13, 7, 7, 19, 19, 13, 31, 13, 7, 7, 31, 31]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block1 : okList 239 ws1 = true := by decide +kernel

private def ws2 : List ℕ := [7, 7, 13, 19, 7, 13, 13, 13, 19, 37, 7, 13, 7, 13, 37, 13, 13, 31, 163, 31, 7, 13, 13, 13, 7, 19, 13, 79, 79, 7, 31, 19, 19, 13]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block2 : okList 273 ws2 = true := by decide +kernel

private def ws3 : List ℕ := [7, 7, 7, 13, 19, 7, 7, 31, 37, 31, 157, 19, 19, 7, 13, 67, 13, 31, 7, 13, 7, 7, 7, 7, 31, 31, 13, 13, 7, 13, 31, 13, 37, 31]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block3 : okList 307 ws3 = true := by decide +kernel

private def ws4 : List ℕ := [13, 7, 7, 13, 13, 19, 7, 7, 19, 7, 13, 37, 7, 7, 31, 13, 37, 61, 31, 31, 79, 7, 7, 109, 13, 19, 7, 7, 7, 13, 79, 7, 67, 7]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block4 : okList 341 ws4 = true := by decide +kernel

private def ws5 : List ℕ := [61, 19, 31, 7, 7, 13, 19, 7, 37, 7, 67, 31, 151, 61, 7, 7, 19, 7, 19, 67, 157, 61, 7, 7, 13, 13, 31, 7, 7, 7, 7, 109, 7, 61]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private lemma block5 : okList 375 ws5 = true := by decide +kernel

end OMA.A230241Range1224

open OMA.A230241Range1224 in
theorem OMA.solution : OMA.R_OeisA230241_conjecture_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod _
  obtain ⟨i, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
  by_cases h0 : i ≤ 238
  · exact okList_spec 205 ws0 block0 i (by omega) (by simp [ws0]; omega)
  by_cases h1 : i ≤ 272
  · exact okList_spec 239 ws1 block1 i (by omega) (by simp [ws1]; omega)
  by_cases h2 : i ≤ 306
  · exact okList_spec 273 ws2 block2 i (by omega) (by simp [ws2]; omega)
  by_cases h3 : i ≤ 340
  · exact okList_spec 307 ws3 block3 i (by omega) (by simp [ws3]; omega)
  by_cases h4 : i ≤ 374
  · exact okList_spec 341 ws4 block4 i (by omega) (by simp [ws4]; omega)
  exact okList_spec 375 ws5 block5 i (by omega) (by simp [ws5]; omega)
