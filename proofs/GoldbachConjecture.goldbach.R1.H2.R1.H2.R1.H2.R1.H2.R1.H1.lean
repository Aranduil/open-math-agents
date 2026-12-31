import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
Proof of `GoldbachConjecture.goldbach.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
Author: Xavier Butler (with AI research assistance).

Verifies Goldbach's sieve-prime witness property for all `5350 < m ≤ 10700` purely inside
Lean's kernel via a compact prime covering set `(pChunks, qChunks)` of
238 small odd primes (`3 ≤ p ≤ 1499`) and 82 large odd primes (`9439 ≤ q ≤ 20771`):
1. Certifies trial-division soundness up to `144` (`145^2 > 20771`) via the 31 primes in `[7, 139]`.
2. Certifies all 238 small primes and all 82 large primes once in short chunks.
3. Verifies via bitwise shift-OR bitmasking that `{(q + p) / 2 | p ∈ P, q ∈ Q}`
   covers every integer `m ∈ (5350, 10700]`.
-/

namespace GoldbachRange10700

private def primes9 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37]

private def primes31 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def pList1 : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179
]

private def pList2 : List ℕ := [
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419
]

private def pList3 : List ℕ := [
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661
]

private def pList4 : List ℕ := [
  673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773,
  787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883,
  887, 907, 911, 919, 929, 937, 941, 947
]

private def pList5 : List ℕ := [
  953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
  1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
  1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229
]

private def pList6 : List ℕ := [
  1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
  1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471,
  1481, 1483, 1487, 1489, 1493, 1499
]

private def pChunks : List (List ℕ) := [pList1, pList2, pList3, pList4, pList5, pList6]

private def qList1 : List ℕ := [
  9439, 10427, 10513, 10601, 10639, 10691, 10709, 10711, 10729, 10853, 10957, 11171,
  11443, 11519, 12037, 12163, 12211, 12227, 12329, 12391, 12503, 12611, 12637, 12743,
  12973, 13127, 13537, 13709
]

private def qList2 : List ℕ := [
  13711, 13759, 14011, 14033, 14071, 14081, 14387, 14779, 14783, 14821, 15107, 15217,
  15313, 15401, 15541, 15641, 15803, 15991, 16139, 16189, 16553, 16693, 16729, 16787,
  16963, 17029, 17093, 17321
]

private def qList3 : List ℕ := [
  17497, 17669, 17681, 18119, 18229, 18253, 18257, 18301, 18353, 18517, 18541, 18899,
  18973, 19001, 19319, 19543, 19727, 19843, 19889, 19891, 19927, 19961, 20047, 20269,
  20333, 20771
]

private def qChunks : List (List ℕ) := [qList1, qList2, qList3]

private def maskOfList (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun acc x ↦ acc ||| f x) 0

private def pMask : ℕ :=
  pChunks.foldl (fun acc c ↦ acc ||| maskOfList (fun p ↦ 1 <<< (p / 2)) c) 0

private def coverMask : ℕ :=
  qChunks.foldl (fun acc c ↦ acc ||| maskOfList (fun q ↦ pMask <<< (q / 2 + 1)) c) 0

private def maskLen : ℕ := 5350

private def targetMask : ℕ :=
  ((1 <<< maskLen) - 1) <<< 5351

private def checkP (p : ℕ) : Bool :=
  decide (3 ≤ p ∧ p ≤ 1499 ∧ p % 2 = 1) &&
  (decide (p = 3 ∨ p = 5) || decide (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0)) &&
  primes9.all (fun r ↦ decide (p < r * r ∨ p % r ≠ 0))

private def checkQ (q : ℕ) : Bool :=
  decide (q ≤ 20771 ∧ q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0) &&
  primes31.all (fun r ↦ decide (q % r ≠ 0))

private lemma cover_ok : (coverMask &&& targetMask) = targetMask := by
  decide

private lemma pList1_ok : pList1.all checkP = true := by decide
private lemma pList2_ok : pList2.all checkP = true := by decide
private lemma pList3_ok : pList3.all checkP = true := by decide
private lemma pList4_ok : pList4.all checkP = true := by decide
private lemma pList5_ok : pList5.all checkP = true := by decide
private lemma pList6_ok : pList6.all checkP = true := by decide

private lemma pChunks_ok : ∀ c ∈ pChunks, c.all checkP = true := by
  intro c hc
  unfold pChunks at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pList1_ok
  · exact pList2_ok
  · exact pList3_ok
  · exact pList4_ok
  · exact pList5_ok
  · exact pList6_ok

private lemma qList1_ok : qList1.all checkQ = true := by decide
private lemma qList2_ok : qList2.all checkQ = true := by decide
private lemma qList3_ok : qList3.all checkQ = true := by decide

private lemma qChunks_ok : ∀ c ∈ qChunks, c.all checkQ = true := by
  intro c hc
  unfold qChunks at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact qList1_ok
  · exact qList2_ok
  · exact qList3_ok

private lemma coprime30_of_mod {n : ℕ} (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0) (h5 : n % 5 ≠ 0) :
    Nat.Coprime n 30 := by
  have hc2 : Nat.Coprime n 2 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr
      (fun hd ↦ h2 (Nat.mod_eq_zero_of_dvd hd))).symm
  have hc3 : Nat.Coprime n 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun hd ↦ h3 (Nat.mod_eq_zero_of_dvd hd))).symm
  have hc5 : Nat.Coprime n 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
      (fun hd ↦ h5 (Nat.mod_eq_zero_of_dvd hd))).symm
  show Nat.Coprime n (2 * (3 * 5))
  exact hc2.mul_right (hc3.mul_right hc5)

private lemma prime_mem_primes9 {r : ℕ} (hr : r.Prime) (h7 : 7 ≤ r) (hle : r ^ 2 ≤ 1499) :
    r ∈ primes9 := by
  have hbound : r ≤ 38 := by
    by_contra h
    have h1 : 39 ≤ r := by omega
    have h2 : 39 * 39 ≤ r * r := Nat.mul_le_mul h1 h1
    rw [sq] at hle
    omega
  have hcheck : ∀ x : Fin 39, 7 ≤ x.val →
      (x.val % 2 ≠ 0 ∧ x.val % 3 ≠ 0 ∧ x.val % 5 ≠ 0) → x.val ∈ primes9 := by
    decide
  have h2 : r % 2 ≠ 0 := fun h ↦ by
    have := (hr.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)
    omega
  have h3 : r % 3 ≠ 0 := fun h ↦ by
    have := (hr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)
    omega
  have h5 : r % 5 ≠ 0 := fun h ↦ by
    have := (hr.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)
    omega
  exact hcheck ⟨r, by omega⟩ h7 ⟨h2, h3, h5⟩

private lemma prime_mem_primes31 {r : ℕ} (hr : r.Prime) (h7 : 7 ≤ r) (hle : r ^ 2 ≤ 20771) :
    r ∈ primes31 := by
  have hbound : r ≤ 144 := by
    by_contra h
    have h1 : 145 ≤ r := by omega
    have h2 : 145 * 145 ≤ r * r := Nat.mul_le_mul h1 h1
    rw [sq] at hle
    omega
  have hcheck : ∀ x : Fin 145, 7 ≤ x.val →
      (x.val = 7 ∨ x.val = 11 ∨
        (x.val % 2 ≠ 0 ∧ x.val % 3 ≠ 0 ∧ x.val % 5 ≠ 0 ∧ x.val % 7 ≠ 0 ∧ x.val % 11 ≠ 0)) →
      x.val ∈ primes31 := by
    decide
  have hmod : r = 7 ∨ r = 11 ∨ (r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0 ∧ r % 11 ≠ 0) := by
    by_cases h7eq : r = 7
    · exact Or.inl h7eq
    by_cases h11eq : r = 11
    · exact Or.inr (Or.inl h11eq)
    refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩)
    · intro h
      have := (hr.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)
      omega
    · intro h
      have := (hr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)
      omega
    · intro h
      have := (hr.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)
      omega
    · intro h
      have := (hr.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)
      omega
    · intro h
      have := (hr.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)
      omega
  exact hcheck ⟨r, by omega⟩ h7 hmod

private lemma foldl_or_testBit {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (acc m : ℕ),
      (l.foldl (fun a x ↦ a ||| f x) acc).testBit m = true →
      acc.testBit m = true ∨ ∃ x ∈ l, (f x).testBit m = true := by
  intro l
  induction l with
  | nil =>
    intro acc m h
    exact Or.inl h
  | cons x xs ih =>
    intro acc m h
    simp only [List.foldl_cons] at h
    rcases ih (acc ||| f x) m h with h1 | ⟨y, hy, h2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hx
      · exact Or.inl ha
      · exact Or.inr ⟨x, List.mem_cons_self, hx⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, h2⟩

private lemma targetMask_testBit {m : ℕ} (hlo : 5350 < m) (hhi : m ≤ 10700) :
    targetMask.testBit m = true := by
  unfold targetMask
  rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : 5351 ≤ m), Bool.true_and,
    Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by dsimp only [maskLen]; omega)

private lemma checkP_spec {p : ℕ} (hp : checkP p = true) :
    3 ≤ p ∧ p ≤ 1499 ∧ p % 2 = 1 ∧ (p = 3 ∨ p = 5 ∨ Nat.Coprime p 30) ∧
      (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) := by
  unfold checkP at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨⟨h3, h1499, hodd⟩, h35⟩, hdiv⟩ := hp
  refine ⟨h3, h1499, hodd, ?_, ?_⟩
  · rcases h35 with (rfl | rfl) | ⟨h2, h3', h5⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (coprime30_of_mod h2 h3' h5))
  · intro r hr h7 hr2 hdvd
    have hmem : r ∈ primes9 := prime_mem_primes9 hr h7 (hr2.trans h1499)
    have hcase := hdiv r hmem
    rcases hcase with hlt | hne
    · have : r ^ 2 = r * r := sq r
      omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

private lemma checkQ_spec {q : ℕ} (hq : checkQ q = true) :
    q ≤ 20771 ∧ q % 2 = 1 ∧ Nat.Coprime q 30 ∧
      (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ q → ¬ r ∣ q) := by
  unfold checkQ at hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hq
  obtain ⟨⟨hqle, h2, h3, h5⟩, hdiv⟩ := hq
  refine ⟨hqle, h2, coprime30_of_mod (by omega) h3 h5, ?_⟩
  intro r hr h7 hr2 hdvd
  have hmem : r ∈ primes31 := prime_mem_primes31 hr h7 (hr2.trans hqle)
  exact hdiv r hmem (Nat.mod_eq_zero_of_dvd hdvd)

private lemma main_range (m : ℕ) (hlo : 5350 < m) (hhi : m ≤ 10700) :
    ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
      (p = 3 ∨ p = 5 ∨ Nat.Coprime p 30) ∧ Nat.Coprime (2 * m - p) 30 ∧
      (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
      (∀ r : ℕ, r.Prime → 7 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p)) := by
  have ht : targetMask.testBit m = true := targetMask_testBit hlo hhi
  have hc : coverMask.testBit m = true := by
    have h1 : (coverMask &&& targetMask).testBit m = true := by rw [cover_ok]; exact ht
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    exact h1.1
  have hqc_ex := foldl_or_testBit (maskOfList (fun q ↦ pMask <<< (q / 2 + 1))) qChunks 0 m hc
  rcases hqc_ex with h0 | ⟨qc, hqc_mem, hqc_bit⟩
  · simp at h0
  have hq_ex := foldl_or_testBit (fun q ↦ pMask <<< (q / 2 + 1)) qc 0 m hqc_bit
  rcases hq_ex with h0 | ⟨q, hq_mem, hq_bit⟩
  · simp at h0
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hq_bit
  obtain ⟨hle_m, hp_bit⟩ := hq_bit
  have hpc_ex := foldl_or_testBit (maskOfList (fun p ↦ 1 <<< (p / 2))) pChunks 0 (m - (q / 2 + 1)) hp_bit
  rcases hpc_ex with h0 | ⟨pc, hpc_mem, hpc_bit⟩
  · simp at h0
  have hp_ex := foldl_or_testBit (fun p ↦ 1 <<< (p / 2)) pc 0 (m - (q / 2 + 1)) hpc_bit
  rcases hp_ex with h0 | ⟨p, hp_mem, hbit_p⟩
  · simp at h0
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hbit_p
  have hp_ok : checkP p = true := List.all_eq_true.mp (pChunks_ok pc hpc_mem) p hp_mem
  have hq_ok : checkQ q = true := List.all_eq_true.mp (qChunks_ok qc hqc_mem) q hq_mem
  obtain ⟨hp3, hp1499, hp_odd, hp30, hp_ndvd⟩ := checkP_spec hp_ok
  obtain ⟨hq_le, hq_odd, hq30, hq_ndvd⟩ := checkQ_spec hq_ok
  have hsum : 2 * m - p = q := by omega
  refine ⟨p, hp3, by omega, hp30, ?_, hp_ndvd, ?_⟩
  · rw [hsum]; exact hq30
  · rw [hsum]; exact hq_ndvd

end GoldbachRange10700

theorem OMA.solution :
    OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  GoldbachRange10700.main_range
