import OMAReductions.R_oeis_a247821_R1_H2_R1_H1_R1_H1_R1

namespace OMA.P_oeis_a247821_R1_H2_R1_H1_R1_H1_R1_H1

open ArithmeticFunction

private def isqrtB (s : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | d + 1, lo =>
    let mid := lo + 2 ^ d
    if mid * mid ≤ s then isqrtB s d mid else isqrtB s d lo

private lemma isqrtB_sq (r : ℕ) : ∀ d lo, lo ≤ r → r < lo + 2 ^ d → isqrtB (r * r) d lo = r := by
  intro d
  induction d with
  | zero =>
    intro lo h1 h2
    simp only [isqrtB]
    omega
  | succ d ih =>
    intro lo h1 h2
    simp only [isqrtB]
    by_cases hmid : lo + 2 ^ d ≤ r
    · have hsq : (lo + 2 ^ d) * (lo + 2 ^ d) ≤ r * r := Nat.mul_le_mul hmid hmid
      rw [if_pos hsq]
      exact ih (lo + 2 ^ d) hmid (by omega)
    · have hlt : r < lo + 2 ^ d := by omega
      have hsq : ¬ (lo + 2 ^ d) * (lo + 2 ^ d) ≤ r * r := by
        have : r * r < (lo + 2 ^ d) * (lo + 2 ^ d) := Nat.mul_lt_mul'' hlt hlt
        omega
      rw [if_neg hsq]
      exact ih lo h1 hlt

private def sumPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => sumPow2 f d lo + sumPow2 f d (lo + 2 ^ d)

private lemma sumPow2_eq (f : ℕ → ℕ) : ∀ d lo,
    sumPow2 f d lo = ∑ x ∈ Finset.Ico lo (lo + 2 ^ d), f x := by
  intro d
  induction d with
  | zero => intro lo; simp [sumPow2]
  | succ d ih =>
    intro lo
    simp only [sumPow2, ih]
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2; omega

private def sigmaFast (m : ℕ) : ℕ :=
  sumPow2 (fun d => if 1 ≤ d && d ≤ m && m % d == 0 then d else 0) 8 0

private lemma sigmaFast_eq (m : ℕ) (hm : 0 < m) (hhi : m < 256) :
    sigmaFast m = sigma 1 m := by
  rw [sigmaFast, sumPow2_eq, sigma_apply, ← Finset.sum_filter]
  have hdiv : (Finset.Ico 0 (0 + 2 ^ 8)).filter (fun d => (decide (1 ≤ d) && decide (d ≤ m) && (m % d == 0)) = true) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨_, ⟨_, _⟩, hmod⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
    · rintro ⟨hd, _⟩
      have h1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hm
      have h2 : d ≤ m := Nat.le_of_dvd hm hd
      exact ⟨⟨Nat.zero_le d, by omega⟩, ⟨h1, h2⟩, Nat.mod_eq_zero_of_dvd hd⟩
  rw [hdiv]
  simp

private def allPow2 (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allPow2 P d lo && allPow2 P d (lo + 2 ^ d)

private lemma allPow2_spec (P : ℕ → Bool) : ∀ d lo,
    allPow2 P d lo = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → P x = true := by
  intro d
  induction d with
  | zero =>
    intro lo h x h1 h2
    have hx : x = lo := by omega
    subst hx; exact h
  | succ d ih =>
    intro lo h x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hx : x < lo + 2 ^ d
    · exact ih lo h.1 x h1 hx
    · exact ih (lo + 2 ^ d) h.2 x (by omega) (by omega)

private def checkPred (m : ℕ) : Bool :=
  if 1 < m && m ≤ 150 && m % 2 == 1 && m != 81 then
    let s := sigmaFast m
    decide (s < 4096) && (s % 2 == 0 || (isqrtB s 6 0) * (isqrtB s 6 0) != s)
  else true

private lemma check_all : allPow2 checkPred 8 0 = true := by decide

end OMA.P_oeis_a247821_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro m r hle hm_odd hm_gt hnp _ hr_odd hsig _ _
  exfalso
  by_cases h81 : m = 81
  · subst h81
    exact hnp ⟨3, 4, Nat.prime_three.prime, by omega, by norm_num⟩
  · have hm_mod : m % 2 = 1 := by rcases hm_odd with ⟨k, rfl⟩; omega
    have hchk := OMA.P_oeis_a247821_R1_H2_R1_H1_R1_H1_R1_H1.allPow2_spec
      OMA.P_oeis_a247821_R1_H2_R1_H1_R1_H1_R1_H1.checkPred 8 0
      OMA.P_oeis_a247821_R1_H2_R1_H1_R1_H1_R1_H1.check_all m (Nat.zero_le m) (by omega)
    simp only [OMA.P_oeis_a247821_R1_H2_R1_H1_R1_H1_R1_H1.checkPred] at hchk
    have hcond : (decide (1 < m) && decide (m ≤ 150) && (m % 2 == 1) && (m != 81)) = true := by
      simp [hm_gt, hle, hm_mod, h81]
    rw [if_pos hcond] at hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
    rw [OMA.P_oeis_a247821_R1_H2_R1_H1_R1_H1_R1_H1.sigmaFast_eq m (by omega) (by omega), hsig] at hchk
    rcases hchk with ⟨hlt, heven | hnsq⟩
    · rcases hr_odd with ⟨t, rfl⟩
      have : (2 * t + 1) ^ 2 % 2 = 1 := by ring_nf; omega
      omega
    · have hr64 : r < 0 + 2 ^ 6 := by nlinarith
      have hrt := OMA.P_oeis_a247821_R1_H2_R1_H1_R1_H1_R1_H1.isqrtB_sq r 6 0 (Nat.zero_le r) hr64
      rw [sq] at hnsq
      rw [hrt] at hnsq
      exact hnsq rfl
