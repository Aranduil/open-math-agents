import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

namespace BealP7Aux

def cbs (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f+1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) ^ 3 ≤ N then cbs N f ((lo + hi) / 2) hi
    else cbs N f lo ((lo + hi) / 2)

def icbrt (N : ℕ) : ℕ := cbs N 100 0 (N + 1)

def Qf (u : ℕ) : ℕ := (u ^ 7 + (392 - u) ^ 7) / 392

def check (u : ℕ) : Bool :=
  decide (7 * icbrt (Qf u / 7) ^ 3 < Qf u) && decide (Qf u < 7 * (icbrt (Qf u / 7) + 1) ^ 3)

theorem checkAll : ∀ k < 91, check (k + 301) = true := by decide +kernel

theorem noCube (u : ℕ) (h1 : 301 ≤ u) (h2 : u ≤ 391) (t : ℕ) :
    (u ^ 7 + (392 - u) ^ 7) / 392 ≠ 7 * t ^ 3 := by
  intro hQ
  have hc := checkAll (u - 301) (by omega)
  rw [show u - 301 + 301 = u by omega] at hc
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨h3, h4⟩ := hc
  generalize icbrt (Qf u / 7) = r at h3 h4
  have hQ' : Qf u = 7 * t ^ 3 := hQ
  rw [hQ'] at h3 h4
  have a := Nat.lt_of_mul_lt_mul_left h3
  have b := Nat.lt_of_mul_lt_mul_left h4
  have a' := (Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp a
  have b' := (Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp b
  omega

end BealP7Aux

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro u v s t hlo hhi hv hvu hcop h7u h7v hs ht ht_odd ht14 hst hus hvs h7t hprimes hlt hcheb hS hgauss hmod56 hmod42 h49
  obtain ⟨X, hX⟩ : ∃ X, s ^ 3 = X := ⟨_, rfl⟩
  rw [hX] at hS
  have h1 : s < 3 := by
    by_contra hc
    have h' : 3 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [hX] at h'
    norm_num at h'
    omega
  have h2 : 2 ≤ s := by
    by_contra hc
    have h' : s ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [hX] at h'
    norm_num at h'
    omega
  have hs2 : s = 2 := by omega
  rw [hs2] at hX
  norm_num at hX
  have hv_eq : v = 392 - u := by omega
  have hden : u + v = 392 := by omega
  rw [hden, hv_eq]
  exact BealP7Aux.noCube u (by omega) (by omega) t
