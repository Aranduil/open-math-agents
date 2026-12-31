import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1_H1

private theorem nth_zero : Nat.nth Nat.Prime 0 = 2 := by
  have hp : Nat.Prime 2 := by decide
  have hc : Nat.count Nat.Prime 2 = 0 := by decide
  rw [← hc, Nat.nth_count hp]

private theorem nth_one : Nat.nth Nat.Prime 1 = 3 := by
  have hp : Nat.Prime 3 := by decide
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rw [← hc, Nat.nth_count hp]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem count_457 : Nat.count Nat.Prime 457 = 87 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem nth_87 : Nat.nth Nat.Prime 87 = 457 := by
  have hp : Nat.Prime 457 := by decide +kernel
  rw [← count_457, Nat.nth_count hp]

private theorem nth_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem nth_odd {r : ℕ} (hr : 1 ≤ r) : Nat.nth Nat.Prime r % 2 = 1 := by
  have hgt : 2 < Nat.nth Nat.Prime r := by
    rw [← nth_zero]
    exact nth_strictMono (by omega)
  have hp : (Nat.nth Nat.Prime r).Prime := Nat.prime_nth_prime r
  rcases hp.eq_two_or_odd with h2 | hodd
  · omega
  · exact hodd

theorem proved_H1 :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k n hk hkn hm hi hbad
  have h457 : 457 ≤ Nat.nth Nat.Prime n := by
    rw [← nth_87]
    exact nth_strictMono.monotone (by omega)
  have hon : Nat.nth Nat.Prime n % 2 = 1 := nth_odd (by omega)
  have hok : Nat.nth Nat.Prime k % 2 = 1 := nth_odd (by omega)
  have honk : Nat.nth Nat.Prime (n + k) % 2 = 1 := nth_odd (by omega)
  have hk4 : Nat.nth Nat.Prime (k - 1) + 4 ≤ Nat.nth Nat.Prime k := by
    have h1 := (hi 1 (by omega) (by omega)).1
    rw [nth_one] at h1
    have hok1 : Nat.nth Nat.Prime (k - 1) % 2 = 1 := nth_odd (by omega)
    omega
  have hn4 : Nat.nth Nat.Prime (n - 1) + 4 ≤ Nat.nth Nat.Prime n := by
    have hm1 := hm (n - 1) (by omega) (by omega)
    have hon1 : Nat.nth Nat.Prime (n - 1) % 2 = 1 := nth_odd (by omega)
    have honk1 : Nat.nth Nat.Prime (n - 1 + k) % 2 = 1 := nth_odd (by omega)
    have hlt_nk : Nat.nth Nat.Prime (n - 1 + k) < Nat.nth Nat.Prime (n + k) :=
      nth_strictMono (by omega)
    omega
  have hcomp : ¬ Nat.Prime (Nat.nth Nat.Prime n - 2) := by
    intro hp2
    let c := Nat.count Nat.Prime (Nat.nth Nat.Prime n - 2)
    have hnc : Nat.nth Nat.Prime c = Nat.nth Nat.Prime n - 2 := Nat.nth_count hp2
    have hclt : c < n := by
      by_contra! hge
      have hle := nth_strictMono.monotone hge
      omega
    have hcle : Nat.nth Nat.Prime c ≤ Nat.nth Nat.Prime (n - 1) :=
      nth_strictMono.monotone (by omega)
    omega
  have hdiam : Nat.nth Nat.Prime (n + k) + 3 ≤ Nat.nth Nat.Prime n + Nat.nth Nat.Prime k := by
    omega
  refine ⟨h457, hon, hk4, hn4, hcomp, hdiam, ?_, ?_, ?_⟩
  · intro j _
    have hle : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + j) :=
      nth_strictMono.monotone (by omega)
    have hoj : Nat.nth Nat.Prime (n + j) % 2 = 1 := nth_odd (by omega)
    omega
  · intro m hm9 hmn
    have hlt := hm m hm9 hmn
    have hom : Nat.nth Nat.Prime m % 2 = 1 := nth_odd (by omega)
    have homk : Nat.nth Nat.Prime (m + k) % 2 = 1 := nth_odd (by omega)
    omega
  · intro i hi0 hik
    obtain ⟨hsolo, hpref, _⟩ := hi i hi0 hik
    obtain ⟨_, _, hsuf⟩ := hi (k - i) (by omega) (by omega)
    rw [show k - (k - i) = i by omega, show n + k - (k - i) = n + i by omega] at hsuf
    have hoi : Nat.nth Nat.Prime i % 2 = 1 := nth_odd (by omega)
    have hoki : Nat.nth Nat.Prime (k - i) % 2 = 1 := nth_odd (by omega)
    have honi : Nat.nth Nat.Prime (n + i) % 2 = 1 := nth_odd (by omega)
    exact ⟨by omega, by omega, by omega⟩

end OMA.P_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1_H2_R1_H2_R1_H1.proved_H1
