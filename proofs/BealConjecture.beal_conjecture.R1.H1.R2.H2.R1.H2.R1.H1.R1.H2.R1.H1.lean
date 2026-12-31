import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

namespace BealAux

def F (u : ℕ) : ℕ := (u ^ 5 + (675 - u) ^ 5) / 675

def noCube (m x : ℕ) : Bool := (List.range m).all (fun r => x != 5 * r ^ 3 % m)

def mods : List ℕ := [7, 9, 13, 19, 27, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139,
  151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349]

def checkU (u : ℕ) : Bool :=
  Nat.gcd u (675 - u) != 1 || mods.any (fun m => noCube m (F u % m))

theorem check_all_b : (List.range 263).all (fun i => checkU (338 + i)) = true := by
  decide +kernel

theorem check_all : ∀ i ∈ List.range 263, checkU (338 + i) = true :=
  List.all_eq_true.mp check_all_b

theorem noCube_spec {m x t : ℕ} (hm : 0 < m) (h : noCube m x = true)
    (hx : x = 5 * t ^ 3 % m) : False := by
  unfold noCube at h
  have h1 := List.all_eq_true.mp h (t % m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have h2 : x ≠ 5 * (t % m) ^ 3 % m := bne_iff_ne.mp h1
  apply h2
  rw [hx, Nat.mul_mod 5 (t ^ 3) m, Nat.pow_mod t 3 m, Nat.mul_mod 5 ((t % m) ^ 3) m]

end BealAux

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro u v s t hu1 hu2 hv hvu hcop h5u h5v hs3 ht hto ht10 hst hus hvs h5t hq hlt hcheb hS hnorm he h3 h25 heq
  have hs : s = 3 := by
    by_contra hne
    have h4 : 4 ≤ s := by omega
    have h64 : 64 ≤ s ^ 3 := by
      calc (64:ℕ) = 4 ^ 3 := by norm_num
        _ ≤ s ^ 3 := Nat.pow_le_pow_left h4 3
    omega
  subst hs
  norm_num at hS
  have hv' : v = 675 - u := by omega
  have hu338 : 338 ≤ u := by omega
  have hF : BealAux.F u = 5 * t ^ 3 := by
    unfold BealAux.F
    rw [← hv', ← hS]
    exact heq
  have hc := BealAux.check_all (u - 338) (List.mem_range.mpr (by omega))
  rw [show 338 + (u - 338) = u by omega] at hc
  rw [BealAux.checkU, Bool.or_eq_true] at hc
  rcases hc with hg | hc
  · rw [← hv'] at hg
    exact bne_iff_ne.mp hg hcop
  · rw [List.any_eq_true] at hc
    obtain ⟨m, hm, hnc⟩ := hc
    have hm0 : 0 < m := by
      simp [BealAux.mods] at hm
      omega
    exact BealAux.noCube_spec hm0 hnc (by rw [hF])
