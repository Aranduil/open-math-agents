import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

open OeisA261307

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem zeros : ∀ i : Fin 600, a (601+i.val) = 0 → 601+i.val = 899 := by
  decide +kernel

-- The transition must use the greatest remaining non-coprime argument.
private lemma advance {x y X Y d z g : ℕ}
    (h : 1 < d ∧ X + d ≤ x ∧ Y + 7*(d-1) = y ∧ d = Nat.gcd (X+d) y ∧
      ∀ t, X+d < t → t ≤ x → Nat.gcd t y = 1)
    (hz : z ≤ x) (hg : Nat.gcd z y = g) (hgt : 1 < g)
    (hgap : ∀ i : Fin (x-z), Nat.gcd (z+1+i.val) y = 1) :
    X = z-g ∧ Y = y-7*(g-1) := by
  obtain ⟨hd, hx, hy, he, hmax⟩ := h
  have eq : X+d = z := by
    rcases lt_trichotomy (X+d) z with hlt | eq | hlt
    · have := hmax z hlt hz
      omega
    · exact eq
    · let i : Fin (x-z) := ⟨X+d-(z+1), by omega⟩
      have hi := hgap i
      rw [show z+1+i.val = X+d by dsimp [i]; omega] at hi
      omega
  rw [eq, hg] at he
  omega

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m q S k lo hi _ hm hq _ _ u b d hu hb step _ limit
  let i : Fin 600 := ⟨m-601, by omega⟩
  have he : 601+i.val = m := by dsimp [i]; omega
  have z := zeros i
  rw [he] at z
  have hq' : q = 6299 := by have := z hm; omega
  rw [hq'] at hu hb limit
  have u0 : u 0 = 6299 := by omega
  have b0 : b 0 = 50399 := by omega
  have k0 : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, b0] at limit
    omega
  have h0 := step 0 k0
  rw [u0, b0] at h0
  obtain ⟨u1, b1⟩ := advance (z := 6262) (g := 101) h0
    (by decide) (by decide) (by decide) (by decide +kernel)
  change u 1 = 6161 at u1
  change b 1 = 49699 at b1
  have k1 : 1 < k := by
    by_contra! h
    rw [show k = 1 by omega, b1] at limit
    omega
  have h1 := step 1 k1
  rw [u1, b1] at h1
  obtain ⟨u2, b2⟩ := advance (z := 6149) (g := 13) h1
    (by decide) (by decide) (by decide) (by decide +kernel)
  change u 2 = 6136 at u2
  change b 2 = 49615 at b2
  have k2 : 2 < k := by
    by_contra! h
    rw [show k = 2 by omega, b2] at limit
    omega
  have h2 := step 2 k2
  rw [u2, b2] at h2
  obtain ⟨u3, b3⟩ := advance (z := 6135) (g := 5) h2
    (by decide) (by decide) (by decide) (by decide +kernel)
  change u 3 = 6130 at u3
  change b 3 = 49587 at b3
  have k3 : 3 < k := by
    by_contra! h
    rw [show k = 3 by omega, b3] at limit
    omega
  have h3 := step 3 k3
  rw [u3, b3] at h3
  obtain ⟨u4, b4⟩ := advance (z := 6129) (g := 3) h3
    (by decide) (by decide) (by decide) (by decide +kernel)
  change u 4 = 6126 at u4
  change b 4 = 49573 at b4
  have k4 : 4 < k := by
    by_contra! h
    rw [show k = 4 by omega, b4] at limit
    omega
  have h4 := step 4 k4
  rw [u4, b4] at h4
  obtain ⟨u5, b5⟩ := advance (z := 6052) (g := 89) h4
    (by decide) (by decide) (by decide) (by decide +kernel)
  change u 5 = 5963 at u5
  change b 5 = 48957 at b5
  have k5 : 5 < k := by
    by_contra! h
    rw [show k = 5 by omega, b5] at limit
    omega
  have h5 := step 5 k5
  rw [u5, b5] at h5
  obtain ⟨u6, b6⟩ := advance (z := 5961) (g := 3) h5
    (by decide) (by decide) (by decide) (by decide +kernel)
  change u 6 = 5958 at u6
  change b 6 = 48943 at b6
  have k6 : 6 < k := by
    by_contra! h
    rw [show k = 6 by omega, b6] at limit
    omega
  have h6 := step 6 k6
  rw [u6, b6] at h6
  obtain ⟨u7, b7⟩ := advance (z := 5950) (g := 17) h6
    (by decide) (by decide) (by decide) (by decide +kernel)
  change u 7 = 5933 at u7
  change b 7 = 48831 at b7
  have k7 : 7 < k := by
    by_contra! h
    rw [show k = 7 by omega, b7] at limit
    omega
  have h7 := step 7 k7
  rw [u7, b7] at h7
  obtain ⟨u8, b8⟩ := advance (z := 5931) (g := 3) h7
    (by decide) (by decide) (by decide) (by decide +kernel)
  change u 8 = 5928 at u8
  change b 8 = 48817 at b8

  have k8 : 8 < k := by
    by_contra! h
    rw [show k = 8 by omega, b8] at limit
    omega
  obtain ⟨hd, hx, _, hdg, _⟩ := step 8 k8
  rw [u8] at hx
  rw [b8] at hdg
  have hdv : d 8 ∣ 48817 := hdg.symm ▸ Nat.gcd_dvd_right _ _
  have hp : Nat.Prime 48817 := by norm_num
  rcases (Nat.dvd_prime hp).mp hdv with h | h <;> omega
