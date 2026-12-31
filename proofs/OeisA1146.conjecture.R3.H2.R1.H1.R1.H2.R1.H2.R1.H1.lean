import OMAReductions.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.A1146R3Range1200

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, b, k, m, acc =>
    if k = 0 then acc % m
    else powModAux fuel ((b * b) % m) (k / 2) m (if k % 2 = 1 then (acc * b) % m else acc % m)

private lemma powModAux_eq : ∀ fuel b k m acc, k < 2 ^ fuel →
    powModAux fuel b k m acc = (acc * b ^ k) % m
  | 0, b, k, m, acc, hk => by
    have : k = 0 := by omega
    subst this
    simp [powModAux]
  | fuel + 1, b, k, m, acc, hk => by
    unfold powModAux
    split_ifs with h0 h1
    · subst h0; simp
    · rw [powModAux_eq fuel ((b * b) % m) (k / 2) m ((acc * b) % m) (by omega)]
      have hk2 : k = 2 * (k / 2) + 1 := by omega
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      congr 1
      conv_rhs => rw [hk2, pow_add, pow_one]
      rw [← sq, ← pow_mul]
      ring
    · rw [powModAux_eq fuel ((b * b) % m) (k / 2) m (acc % m) (by omega)]
      have hk2 : k = 2 * (k / 2) := by omega
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      congr 1
      conv_rhs => rw [hk2]
      rw [← sq, ← pow_mul]

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | k + 1, s => allPow2 f k s && allPow2 f k (s + 2 ^ k)

private lemma allPow2_spec (f : ℕ → Bool) :
    ∀ k s i, allPow2 f k s = true → i < 2 ^ k → f (s + i) = true
  | 0, s, i, h, hi => by
    have : i = 0 := by omega
    subst this
    simpa [allPow2] using h
  | k + 1, s, i, h, hi => by
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : i < 2 ^ k
    · exact allPow2_spec f k s i h.1 hlt
    · have := allPow2_spec f k (s + 2 ^ k) (i - 2 ^ k) h.2 (by omega)
      rwa [show s + 2 ^ k + (i - 2 ^ k) = s + i by omega] at this

private def check (t : ℕ) : Bool :=
  if t ≤ 600 then
    let k := 2 * t
    powModAux 11 2 k (k ^ 4 - 1) 1 != 1
  else true

private theorem checked : allPow2 check 9 301 = true := by
  decide +kernel

end OMA.A1146R3Range1200

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k q hlo hhi _ hd _ _ _
  by_cases hodd : k % 2 = 1
  · exfalso
    have h2k : 2 ∣ k ^ 4 - 1 := by
      have hk4 : k ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hodd]
      have hge : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k (by omega)
      omega
    have h2m : 2 ∣ 2 ^ k - 1 := dvd_trans h2k hd
    have h2pow : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  · exfalso
    have heven : k = 2 * (k / 2) := by omega
    set t := k / 2
    have hmod : 2 ^ (2 * t) % ((2 * t) ^ 4 - 1) = 1 := by
      rw [← heven]
      obtain ⟨c, hc⟩ := hd
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have h2 : 2 ^ k = (k ^ 4 - 1) * c + 1 := by omega
      have hm1 : 1 < k ^ 4 - 1 := by
        have : 2 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left (by omega) 4
        omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hm1]
    have hchk := OMA.A1146R3Range1200.allPow2_spec OMA.A1146R3Range1200.check 9 301 (t - 301)
      OMA.A1146R3Range1200.checked (by omega)
    rw [show 301 + (t - 301) = t by omega] at hchk
    simp only [OMA.A1146R3Range1200.check, show t ≤ 600 by omega, ↓reduceIte, bne_iff_ne] at hchk
    rw [OMA.A1146R3Range1200.powModAux_eq 11 2 (2 * t) ((2 * t) ^ 4 - 1) 1 (by omega),
      one_mul] at hchk
    exact hchk hmod
