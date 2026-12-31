import OMAReductions.R_oeis_a362450_R1_H2_R1_H2_R1

-- Reduction oeis-a362450.R1.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- The strip and the base-to-apex argument for bound 2 are due to @Zihanbubu.
-- Here the bound changes at each checkpoint and the whole base is recovered
-- when a positive bound is attained.

namespace OMA.R_oeis_a362450_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a362450 Finset

private lemma start_bound (N u : ℕ) (hu : u ≤ 4*N) :
    T 0 u ≤ (2 * Nat.sqrt (4*N+1) + 6) + 2 := by
  let s := Nat.sqrt (4*N+1)
  let A := range (s+1)
  have sub : (u+1).divisors ⊆ A ∪ A.image (fun x => (u+1)/x) := by
    intro y hy
    obtain ⟨x,hx⟩ := Nat.dvd_of_mem_divisors hy
    by_cases hs : y ≤ s
    · exact mem_union_left _ (mem_range.mpr (by omega))
    have small : x ≤ s := by
      by_contra! hh
      have low : (s+1)*(s+1) ≤ y*x := Nat.mul_le_mul (by omega) (by omega)
      have top : 4*N+1 < (s+1)*(s+1) := Nat.lt_succ_sqrt _
      omega
    have xp : 0 < x := by
      by_contra! h
      rw [show x = 0 by omega, Nat.mul_zero] at hx
      omega
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_range.mpr (by omega),
      by rw [hx, Nat.mul_div_cancel _ xp]⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have im : (A.image (fun x => (u+1)/x)).card ≤ A.card := card_image_le
  have ac : A.card = s+1 := card_range _
  change (u+1).divisors.card ≤ 2*s+6+2
  omega

private lemma fits (N : ℕ) (hn : 32 ≤ N) : (2 * Nat.sqrt (4*N+1) + 6) * (max 1 (N / (2 * (2 * Nat.sqrt (4*N+1) + 6)))) ≤ N := by
  have hs : (2 * Nat.sqrt (4*N+1) + 6) ≤ N := by
    have sq := Nat.sqrt_le (4*N+1)
    by_contra! h
    nlinarith
  rcases le_total (N / (2*(2 * Nat.sqrt (4*N+1) + 6))) 1 with h|h
  · rwa [max_eq_left h, Nat.mul_one]
  · rw [max_eq_right h]
    exact le_trans (Nat.mul_le_mul_right _ (show (2 * Nat.sqrt (4*N+1) + 6) ≤ 2*(2 * Nat.sqrt (4*N+1) + 6) by omega))
      (Nat.mul_div_le _ _)

private lemma cap (a b d h : ℕ) (base : ∀ j ≤ d, T a (b+j) ≤ h) :
    T (a+d) b ≤ h := by
  induction d generalizing a with
  | zero => simpa using base 0 le_rfl
  | succ d ih =>
    rw [show a+d.succ = a+1+d by omega]
    apply ih
    intro j hj
    have x := base j (by omega)
    have y := base (j+1) (by omega)
    rw [← Nat.add_assoc] at y
    rw [T]
    omega

private lemma saturation (a b d h : ℕ) (pos : 0 < h)
    (base : ∀ j ≤ d, T a (b+j) ≤ h) (hit : T (a+d) b = h) :
    (∀ j ≤ d, T a (b+j) = 0 ∨ T a (b+j) = h) ∧ ∃ j ≤ d, T a (b+j) = h := by
  induction d generalizing a with
  | zero =>
    simp only [Nat.add_zero] at hit
    exact ⟨fun j hj => Or.inr (by rw [show j = 0 by omega, Nat.add_zero, hit]), 0, le_rfl, hit⟩
  | succ d ih =>
    rw [show a+d.succ = a+1+d by omega] at hit
    have bd (j : ℕ) (hj : j ≤ d) : T (a+1) (b+j) ≤ h := by
      have x := base j (by omega)
      have y := base (j+1) (by omega)
      rw [← Nat.add_assoc] at y
      rw [T]
      omega
    obtain ⟨bin, r, hr, e⟩ := ih (a+1) bd hit
    have same (j : ℕ) (hj : j ≤ d.succ) :
        (T a (b+j) = 0 ∨ T a (b+j) = h) ↔ (T a b = 0 ∨ T a b = h) := by
      induction j with
      | zero => simp
      | succ j ij =>
        rw [← ij (by omega)]
        have x := base j (by omega)
        have y := base (j+1) hj
        have z := bin j (by omega)
        rw [T] at z
        rw [← Nat.add_assoc] at y
        rw [show b+j.succ = b+j+1 by omega]
        omega
    have x := base r (by omega)
    have y := base (r+1) (by omega)
    rw [← Nat.add_assoc] at y
    rw [T] at e
    have key := (same r (by omega)).mp (by omega)
    refine ⟨fun j hj => (same j hj).mpr key, ?_⟩
    by_cases high : T a (b+r) = h
    · exact ⟨r,by omega,high⟩
    · exact ⟨r+1,by omega,by rw [← Nat.add_assoc]; omega⟩

private lemma small (k j : ℕ) (hk : k < 5) (lo : 2^k ≤ j) (hi : j ≤ 3*2^k) :
    T (2^k) j ≤ 2 := by
  interval_cases k <;> norm_num at lo hi ⊢ <;> interval_cases j <;> decide +kernel

/-- For even levels, an odd entry suffices. Its parity can be read from
the square indicators in the initial row. -/
def H1 : Prop := ∀ k : ℕ, 5 ≤ k → let N := 2^k
  ∀ i < (2 * Nat.sqrt (4*N+1) + 6), ((2 * Nat.sqrt (4*N+1) + 6) + 2 - i) % 2 = 0 →
  let d := (max 1 (N / (2 * (2 * Nat.sqrt (4*N+1) + 6))))
  let h := (2 * Nat.sqrt (4*N+1) + 6) + 2 - i
  ∀ b : ℕ, N ≤ b → b + (i+1)*d ≤ 4*N →
    (∃ j ≤ d, T (i*d) (b+j) = h) →
    ∃ j ≤ d, T (i*d) (b+j) ≠ 0 ∧ T (i*d) (b+j) ≠ h

/-- For odd levels the exceptional alphabet consists of one even and one
odd value, so parity alone cannot certify the condition. -/
def H2 : Prop := ∀ k : ℕ, 5 ≤ k → let N := 2^k
  ∀ i < (2 * Nat.sqrt (4*N+1) + 6), ((2 * Nat.sqrt (4*N+1) + 6) + 2 - i) % 2 = 1 →
  let d := (max 1 (N / (2 * (2 * Nat.sqrt (4*N+1) + 6))))
  let h := (2 * Nat.sqrt (4*N+1) + 6) + 2 - i
  ∀ b : ℕ, N ≤ b → b + (i+1)*d ≤ 4*N →
    (∃ j ≤ d, T (i*d) (b+j) = h) →
    ∃ j ≤ d, T (i*d) (b+j) ≠ 0 ∧ T (i*d) (b+j) ≠ h

theorem main : H1 → H2 → OMA.R_oeis_a362450_R1_H2_R1_H2_R1.H2 := by
  intro he ho k j lo hi
  by_cases hk : k < 5
  · exact small k j hk lo hi
  let N := 2^k
  let c := (2 * Nat.sqrt (4*N+1) + 6)
  let d := (max 1 (N / (2 * (2 * Nat.sqrt (4*N+1) + 6))))
  have fit : c*d ≤ N := fits N (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 5 ≤ k by omega))
  have descend (i : ℕ) (ic : i ≤ c) : ∀ b : ℕ, N ≤ b → b + i*d ≤ 4*N →
      T (i*d) b ≤ c+2-i := by
    induction i with
    | zero =>
      intro b _ hb
      simpa [c] using start_bound N b (by omega)
    | succ i ih =>
      intro b bn top
      have mix : let d := (max 1 (N / (2 * (2 * Nat.sqrt (4*N+1) + 6))))
        let h := (2 * Nat.sqrt (4*N+1) + 6) + 2 - i
        ∀ b : ℕ, N ≤ b → b + (i+1)*d ≤ 4*N →
          (∃ j ≤ d, T (i*d) (b+j) = h) →
          ∃ j ≤ d, T (i*d) (b+j) ≠ 0 ∧ T (i*d) (b+j) ≠ h := by
        rcases Nat.mod_two_eq_zero_or_one (c+2-i) with ev|od
        · exact he k (by omega) i ic ev
        · exact ho k (by omega) i ic od
      have out := mix b bn top
      rw [Nat.succ_mul] at top ⊢
      have bd (r : ℕ) (hr : r ≤ d) : T (i*d) (b+r) ≤ c+2-i :=
        ih (by omega) _ (by omega) (by omega)
      have upper := cap _ _ _ _ bd
      by_contra! high
      obtain ⟨bin, existsHigh⟩ := saturation _ _ _ _ (by omega) bd (by omega)
      obtain ⟨r,hr,nz,ne⟩ := out existsHigh
      exact (bin r hr).elim nz ne
  change N ≤ j at lo
  change j ≤ 3*N at hi
  change T N j ≤ 2
  rw [show N = c*d + (N-c*d) from (Nat.add_sub_of_le fit).symm]
  apply cap
  intro r hr
  have h := descend c le_rfl (j+r) (by omega) (by omega)
  omega

end OMA.R_oeis_a362450_R1_H2_R1_H2_R1_H2_R1
