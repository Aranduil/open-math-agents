import OMAReductions.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1

-- Credit: @Takagi-Masao
-- Period three, pattern F T T. Two even starts six apart suffice.
open OMA.S_oeis_a262922

namespace ThreeStep

/-- At an even F position, put c = n + 2 + R. After two additions
and one division the value drops by at most two and cannot increase. -/
def Bounds (c v z : ℕ) : Prop :=
  (v = c+2 ∧ z = c+1) ∨
  (2*c+1 ≤ v ∧ v ≤ 2*c+5 ∧ 2*c+1 ≤ z ∧ z ≤ 2*c+3)

lemma block_bounds {c v z d : ℕ} (hc : 50 ≤ c) (hv : c ≤ v+1)
    (hz : z ≤ v) (hd : v ≤ z+2) (he : d*z = v+2*c+1) :
    Bounds c v z := by
  unfold Bounds
  by_cases h : 4 ≤ d
  · have h4 := Nat.mul_le_mul_right z h
    omega
  interval_cases d <;> omega

/-- Between consecutive even F positions the middle quotient q must
account for the input of the second block. In the small case q = 3
would force a divisor strictly between half the modulus and the modulus. -/
lemma bridge {n R c v z q x y e : ℕ} (hc : c = n+2+R) (hn : 4*R+100 ≤ n)
    (h₀ : Bounds c v z) (h₁ : Bounds (c+6) x y)
    (hd : z ≤ x+2) (hx : x = q+c+5)
    (he : e*q = z+c+3) (hediv : e ∣ n+6) : False := by
  rcases h₁ with ⟨h, _⟩ | ⟨h, h', _⟩
  · have hq : q = 3 := by omega
    rw [hq] at he
    have hz : c+1 ≤ z := by unfold Bounds at h₀; omega
    obtain ⟨k, hk⟩ := hediv
    by_cases h2 : 2 ≤ k
    · have := Nat.mul_le_mul_left e h2
      omega
    · interval_cases k <;> omega
  · have hq : c+8 ≤ q ∧ q ≤ c+12 := by omega
    by_cases h3 : 3 ≤ e
    · have := Nat.mul_le_mul_right q h3
      omega
    unfold Bounds at h₀
    interval_cases e <;> omega

lemma add {R u n : ℕ} (h : (sequence R u n).gcd (n+2) = 1) :
    sequence R u (n+1) = sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos h]

lemma step (R u n : ℕ) :
    sequence R u (n+1) = sequence R u n + (n+2) + R ∨
    ∃ d, d ∣ n+2 ∧ d * sequence R u (n+1) = sequence R u n := by
  by_cases h : (sequence R u n).gcd (n+2) = 1
  · exact Or.inl (add h)
  refine Or.inr ⟨_, Nat.gcd_dvd_right (sequence R u n) (n+2), ?_⟩
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_neg h, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

/-- A true position immediately before F supplies the upper bound.
The growth at F supplies the lower bound. -/
lemma window {R u M K : ℕ}
    (hf : ∀ k, (sequence R u (M+3*k)).gcd (M+3*k+2) = 1 ∧
      sequence R u (M+3*k+1) < sequence R u (M+3*k+4))
    (ht : ∀ k, (sequence R u (M+3*k+2)).gcd (M+3*k+4) ≠ 1 ∨
      sequence R u (M+3*k+6) ≤ sequence R u (M+3*k+3))
    (ho : ∀ k ≥ K, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (t n : ℕ) (heq : n = M+3*t+3) (hp : n%2 = 0) (hn : 2*K+50 ≤ n) :
    Bounds (n+2+R) (sequence R u n) (sequence R u (n+3)) := by
  have oddAdd (i : ℕ) (hi : 2*K < i) (hp' : i%2 = 1) :
      (sequence R u i).gcd (i+2) = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, i = 2*j+1 := ⟨i/2, by omega⟩
    exact ho j (by omega)
  have prev := oddAdd (M+3*t+2) (by omega) (by omega)
  have hz : sequence R u (n+3) ≤ sequence R u n := by
    rw [heq]
    exact (ht t).resolve_left (fun h => h prev)
  have hv : n+2+R ≤ sequence R u n + 1 := by
    rw [heq, add prev]
    omega
  have f0 : (sequence R u n).gcd (n+2) = 1 ∧
      sequence R u (n+1) < sequence R u (n+4) := by
    rw [heq]; exact hf (t+1)
  have f1 : (sequence R u (n+3)).gcd (n+5) = 1 := by
    rw [heq]; exact (hf (t+2)).1
  have a := add f0.1
  have b := add (oddAdd (n+1) (by omega) (by omega))
  have a' := add (n := n+3) f1
  change sequence R u (n+2) = sequence R u (n+1) + (n+3) + R at b
  change sequence R u (n+4) = sequence R u (n+3) + (n+5) + R at a'
  have h := f0.2
  rcases step R u (n+2) with ha | ⟨d, _, hd⟩
  · change sequence R u (n+3) = sequence R u (n+2) + (n+4) + R at ha
    omega
  · change d * sequence R u (n+3) = sequence R u (n+2) at hd
    exact block_bounds (d := d) (by omega) hv hz (by omega) (by omega)

theorem noOddAdds {R u M K : ℕ}
    (hf : ∀ k, (sequence R u (M+3*k)).gcd (M+3*k+2) = 1 ∧
      sequence R u (M+3*k+1) < sequence R u (M+3*k+4))
    (ht : ∀ k, (sequence R u (M+3*k+2)).gcd (M+3*k+4) ≠ 1 ∨
      sequence R u (M+3*k+6) ≤ sequence R u (M+3*k+3))
    (ho : ∀ k ≥ K, (sequence R u (2*k+1)).gcd (2*k+3) = 1) : False := by
  obtain ⟨t, n, heq, hp, hn⟩ : ∃ t n : ℕ, n = M+3*t+3 ∧ n%2 = 0 ∧ 2*K+4*R+100 ≤ n := by
    let t := M+1+2*(K+R+50)
    exact ⟨t, M+3*t+3, rfl, by dsimp [t]; omega, by dsimp [t]; omega⟩
  have h₀ := window hf ht ho t n heq hp (by omega)
  have h₁ := window hf ht ho (t+2) (n+6) (by omega) (by omega) (by omega)
  rw [show n+6+2+R = n+2+R+6 by omega] at h₁
  have a : sequence R u (n+4) = sequence R u (n+3) + (n+5) + R := by
    rw [heq]; exact add (hf (t+2)).1
  have b : sequence R u (n+7) = sequence R u (n+6) + (n+8) + R := by
    rw [heq]; exact add (hf (t+3)).1
  have growth : sequence R u (n+4) < sequence R u (n+7) := by
    rw [heq]; exact (hf (t+2)).2
  have odd5 : (sequence R u (n+5)).gcd (n+7) = 1 := by
    have hh := ho (n/2+2) (by omega)
    rwa [show 2*(n/2+2)+1 = n+5 by omega, show 2*(n/2+2)+3 = n+7 by omega] at hh
  have w : sequence R u (n+6) = sequence R u (n+5) + (n+7) + R := add (n := n+5) odd5
  rcases step R u (n+4) with ha | ⟨e, he, hmul⟩
  · change sequence R u (n+5) = sequence R u (n+4) + (n+6) + R at ha
    unfold Bounds at h₁
    omega
  · change e * sequence R u (n+5) = sequence R u (n+4) at hmul
    exact bridge (n := n) (R := R) (e := e) (q := sequence R u (n+5))
      rfl (by omega) h₀ h₁ (by omega) (by omega) (by omega) he

end ThreeStep

theorem OMA.solution : OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1.H3 := by
  intro R u M K _ _ _ pat oddAdd _ _ _
  exact ThreeStep.noOddAdds (M := M) (fun k => (pat k).1) (fun k => (pat k).2.2) oddAdd
