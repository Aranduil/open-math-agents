import OMAReductions.R_oeis_a056921_R1_H1_R1_H2_R1

-- Reduction oeis-a056921.R1.H1.R1.H2.R1.H2.R1 of step oeis-a056921.R1.H1.R1.H2.R1.H2
-- Credit: @sashaMSU

namespace OMA.R_oeis_a056921_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a056921

/- Write p = 4k + 1 and (Eₙ, Oₙ) = (a(2n), a(2n+1)). Starting at E₂ₖ,
move the coefficient row (C, D) backwards k steps, doubling at each
step so that its recurrence is integral and independent of p.
With (Cⱼ, Dⱼ) = r j this gives
  Cₖ Eₖ + Dₖ Oₖ ≡ 2^k E₂ₖ (mod p).
Both rows are primitive modulo p. A zero on the left would make
(Eₖ, Oₖ) and (-Dₖ, Cₖ) proportional. The two hypotheses rule this
out at infinity and in the affine chart, respectively. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c9f8605459e8b5a1affac6addb98a8bc70bd277/reductions/oeis-a056921.R1.H1.R1.lean#L7-L10 (via LTS Wiki)
private theorem even_recurrence (k : ℕ) :
    a (2 * (k + 1)) = (k + 1) * a (2 * k + 1) + a (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, a]
  rw [if_pos (by omega), show (2 * k + 2) / 2 = k + 1 by omega]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c9f8605459e8b5a1affac6addb98a8bc70bd277/reductions/oeis-a056921.R1.H1.R1.lean#L12-L15 (via LTS Wiki)
private theorem odd_recurrence (k : ℕ) :
    a (2 * (k + 1) + 1) = a (2 * (k + 1)) + a (2 * k + 1) := by
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, a]
  rw [if_neg (by omega), show 2 * k + 1 + 1 = 2 * (k + 1) by omega]

/-- The forward transition is unimodular. A common divisor of both
scaled entries must already divide the initial scale. -/
private theorem forward (p t : ℤ) (n : ℕ)
    (he : p ∣ t * a (2 * n)) (ho : p ∣ t * a (2 * n + 1)) : p ∣ t := by
  induction n with
  | zero =>
    change p ∣ t * (1 : ℤ) at ho
    rwa [Int.mul_one] at ho
  | succ n ih =>
    rw [odd_recurrence, Int.natCast_add, Int.mul_add] at ho
    have h := (Int.dvd_add_right he).mp ho
    rw [even_recurrence, Int.natCast_add, Int.natCast_mul, Int.mul_add,
      Int.mul_left_comm t] at he
    exact ih ((Int.dvd_add_right (Int.dvd_mul_of_dvd_right h)).mp he) h

private theorem cancel_two (p k : ℤ) (hp : p = 4 * k + 1) (x : ℤ)
    (h : p ∣ 2 * x) : p ∣ x := by
  have e : p * x - (2 * k) * (2 * x) = x := by grind only
  exact e ▸ Int.dvd_sub (Int.dvd_mul_of_dvd_left (Int.dvd_refl p))
    (Int.dvd_mul_of_dvd_right h)

/-- The backward transition has determinant four, a unit modulo 4k+1. -/
private theorem backward (p k : ℤ) (hp : p = 4 * k + 1) (r : ℕ → ℤ × ℤ)
    (z : r 0 = (1, 0))
    (step : ∀ j, r (j + 1) =
      (2 * ((r j).1 + (r j).2), 2 * (r j).2 - (2 * (j : ℤ) + 1) * ((r j).1 + (r j).2)))
    (t : ℤ) (n : ℕ) (hc : p ∣ (r n).1 * t) (hd : p ∣ (r n).2 * t) : p ∣ t := by
  induction n with
  | zero =>
    rw [z] at hc
    change p ∣ (1 : ℤ) * t at hc
    rwa [Int.one_mul] at hc
  | succ n ih =>
    rw [step] at hc hd
    change p ∣ 2 * ((r n).1 + (r n).2) * t at hc
    change p ∣ (2 * (r n).2 - (2 * (n : ℤ) + 1) * ((r n).1 + (r n).2)) * t at hd
    rw [Int.mul_assoc] at hc
    have hs := cancel_two p k hp _ hc
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc (2 * (n : ℤ) + 1)] at hd
    have hd' := Int.dvd_add hd
      (Int.dvd_mul_of_dvd_right (b := 2 * (n : ℤ) + 1) hs)
    rw [Int.sub_add_cancel] at hd'
    have h := cancel_two p k hp _ hd'
    rw [Int.add_mul] at hs
    exact ih ((Int.dvd_add_left h).mp hs) h

/-- The factor 2 clears the half-integer at the reflected index. -/
private theorem transport (p j n c d e o : ℤ) (hp : 2 * n + (2 * j + 1) = p)
    (h : p ∣ c * (n * o + e) + d * (n * o + e + o)) :
    p ∣ 2 * (c + d) * e + (2 * d - (2 * j + 1) * (c + d)) * o := by
  have eq : 2 * (c + d) * e + (2 * d - (2 * j + 1) * (c + d)) * o =
      2 * (c * (n * o + e) + d * (n * o + e + o)) - p * ((c + d) * o) := by
    rw [← hp]
    grind only
  rw [eq]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h) (Int.dvd_mul_right _ _)

/-- After j backward steps only the pair at 2k-j is needed. -/
private theorem meet (k : ℕ) (p : ℤ) (hp : p = 4 * (k : ℤ) + 1)
    (r : ℕ → ℤ × ℤ) (z : r 0 = (1, 0))
    (step : ∀ j, r (j + 1) =
      (2 * ((r j).1 + (r j).2), 2 * (r j).2 - (2 * (j : ℤ) + 1) * ((r j).1 + (r j).2)))
    (h : p ∣ (a (4 * k) : ℤ)) (j n : ℕ) (hn : j + n = 2 * k) :
    p ∣ (r j).1 * a (2 * n) + (r j).2 * a (2 * n + 1) := by
  induction j generalizing n with
  | zero =>
    rw [z, show 2 * n = 4 * k by omega]
    simpa only [Int.one_mul, Int.zero_mul, Int.add_zero] using h
  | succ j ih =>
    have prev := ih (n + 1) (by omega)
    rw [odd_recurrence, even_recurrence, Int.natCast_add, Int.natCast_mul,
      Int.natCast_add] at prev
    rw [step]
    exact transport p j ((n + 1 : ℕ) : ℤ) (r j).1 (r j).2
      (a (2 * n)) (a (2 * n + 1)) (by omega) prev

/-- The two denominators Oₖ and Cₖ cannot vanish simultaneously modulo p. -/
def H1 : Prop :=
  ∀ k : ℕ, Nat.Prime (4 * k + 1) → 1068 < 4 * k + 1 →
    ∀ r : ℕ → ℤ × ℤ, r 0 = (1, 0) →
      (∀ j, r (j + 1) =
        (2 * ((r j).1 + (r j).2), 2 * (r j).2 - (2 * (j : ℤ) + 1) * ((r j).1 + (r j).2))) →
      let p := 4 * (k : ℤ) + 1
      p ∣ (a (2 * k + 1) : ℤ) → ¬ p ∣ (r k).1

/-- When both denominators are nonzero, Eₖ/Oₖ and -Dₖ/Cₖ differ modulo p.
The comparison is written without division. -/
def H2 : Prop :=
  ∀ k : ℕ, Nat.Prime (4 * k + 1) → 1068 < 4 * k + 1 →
    ∀ r : ℕ → ℤ × ℤ, r 0 = (1, 0) →
      (∀ j, r (j + 1) =
        (2 * ((r j).1 + (r j).2), 2 * (r j).2 - (2 * (j : ℤ) + 1) * ((r j).1 + (r j).2))) →
      let p := 4 * (k : ℤ) + 1
      ¬ p ∣ (a (2 * k + 1) : ℤ) → ¬ p ∣ (r k).1 →
        ¬ p ∣ (r k).1 * a (2 * k) + (r k).2 * a (2 * k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a056921_R1_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ p prime bound rem hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 4 * k + 1 := ⟨p / 4, by omega⟩
  let q := 4 * (k : ℤ) + 1
  let r : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (1, 0)
    (fun j s => (2 * (s.1 + s.2), 2 * s.2 - (2 * (j : ℤ) + 1) * (s.1 + s.2)))
  rw [show 4 * k + 1 - 1 = 4 * k by omega] at hd
  have h : q ∣ (a (4 * k) : ℤ) := by
    rw [show q = ((4 * k + 1 : ℕ) : ℤ) by unfold q; omega]
    exact Int.natCast_dvd_natCast.mpr hd
  have hm := meet k q rfl r rfl (fun _ => rfl) h k k (by omega)
  by_cases ho : q ∣ (a (2 * k + 1) : ℤ)
  · have he := (Int.dvd_add_left (Int.dvd_mul_of_dvd_right ho)).mp hm
    exact h₁ k prime bound r rfl (fun _ => rfl) ho
      (forward q (r k).1 k he (Int.dvd_mul_of_dvd_right ho))
  by_cases hc : q ∣ (r k).1
  · have hdo := (Int.dvd_add_right (Int.dvd_mul_of_dvd_left hc)).mp hm
    exact ho (backward q k rfl r rfl (fun _ => rfl) (a (2 * k + 1)) k
      (Int.dvd_mul_of_dvd_left hc) hdo)
  exact h₂ k prime bound r rfl (fun _ => rfl) ho hc hm

end OMA.R_oeis_a056921_R1_H1_R1_H2_R1_H2_R1
