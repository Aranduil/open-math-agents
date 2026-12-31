import OMAReductions.R_oeis_a399572_R2_H2_R1_H1_R1_H2_R1

-- Source: OEIS A399572. Uses norm_one_orbit and doubled from @icypeppers (R2).
-- The recurrence and modular-state lemmas are adapted from my PR 403433.
namespace OMA.PadovanFour
open OMA.S_oeis_a399572 OMA.R_oeis_a399572_R2

-- Evaluate all three coefficients together, in linear time.
private def P : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,0,0)
  | i+1 =>
    let (x,y,z) := P i
    (y,z,x+y)

private theorem coeff (n : ℕ) : P n = (padovan n, padovan (n+1), padovan (n+2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [P, ih]
    change (_,_,padovan n + padovan (n+1)) = (_, _, padovan (n+1) + padovan n)
    rw [Nat.add_comm (padovan n) (padovan (n+1))]

private theorem above (n : ℕ) (hn : 29 ≤ n) : 600 < padovan n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  suffices ∀ i, 600 < padovan (29+i) ∧ 600 < padovan (29+i+1) ∧ 600 < padovan (29+i+2) from
    (this m).1
  intro i
  induction i with
  | zero =>
    have h : P 29 = (616,816,1081) := by decide +kernel
    rw [coeff, Prod.mk.injEq, Prod.mk.injEq] at h
    simp [h.1,h.2.1,h.2.2]
  | succ i ih =>
    refine ⟨ih.2.1,ih.2.2,?_⟩
    change 600 < padovan (29+i+1) + padovan (29+i)
    omega

private def red (p : ℕ) (t : ℕ × ℕ × ℕ) := (t.1%p,t.2.1%p,t.2.2%p)

private theorem periodic (p d : ℕ) (hd : red p (P d) = red p (P 0)) (n : ℕ) :
    red p (P (n+d)) = red p (P n) := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    rw [Nat.succ_add, P, P]
    unfold red at *
    simp only [Prod.mk.injEq] at ih
    simp only [Prod.mk.injEq, ih.2.1, ih.2.2, true_and]
    rw [Nat.add_mod, ih.1, ih.2.1, ← Nat.add_mod]

private theorem reduce (p d : ℕ) (hd : red p (P d) = red p (P 0)) (n : ℕ) :
    red p (P n) = red p (P (n%d)) := by
  have h (k : ℕ) : red p (P (n%d+d*k)) = red p (P (n%d)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, periodic p d hd, ih]
  simpa only [Nat.mod_add_div] using h (n/d)

private theorem necessary (p d : ℕ) (hd : red p (P d) = red p (P 0)) (hp : 0 < p)
    (n k : ℕ) (hk : 2 * padovan n = k*(k+1)) :
    ∃ l : Fin p, 2 * (red p (P (n%d))).1 % p = l.val * (l.val+1) % p := by
  refine ⟨⟨k%p,Nat.mod_lt k hp⟩, ?_⟩
  rw [← reduce p d hd, coeff]
  change 2 * (padovan n % p) % p = k%p*(k%p+1)%p
  rw [Nat.mul_mod_mod, hk, Nat.mul_mod (k%p) (k%p+1), Nat.mod_mod,
    Nat.mod_add_mod, ← Nat.mul_mod]

/-- All forbidden residues from period 100 modulo 101. -/
def blocked : List ℕ :=
  [12, 13, 14, 16, 20, 22, 24, 25, 32, 33, 36, 37, 40, 45, 47, 48, 50, 51, 53, 55, 56, 62, 64, 65, 67, 70, 71, 72, 74, 75, 76, 78, 81, 82, 85, 86, 94, 96, 99]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private theorem blocked_test :
    ∀ i : Fin 100, i.val ∈ blocked →
      ∀ j : Fin 101, 2 * (red 101 (P i.val)).1 % 101 ≠ j.val*(j.val+1)%101 := by
  decide +kernel

theorem restrict101 (t k : ℕ) (h : 2 * padovan t = k*(k+1)) :
    t%100 ∉ blocked := by
  obtain ⟨l,hl⟩ := necessary 101 100 (by decide +kernel) (by decide) t k h
  exact fun bad => blocked_test ⟨t%100, by omega⟩ bad l hl

end OMA.PadovanFour

open OMA.S_oeis_a399572 OMA.R_oeis_a399572_R2 OMA.PadovanFour in
theorem OMA.solution : OMA.R_oeis_a399572_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro a b c k ha hu _ _ _ _ _ _ hr h hk
  obtain ⟨n,rfl,rfl,rfl⟩ := norm_one_orbit a b c h
  have hn : n < 29 := by by_contra! H; exact (above n H).not_ge hu
  have f : ∀ i : Fin 29, 300 < (P i.val).1 →
      ((P i.val).1%3, (P i.val).2.2%3, (P i.val).2.1%3) ∈
        ({(0,1,0),(1,0,0),(1,1,0),(2,1,0)} : Finset (ℕ × ℕ × ℕ)) →
      i.val = 27 := by decide +kernel
  have e := f ⟨n,hn⟩
  simp only [coeff] at e
  have hn' : n = 27 := e ha hr
  rw [← (doubled n).2.1] at hk
  subst n
  exact (restrict101 _ _ hk (by decide)).elim
