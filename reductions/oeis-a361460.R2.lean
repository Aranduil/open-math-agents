import OMAStatements.S_oeis_a361460

/-!
# An exact prime-power criterion for the Cloitre recurrence

Write m = n+1 and g = gcd (x n) m. If b n = m/g is composite, take its
least prime divisor p and write t for the exponent of p in g. Then
p^(t+2) ≤ m, yet p^(t+1) divides m and cannot divide x n. Since each x
divides every later term, this contradicts the checkpoint at p^(t+2).

The square checkpoints are equivalent under the conjecture to a restricted
least-prime bound, the k=1 case of Ruiz-Cabello's Conjecture 3
(https://arxiv.org/abs/1504.05041). Higher checkpoints refer to the actual
terms x, allowing contributions from repeated values. The converse below
shows that both requirements are necessary.
-/

namespace OMA.R_oeis_a361460_R2

open OMA.S_oeis_a361460

/-- At each odd prime modulus, the residue −1 contains a prime below the square. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3 ≤ p → ∃ q : ℕ, q.Prime ∧ q < p^2 ∧ p ∣ q+1

/-- Beyond the square checkpoint the accumulated multiplicity keeps up. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 2 ≤ k → p ∣ x (p^2 - 1) → p^k ∣ x (p^(k+1) - 1)

-- The next four lemmas are from the merged R1 reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f21aba5076513847bef3d0cd8965132dfd9d1dfb/reductions/oeis-a361460.R1.lean
theorem y_pos (k : ℕ) : 0 < y k := by
  induction k with
  | zero => simp [y]
  | succ k ih => simp only [y]; omega

theorem x_succ (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = x n * (1 + (n + 1) / Nat.gcd (x n) (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [x, Nat.add_sub_cancel]
  show y (m + 1) = _
  simp only [y]
  rw [Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  ring

theorem b_eq (n : ℕ) (hn : 1 ≤ n) : b n = (n + 1) / Nat.gcd (x n) (n + 1) := by
  unfold b
  have hx : 0 < x n := y_pos _
  rw [x_succ n hn, Nat.mul_div_cancel_left _ hx, Nat.add_sub_cancel_left]

theorem a_iff (n : ℕ) (hn : 1 ≤ n) : a n = 1 ↔ b n = 1 := by
  have hx : 0 < x n := y_pos _
  unfold a
  rw [b_eq n hn, x_succ n hn]
  constructor
  · intro h
    split_ifs at h with h1
    · have : x n * (1 + (n + 1) / Nat.gcd (x n) (n + 1)) = x n * 2 := by rw [h1]; ring
      have := Nat.eq_of_mul_eq_mul_left hx this
      omega
  · intro h
    rw [if_pos (by rw [h]; ring)]

theorem b_mul_gcd (n : ℕ) (hn : 1 ≤ n) : b n * Nat.gcd (x n) (n+1) = n+1 := by
  rw [b_eq n hn, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

theorem b_dvd (n : ℕ) (hn : 1 ≤ n) : b n ∣ n+1 :=
  ⟨_, (b_mul_gcd n hn).symm⟩

theorem x_step (n : ℕ) (hn : 1 ≤ n) : x (n+1) = x n * (1 + b n) := by
  rw [x_succ n hn, b_eq n hn]

theorem x_dvd_later {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : x i ∣ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hj ih =>
    rw [x_step j (by omega)]
    exact ih.trans (dvd_mul_right _ _)

/-- A prime dividing a term must have come from an earlier multiplier. -/
theorem source_factor {p m : ℕ} (hp : p.Prime) (hd : p ∣ x m) :
    ∃ i : ℕ, 1 ≤ i ∧ i < m ∧ p ∣ 1 + b i := by
  induction m with
  | zero => exact False.elim (hp.not_dvd_one hd)
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      exact False.elim (hp.not_dvd_one hd)
    rw [x_step m (by omega)] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · obtain ⟨i, hi, him, hd'⟩ := ih h
      exact ⟨i, hi, by omega, hd'⟩
    · exact ⟨m, by omega, by omega, h⟩

/-- The induction avoids computing the valuation of the gcd. If the quotient
is composite, each power dividing the gcd forces the next one to divide it. -/
theorem good_from_checkpoints (n : ℕ) (hn : 1 ≤ n)
    (hc : ∀ p t : ℕ, p.Prime → p^(t+2) ≤ n+1 → p^(t+1) ∣ x (p^(t+2)-1)) :
    b n = 1 ∨ (b n).Prime := by
  by_cases he : b n = 1
  · exact Or.inl he
  right
  by_contra hb
  let g := Nat.gcd (x n) (n+1)
  let p := (b n).minFac
  have hp : p.Prime := Nat.minFac_prime he
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have heq : b n * g = n+1 := b_mul_gcd n hn
  have hbpos : 0 < b n := by
    by_contra! hz
    rw [show b n = 0 by omega, zero_mul] at heq
    omega
  have hs : p^2 ≤ b n := Nat.minFac_sq_le_self hbpos hb
  have hall (t : ℕ) : p^t ∣ g := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hbound : p^(t+2) ≤ n+1 := calc
        p^(t+2) = p^2 * p^t := by rw [pow_add, mul_comm]
        _ ≤ b n * g := Nat.mul_le_mul hs (Nat.le_of_dvd hg ih)
        _ = n+1 := heq
      have hpos : 1 < p^(t+2) := by
        simpa using Nat.pow_lt_pow_right hp.one_lt (show 0 < t+2 by omega)
      have hd : p^(t+1) ∣ x n :=
        (hc p t hp hbound).trans (x_dvd_later (by omega) (by omega))
      have hm : p^(t+1) ∣ n+1 := by
        rw [← heq, pow_succ, mul_comm (p^t)]
        exact Nat.mul_dvd_mul (Nat.minFac_dvd _) ih
      exact Nat.dvd_gcd hd hm
  have hlt (t : ℕ) : t < p^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ]; nlinarith [hp.two_le]
  exact (not_lt_of_ge (Nat.le_of_dvd hg (hall g))) (hlt g)

/-- In a prefix without composite quotients, any prime q other than 3
has b(q−1) = q. An earlier multiplier divisible by q would have to
be q itself, which forces q = 3 by parity. -/
theorem prime_step {q : ℕ} (hq : q.Prime) (hne : q ≠ 3)
    (hprev : ∀ i : ℕ, 1 ≤ i → i < q-1 → b i = 1 ∨ (b i).Prime) :
    b (q-1) = q := by
  have hq2 := hq.two_le
  rw [b_eq _ (by omega), Nat.sub_add_cancel (by omega)]
  rcases Nat.coprime_or_dvd_of_prime hq (x (q-1)) with hc | hd
  · rw [Nat.gcd_comm, hc, Nat.div_one]
  obtain ⟨i, hi, hiq, hdiv⟩ := source_factor hq hd
  have hlow := Nat.le_of_dvd (by omega : 0 < 1+b i) hdiv
  have hupp := Nat.le_of_dvd (by omega) (b_dvd i hi)
  rcases hprev i hi hiq with he | hp
  · omega
  rcases hq.eq_two_or_odd with h | h <;> rcases hp.eq_two_or_odd with h' | h' <;> omega

theorem square_checkpoint (h1 : H1) {p : ℕ} (hp : p.Prime)
    (hprev : ∀ i : ℕ, 1 ≤ i → i < p^2-1 → b i = 1 ∨ (b i).Prime) :
    p ∣ x (p^2-1) := by
  by_cases he : p = 2
  · subst p
    decide
  obtain ⟨q, hq, hlt, hd⟩ := h1 p hp (by have := hp.two_le; omega)
  have hq2 := hq.two_le
  have hne : q ≠ 3 := by
    intro heq
    subst q
    have hh : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    have := hp.two_le
    omega
  have hstep := prime_step hq hne (fun i hi him => hprev i hi (by omega))
  apply dvd_trans _ (x_dvd_later (i := q) (by omega) (by omega))
  have hx := x_step (q-1) (by omega)
  rw [Nat.sub_add_cancel (by omega), hstep, add_comm 1] at hx
  rw [hx]
  exact hd.trans (dvd_mul_left _ _)

theorem all_good (h1 : H1) (h2 : H2) (n : ℕ) (hn : 1 ≤ n) :
    b n = 1 ∨ (b n).Prime := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply good_from_checkpoints n hn
    intro p t hp hbound
    have hsqle : p^2 ≤ n+1 :=
      (Nat.pow_le_pow_right hp.pos (show 2 ≤ t+2 by omega)).trans hbound
    have hsq := square_checkpoint h1 hp (fun i hi him => ih i (by omega) hi)
    by_cases hz : t = 0
    · subst t
      simpa using hsq
    exact h2 p (t+1) hp (by omega) hsq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361460.main := by
  intro h1 h2 n hn
  rw [a_iff n hn]
  constructor
  · intro h
    rw [h]
    exact Nat.not_prime_one
  · intro h
    exact (all_good h1 h2 n hn).resolve_right h

/-- If all quotients are 1 or prime, a prime-power step can be short
by at most one copy of its prime. -/
theorem checkpoint_of_good
    (h : ∀ i : ℕ, 1 ≤ i → b i = 1 ∨ (b i).Prime)
    (p k : ℕ) (hp : p.Prime) : p^k ∣ x (p^(k+1)-1) := by
  let i := p^(k+1)-1
  have hm : 1 < p^(k+1) := by
    simpa using Nat.pow_lt_pow_right hp.one_lt (show 0 < k+1 by omega)
  have hi : 1 ≤ i := by unfold i; omega
  have heq : i+1 = p^(k+1) := Nat.sub_add_cancel (by omega)
  have hdiv : b i ∣ p := by
    rcases h i hi with he | hb
    · rw [he]
      exact one_dvd _
    apply hb.dvd_of_dvd_pow (n := k+1)
    rw [← heq]
    exact b_dvd i hi
  have he : p * p^k = b i * Nat.gcd (x i) (i+1) := by
    rw [b_mul_gcd i hi, heq, pow_succ, mul_comm]
  have hg : p^k ∣ Nat.gcd (x i) (i+1) := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [he]
    exact Nat.mul_dvd_mul hdiv (dvd_refl _)
  exact hg.trans (Nat.gcd_dvd_left _ _)

/-- Both hypotheses follow from the target, so the reduction is exact. -/
theorem necessary (h : ∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ ¬ (b n).Prime)) : H1 ∧ H2 := by
  have hg (i : ℕ) (hi : 1 ≤ i) : b i = 1 ∨ (b i).Prime := by
    by_cases hp : (b i).Prime
    · exact Or.inr hp
    exact Or.inl ((a_iff i hi).mp ((h i hi).mpr hp))
  constructor
  · intro p hp hp3
    have hd : p ∣ x (p^2-1) := by simpa using checkpoint_of_good hg p 1 hp
    obtain ⟨i, hi, him, hd'⟩ := source_factor hp hd
    have hle := Nat.le_of_dvd (by omega) (b_dvd i hi)
    have hlow := Nat.le_of_dvd (by omega : 0 < 1+b i) hd'
    have hb : (b i).Prime := (hg i hi).resolve_left (by omega)
    exact ⟨b i, hb, by omega, by rw [add_comm]; exact hd'⟩
  · intro p k hp _ _
    exact checkpoint_of_good hg p k hp

end OMA.R_oeis_a361460_R2
