import OMAReductions.R_oeis_a362450_R1_H2_R1

-- Reduction oeis-a362450.R1.H2.R1.H2.R1
-- Credit: @Zihanbubu

/-!
At dyadic times the parity rule sees only the two ends of the initial
interval. Columns 0 and 3 cannot both be even: two positive squares
three apart must be 1 and 4. This gives an interior value once the
height is at most two. A difference triangle with a 1 in its base
and all base values at most two cannot have apex two.

The remaining estimate is only on the outer parts of dyadic rows.
It allows twos and says nothing directly about the leading column.
-/

namespace OMA.R_oeis_a362450_R1_H2_R1_H2_R1

open OMA.S_oeis_a362450 Finset

def H1 : Prop :=
  ∀ k : ℕ, T (2^k) 0 % 2 = 1 ∨ T (2^k) 3 % 2 = 1

def H2 : Prop :=
  ∀ k j : ℕ, 2^k ≤ j → j ≤ 3 * 2^k → T (2^k) j ≤ 2

private lemma square_of_odd (n : ℕ) (h : n.divisors.card % 2 = 1) :
    ∃ x : ℕ, x*x = n := by
  by_contra! hn
  let A := n.divisorsAntidiagonal
  have hc : A.card = n.divisors.card := by
    unfold A
    rw [← Nat.map_div_right_divisors, card_map]
  have pair : (A.filter (fun p => p.1 < p.2)).card =
      (A.filter (fun p => ¬p.1 < p.2)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨x,y⟩ hxy
      obtain ⟨ha, hb⟩ := mem_filter.mp hxy
      exact mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr ha, not_lt.mpr (le_of_lt hb)⟩
    · rintro ⟨x,y⟩ hxy
      obtain ⟨ha, hb⟩ := mem_filter.mp hxy
      have hmul : x*y = n := (Nat.mem_divisorsAntidiagonal.mp ha).1
      have hne : x ≠ y := by rintro rfl; exact hn _ hmul
      exact mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr ha,
        show y < x from lt_of_le_of_ne (not_lt.mp hb) (Ne.symm hne)⟩
  have := card_filter_add_card_filter_not (s := A) (fun p => p.1 < p.2)
  omega

private lemma ends (k a j : ℕ) :
    T (a + 2^k) j % 2 = (T a j + T a (j + 2^k)) % 2 := by
  induction k generalizing a j with
  | zero =>
    change T (a+1) j % 2 = (T a j + T a (j+1)) % 2
    rw [T]
    omega
  | succ k ih =>
    rw [pow_succ, mul_two, ← Nat.add_assoc, ih]
    have h := ih a j
    have g := ih a (j + 2^k)
    rw [Nat.add_assoc] at g
    omega

theorem parity_pair : H1 := by
  intro k
  have a := ends k 0 0
  have b := ends k 0 3
  simp only [zero_add] at a b
  have u : T 0 0 = 1 := by decide
  have v : T 0 3 = 3 := by decide
  by_contra! he
  have h : T 0 (2^k) % 2 = 1 := by omega
  have g : T 0 (3+2^k) % 2 = 1 := by omega
  rw [T] at h g
  obtain ⟨x,hx⟩ := square_of_odd _ h
  obtain ⟨y,hy⟩ := square_of_odd _ g
  have hp : 0 < 2^k := Nat.two_pow_pos _
  have hx2 : 2 ≤ x := by
    by_contra! hlt
    have := Nat.mul_le_mul (show x ≤ 1 by omega) (show x ≤ 1 by omega)
    omega
  have hyx : x+1 ≤ y := by
    by_contra! hlt
    have := Nat.mul_le_mul (show y ≤ x by omega) (show y ≤ x by omega)
    omega
  have := Nat.mul_le_mul hyx hyx
  nlinarith

private lemma shrink (a b d L : ℕ) (h : ∀ j ≤ d, T a (b+j) ≤ L) :
    T (a+d) b ≤ L := by
  induction d generalizing a with
  | zero => simpa using h 0 le_rfl
  | succ d ih =>
    rw [show a+d.succ = a+1+d by omega]
    apply ih
    intro j hj
    have x := h j (by omega)
    have y := h (j+1) (by omega)
    rw [← Nat.add_assoc] at y
    rw [T]
    omega

private lemma drops (a b d : ℕ) (h : ∀ j ≤ d, T a (b+j) ≤ 2)
    (one : ∃ j ≤ d, T a (b+j) = 1) : T (a+d) b ≤ 1 := by
  induction d generalizing a with
  | zero =>
    obtain ⟨j,hj,he⟩ := one
    have : j = 0 := by omega
    subst j
    simpa using he.le
  | succ d ih =>
    rw [show a+d.succ = a+1+d by omega]
    have bound (j : ℕ) (hj : j ≤ d) : T (a+1) (b+j) ≤ 2 := by
      have x := h j (by omega)
      have y := h (j+1) (by omega)
      rw [← Nat.add_assoc] at y
      rw [T]
      omega
    by_cases hx : ∃ j ≤ d, T (a+1) (b+j) = 1
    · exact ih _ bound hx
    push Not at hx
    have same (j : ℕ) (hj : j ≤ d.succ) :
        T a (b+j) = 1 ↔ T a b = 1 := by
      induction j with
      | zero => simp
      | succ j ij =>
        rw [← ij (by omega)]
        have x := h j (by omega)
        have y := h (j+1) hj
        have z := hx j (by omega)
        rw [T] at z
        rw [← Nat.add_assoc] at y
        rw [show b+j.succ = b+j+1 by omega]
        omega
    obtain ⟨k,hk,ho⟩ := one
    have first := (same k hk).mp ho
    apply shrink
    intro j hj
    have x := (same j (by omega)).mpr first
    have y := (same (j+1) (by omega)).mpr first
    rw [← Nat.add_assoc] at y
    rw [T, x, y]
    decide

private lemma extend (h : H2) (k : ℕ) : ∀ j ≤ 3*2^k, T (2^k) j ≤ 2 := by
  induction k with
  | zero =>
    intro j hj
    by_cases h0 : j = 0
    · subst j; decide
    exact h 0 j (by change 1 ≤ j; omega) hj
  | succ k ih =>
    intro j hj
    by_cases ho : 2^(k+1) ≤ j
    · exact h _ _ ho hj
    rw [pow_succ, mul_two] at ho ⊢
    apply shrink
    intro i hi
    exact ih _ (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a362450_R1_H2_R1.H2 := by
  intro p h n hn
  let k := Nat.log 2 (n-3)
  have hlo : 2^k ≤ n-3 := Nat.pow_log_le_self 2 (by omega)
  have hhi : n-3 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  rw [pow_succ] at hhi
  have bound : n ≤ 4*2^k := by omega
  rw [show n = 2^k + (n-2^k) by omega]
  apply drops
  · intro j hj
    exact extend h k _ (by omega)
  · have h0 := extend h k 0 (by omega)
    have h3 := extend h k 3 (by omega)
    rcases p k with left | right
    · exact ⟨0, by omega, by simpa using (show T (2^k) 0 = 1 by omega)⟩
    · exact ⟨3, by omega, by simpa using (show T (2^k) 3 = 1 by omega)⟩

end OMA.R_oeis_a362450_R1_H2_R1_H2_R1
