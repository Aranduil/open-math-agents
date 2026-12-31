import OMAStatements.S_oeis_a268866
import Mathlib

namespace OMA.A268866Proof

open OMA.S_oeis_a268866

private abbrev tm : ℕ → Bool := thueMorse
private abbrev np : ℕ → Bool := negaParity

/-! ### Part 1: Basic recurrences for `tm` and `np` -/

private lemma thueMorse_zero : tm 0 = false := by decide

private lemma toggle (n : ℕ) : ((n+1)%2 == 1) = !(n%2 == 1) := by
  apply Bool.eq_iff_iff.mpr
  simp
  omega

private lemma thueMorse_two_mul (n : ℕ) : tm (2*n) = tm n := by
  by_cases h : n = 0
  · simp [h]
  unfold tm thueMorse
  rw [Nat.digits_def' (by decide) (by omega), show 2*n/2=n by omega]
  simp [List.count_cons]

private lemma thueMorse_two_mul_add_one (n : ℕ) : tm (2*n+1) = !tm n := by
  unfold tm thueMorse
  rw [Nat.digits_def' (by decide) (by omega),show (2*n+1)/2=n by omega,
    show (2*n+1)%2=1 by omega]
  simp [List.count_cons,toggle]

private lemma thueMorse_four_mul_add (q : ℕ) :
    tm (4*q) = tm q ∧ tm (4*q+1) = !tm q ∧ tm (4*q+2) = !tm q ∧ tm (4*q+3) = tm q := by
  rw [show 4*q+3=2*(2*q+1)+1 by omega,show 4*q+2=2*(2*q+1) by omega,
    show 4*q=2*(2*q) by omega]
  simp [thueMorse_two_mul,thueMorse_two_mul_add_one]

private lemma thueMorse_pow_four_add (r q v : ℕ) (hv : v < 4 ^ r) :
    tm (q * 4 ^ r + v) = xor (tm q) (tm v) := by
  rw [show 4^r = 2^(2*r) by rw [pow_mul];rfl] at *
  generalize 2*r = k at *
  induction k generalizing v with
  | zero => simp at hv; simp [hv, thueMorse_zero]
  | succ k ih =>
    rw [pow_succ] at *
    obtain ⟨a,rfl|rfl⟩ := Nat.even_or_odd' v
    · rw [show q*(2^k*2)+2*a = 2*(q*2^k+a) by ring]
      simp [thueMorse_two_mul, ih a (by omega)]
    · rw [show q*(2^k*2)+(2*a+1) = 2*(q*2^k+a)+1 by ring,
        thueMorse_two_mul_add_one, thueMorse_two_mul_add_one, ih a (by omega)]
      cases tm q <;> cases tm a <;> rfl

-- Peel one negabinary digit at a time, allowing a negative quotient.
private def N (z : ℤ) := ((negabinaryDigits z).count true) % 2 == 1

private lemma negaParity_four_mul_add (q : ℕ) :
    np (4*q) = np q ∧ np (4*q+1) = !np q ∧
    np (4*q+2) = !np (q+1) ∧ np (4*q+3) = np (q+1) := by
  have e (z : ℤ) : N (2*z) = N (-z) := by
    by_cases h : z = 0
    · simp [h]
    unfold N
    rw [negabinaryDigits, if_neg (by omega)]
    simp [List.count_cons]
  have o (z : ℤ) : N (2*z+1) = !N (-z) := by
    unfold N
    rw [negabinaryDigits, if_neg (by omega), show (2*z+1)%2=1 by omega]
    simp [List.count_cons,toggle]
  change N ↑(4*q) = N q ∧ N ↑(4*q+1) = !N q ∧
    N ↑(4*q+2) = !N ↑(q+1) ∧ N ↑(4*q+3) = N ↑(q+1)
  push_cast
  rw [show 4*(q:ℤ)+3=2*(2*q+1)+1 by ring,show 4*(q:ℤ)+2=2*(2*q+1) by ring,
    show 4*(q:ℤ)=2*(2*q) by ring]
  simp only [o,e,neg_neg,Bool.not_not,show -(2*(q:ℤ))=2*(-(q:ℤ)) by ring,
    show -(2*(q:ℤ)+1)=2*(-((q:ℤ)+1))+1 by ring]
  <;> simp

private def M : ℕ → ℕ
  | 0 => 0
  | r + 1 => 4 * M r + 2

private def L (r : ℕ) : ℕ := 2 * M r + 2

private lemma M_formula (r : ℕ) : 3 * M r = 2 * (4 ^ r - 1) := by
  induction r with
  | zero => simp [M]
  | succ r ih =>
    have h1 : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
    have h2 : 4 ^ (r + 1) = 4 * 4 ^ r := by ring
    simp only [M]; omega

private lemma M_lt_pow_four (r : ℕ) : M r < 4 ^ r := by
  have := M_formula r
  have : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
  omega

private lemma L_succ (r : ℕ) : L (r + 1) = 4 * L r - 2 := by
  unfold L; simp only [M]; omega


private lemma schroeppel : ∀ r : ℕ,
    (∀ k < L r, np k = xor (r % 2 == 1) (tm (k + M r))) ∧
    np (L r) ≠ xor (r % 2 == 1) (tm (L r + M r)) := by
  intro r
  suffices H : ∀ k ≤ L r, (np k = xor (r%2 == 1) (tm (k + M r)) ↔ k < L r) from
    ⟨fun k h => (H k h.le).2 h, fun h => (lt_irrefl _ ((H _ le_rfl).1 h))⟩
  induction r with
  | zero =>
    intro k hk
    change k ≤ 2 at hk
    interval_cases k <;> decide +kernel
  | succ r ih =>
    intro k hk
    have hl := L_succ r
    have hp : 2 ≤ L r := by unfold L;omega
    let q := k/4
    have a := negaParity_four_mul_add q
    have b := thueMorse_four_mul_add (q+M r)
    have c := thueMorse_four_mul_add (q+1+M r)
    rw [toggle, show M (r+1) = 4*M r+2 from rfl]
    have hh : k=4*q ∨ k=4*q+1 ∨ k=4*q+2 ∨ k=4*q+3 := by unfold q;omega
    rcases hh with h | h | h | h
    · rw [show k+(4*M r+2)=4*(q+M r)+2 by omega, b.2.2.1, h, a.1]
      simpa using (ih q (by omega)).trans (show q < L r ↔ 4*q < L (r+1) by omega)
    · rw [show k+(4*M r+2)=4*(q+M r)+3 by omega, b.2.2.2, h, a.2.1]
      simpa using (ih q (by omega)).trans (show q < L r ↔ 4*q+1 < L (r+1) by omega)
    · rw [show k+(4*M r+2)=4*(q+1+M r) by omega, c.1, h, a.2.2.1]
      simpa using (ih (q+1) (by omega)).trans (show q+1 < L r ↔ 4*q+2 < L (r+1) by omega)
    · rw [show k+(4*M r+2)=4*(q+1+M r)+1 by omega, c.2.1, h, a.2.2.2]
      simpa using (ih (q+1) (by omega)).trans (show q+1 < L r ↔ 4*q+3 < L (r+1) by omega)

private lemma thueMorse_not_three_eq (a : ℕ) :
    ¬ (tm a = tm (a + 1) ∧ tm (a + 1) = tm (a + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega,thueMorse_two_mul,thueMorse_two_mul_add_one] at h1
    cases h : tm k <;> simp [h] at h1
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      thueMorse_two_mul, thueMorse_two_mul_add_one] at h2
    cases h : tm (k + 1) <;> simp [h] at h2

private lemma tm_parity_eq {x y : ℕ} {c : Bool}
    (h : ∀ k < 4, tm (x + k) = xor c (tm (y + k))) :
    x % 2 = y % 2 := by
  have alt (n : ℕ) : (tm (n+0) ≠ tm (n+1) ∧ tm (n+2) ≠ tm (n+3)) ↔ n%2=0 := by
    obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' n
    · simp [show 2*k+2=2*(k+1) by omega,show 2*k+3=2*(k+1)+1 by omega,
        thueMorse_two_mul,thueMorse_two_mul_add_one]
    · rw [show 2*k+1+1=2*(k+1) by omega,show 2*k+1+2=2*(k+1)+1 by omega,
        show 2*k+1+3=2*(k+2) by omega]
      simp only [add_zero,thueMorse_two_mul,thueMorse_two_mul_add_one]
      have := thueMorse_not_three_eq k
      have : (2*k+1)%2 ≠ 0 := by omega
      grind
  have e : x%2=0 ↔ y%2=0 := by
    rw [← alt,← alt,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
    cases c <;> simp
  omega

private lemma tm_step_even {x y N : ℕ} {c : Bool} (hy : y % 2 = 0) (hN : 4 ≤ N)
    (h : ∀ k < N, tm (x + k) = xor c (tm (y + k))) :
    x % 2 = 0 ∧ ∀ j < (N + 1) / 2, tm (x / 2 + j) = xor c (tm (y / 2 + j)) := by
  have hpar := tm_parity_eq (fun k hk => h k (by omega))
  have hx : x % 2 = 0 := by omega
  refine ⟨hx, fun j hj => ?_⟩
  have h2j := h (2 * j) (by omega)
  rw [show x + 2 * j = 2 * (x / 2 + j) by omega,
    show y + 2 * j = 2 * (y / 2 + j) by omega,
    thueMorse_two_mul, thueMorse_two_mul] at h2j
  exact h2j

private lemma tm_step_odd {x y N : ℕ} {c : Bool} (hy : y % 2 = 1) (hN : 4 ≤ N)
    (h : ∀ k < N, tm (x + k) = xor c (tm (y + k))) :
    x % 2 = 1 ∧ ∀ j < N / 2 + 1, tm (x / 2 + j) = xor c (tm (y / 2 + j)) := by
  have hpar := tm_parity_eq (fun k hk => h k (by omega))
  have hx : x % 2 = 1 := by omega
  refine ⟨hx, fun j hj => ?_⟩
  cases j with
  | zero =>
    have h0 := h 0 (by omega)
    simp only [add_zero] at h0 ⊢
    rw [show x = 2 * (x / 2) + 1 by omega, show y = 2 * (y / 2) + 1 by omega,
      thueMorse_two_mul_add_one, thueMorse_two_mul_add_one] at h0
    cases c <;> simpa using h0
  | succ j =>
    have h2j := h (2 * j + 1) (by omega)
    rw [show x + (2 * j + 1) = 2 * (x / 2 + (j + 1)) by omega,
      show y + (2 * j + 1) = 2 * (y / 2 + (j + 1)) by omega,
      thueMorse_two_mul, thueMorse_two_mul] at h2j
    exact h2j


-- The two record transitions need only a lower bound.  Each pair of
-- parity steps lifts the same finite exclusion from one scale to the next.
private lemma lower (A B : ℕ) (hA : 4 ≤ A)
    (check : ∀ x : Fin B, ∃ k : Fin ((A+5)/3), tm (x.val+k.val) ≠ xor true (tm (2+k.val)))
    (r x : ℕ) (h : ∀ k < (A*4^r+5)/3, tm (x+k) = xor true (tm (2*4^r+M r+k))) :
    B*4^r+M r ≤ x := by
  induction r generalizing x with
  | zero =>
    simp only [pow_zero,mul_one,M,add_zero] at h ⊢
    by_contra! hx
    obtain ⟨k,hk⟩ := check ⟨x,hx⟩
    exact hk (h k.val k.isLt)
  | succ r ih =>
    have p : 0 < 4^r := by positivity
    have h4 : 4 ≤ A*4^r := by nlinarith
    have e (a : ℕ) : a*4^(r+1) = 4*(a*4^r) := by ring
    rw [e A,e 2,M] at h
    obtain ⟨hx,h₁⟩ := tm_step_even (by omega) (by omega) h
    obtain ⟨hy,h₂⟩ := tm_step_odd (by omega) (by omega) h₁
    rw [show (4*(2*4^r)+(4*M r+2))/2/2=2*4^r+M r by omega] at h₂
    have := ih (x/2/2) fun k hk => h₂ k (by omega)
    rw [e B,M]
    omega

private lemma M_step (r : ℕ) : M (r+1) = 2*4^r+M r := by
  have := M_formula r
  have := M_lt_pow_four r
  rw [M]; omega

private lemma a268865_eq_of_match {n K : ℕ}
    (hmatch : ∀ k < K, np k = tm (n + k))
    (hfail : np K ≠ tm (n + K)) :
    a268865 n = K := by
  unfold a268865
  apply le_antisymm
  · exact Nat.sInf_le hfail
  · apply le_csInf ⟨K, hfail⟩
    intro k hk
    by_contra hlt
    exact hk (hmatch k (by omega))

private lemma a268865_even_pos (t : ℕ) : a268865 (M (2 * t)) = L (2 * t) := by
  obtain ⟨h1, h2⟩ := schroeppel (2 * t)
  have hmod : (2 * t) % 2 = 0 := by omega
  simp only [hmod, show (0 == 1) = false from rfl, Bool.false_xor] at h1 h2
  apply a268865_eq_of_match
  · intro k hk; rw [add_comm]; exact h1 k hk
  · rw [add_comm]; exact h2

private lemma a268865_odd_pos (t : ℕ) :
    a268865 (3 * 4 ^ (2 * t) + M (2 * t)) = 3 * 4 ^ (2 * t) - M (2 * t) := by
  set r := 2 * t
  have hMr := M_lt_pow_four r
  have hMf := M_formula r
  have hM1 := M_step r
  have hKL : 3*4^r-M r < L (r+1) := by unfold L;omega
  have hsch := (schroeppel (r+1)).1
  rw [show (r+1)%2=1 by omega,beq_self_eq_true] at hsch
  have hcmp (k : ℕ) (hk : k ≤ 3*4^r-M r) :
      (np k = tm (3*4^r+M r+k) ↔ k < 3*4^r-M r) := by
    rw [hsch k (hk.trans_lt hKL),hM1]
    let u := (k+M r)/4^r
    let v := (k+M r)%4^r
    have hv : v < 4^r := Nat.mod_lt _ (by positivity)
    have hu : k+M r = u*4^r+v := by rw [mul_comm];exact (Nat.div_add_mod _ _).symm
    have h3 : u ≤ 3 := by
      by_contra! hh
      have := Nat.mul_le_mul_right (4^r) hh
      omega
    have he : k < 3*4^r-M r ↔ u < 3 := by
      have : u < 3 ↔ k+M r < 3*4^r := Nat.div_lt_iff_lt_mul (by positivity)
      omega
    rw [he,show k+(2*4^r+M r)=(u+2)*4^r+v by linarith,
      show 3*4^r+M r+k=(u+3)*4^r+v by linarith,
      thueMorse_pow_four_add _ _ _ hv,thueMorse_pow_four_add _ _ _ hv]
    generalize u = j at h3 ⊢
    interval_cases j <;> cases tm v <;> decide
  exact a268865_eq_of_match (fun k h => (hcmp k h.le).2 h) (fun e => (lt_irrefl _ ((hcmp _ le_rfl).1 e)))

private lemma next_after_even (t : ℕ) :
    sInf {n : ℕ | L (2*t) < a268865 n} = 3*4^(2*t)+M (2*t) := by
  set r := 2*t
  have hMr := M_lt_pow_four r
  have hMf := M_formula r
  have hM1 := M_step r
  have hM2 : M (r+2) = 10*4^r+M r := by rw [M,hM1];omega
  have hmem : L r < a268865 (3*4^r+M r) := by
    rw [a268865_odd_pos t]
    change L r < 3*4^r - M r
    unfold L; omega
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_,hmem⟩ ?_)
  intro n hn
  change L r < a268865 n at hn
  have hsch := (schroeppel (r+1)).1
  rw [show (r+1)%2=1 by omega,beq_self_eq_true] at hsch
  apply lower 4 3 (by decide) (by decide +kernel) r n
  intro k hk
  have he : np k = tm (n+k) := by
    by_contra hne
    have : a268865 n ≤ k := Nat.sInf_le hne
    unfold L at *
    omega
  rw [← he,hsch k (by unfold L;omega),hM1,Nat.add_comm k]


private lemma next_after_odd (t : ℕ) :
    sInf {n : ℕ | 3*4^(2*t)-M (2*t) < a268865 n} = M (2*t+2) := by
  set r := 2*t
  have hMr := M_lt_pow_four r
  have hMf := M_formula r
  have hM1 := M_step r
  have hM2 : M (r+2) = 10*4^r+M r := by rw [M,hM1];omega
  have hmem : 3*4^r-M r < a268865 (M (r+2)) := by
    have e := a268865_even_pos (t+1)
    rw [show 2*(t+1)=r+2 by omega] at e
    rw [e]; unfold L; omega
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_,hmem⟩ ?_)
  intro n hn
  change 3*4^r-M r < a268865 n at hn
  have hsch := (schroeppel (r+1)).1
  rw [show (r+1)%2=1 by omega,beq_self_eq_true] at hsch
  rw [hM2]
  apply lower 7 10 (by decide) (by decide +kernel) r n
  intro k hk
  have he : np k = tm (n+k) := by
    by_contra hne
    have : a268865 n ≤ k := Nat.sInf_le hne
    unfold L at *
    omega
  rw [← he,hsch k (by unfold L;omega),hM1,Nat.add_comm k]


private lemma M_cast (t : ℕ) :
    (3 : ℚ) * (M (2 * t) : ℚ) = 2 * ((4 : ℚ) ^ (2 * t) - 1) := by
  have hMf := M_formula (2 * t)
  have h1 : 1 ≤ 4 ^ (2 * t) := Nat.one_le_pow _ 4 (by norm_num)
  have hnat : 3 * M (2 * t) + 2 = 2 * 4 ^ (2 * t) := by omega
  have hcast : ((3 * M (2 * t) + 2 : ℕ) : ℚ) = ((2 * 4 ^ (2 * t) : ℕ) : ℚ) :=
    congrArg Nat.cast hnat
  push_cast at hcast
  linarith

private lemma recordPos_exact (t : ℕ) :
    recordPos (2 * t) = M (2 * t) ∧
    recordPos (2 * t + 1) = 3 * 4 ^ (2 * t) + M (2 * t) := by
  induction t with
  | zero =>
    constructor
    · rfl
    · change sInf {k : ℕ | a268865 0 < a268865 k} = 3 * 4 ^ 0 + M 0
      have h0 : a268865 0 = L 0 := a268865_even_pos 0
      rw [h0]
      exact next_after_even 0
  | succ t ih =>
    have hev : recordPos (2 * (t + 1)) = M (2 * (t + 1)) := by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega]
      change sInf {k : ℕ | a268865 (recordPos (2 * t + 1)) < a268865 k} = M (2 * t + 2)
      rw [ih.2, a268865_odd_pos t]
      exact next_after_odd t
    refine ⟨hev, ?_⟩
    change sInf {k : ℕ | a268865 (recordPos (2 * (t + 1))) < a268865 k} = _
    rw [hev, a268865_even_pos (t + 1)]
    exact next_after_even (t + 1)

end OMA.A268866Proof

open OMA.A268866Proof OMA.S_oeis_a268866 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268866.main := by
  constructor
  · intro n
    constructor
    · rintro ⟨t, rfl⟩
      rw [show t + t = 2 * t by omega, (recordPos_exact t).1]
      have hq := M_cast t
      linarith
    · rintro ⟨t, rfl⟩
      rw [(recordPos_exact t).2, show 2 * t + 1 - 1 = 2 * t by omega]
      have hq := M_cast t
      push_cast
      linarith
  · intro n
    constructor
    · rintro ⟨t, rfl⟩
      rw [show t + t = 2 * t by omega]
      unfold a268866
      rw [(recordPos_exact t).1, a268865_even_pos t]
      unfold L; push_cast; ring
    · rintro ⟨t, rfl⟩
      unfold a268866
      rw [(recordPos_exact t).2, a268865_odd_pos t]
      have hMf := M_formula (2 * t)
      have hMr := M_lt_pow_four (2 * t)
      have h1 : 1 ≤ 4 ^ (2 * t) := Nat.one_le_pow _ 4 (by norm_num)
      have hrel : 11 * (3 * 4 ^ (2 * t) - M (2 * t)) = 7 * (3 * 4 ^ (2 * t) + M (2 * t)) + 12 := by
        omega
      have hcast := congrArg (Nat.cast : ℕ → ℚ) hrel
      push_cast at hcast ⊢
      linarith
