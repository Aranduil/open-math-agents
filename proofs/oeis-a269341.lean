import OMAStatements.S_oeis_a269341
import Mathlib

namespace OMA.A269341Proof

open OMA.S_oeis_a269341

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

private lemma negaParity_zero : np 0 = false := by decide +kernel
private lemma negaParity_one : np 1 = true := by decide +kernel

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

private noncomputable def G (c : Bool) (n : ℕ) : ℕ :=
  sInf {k : ℕ | xor c (np k) ≠ tm (n + k)}

private lemma a269340_eq : a269340 = G true := by
  funext n
  simp [a269340, G, np, tm]

private lemma xor_xor_self' (c b : Bool) : xor c (xor c b) = b := by
  cases c <;> cases b <;> rfl

private lemma G_eq_of_match {c : Bool} {n K : ℕ}
    (hmatch : ∀ k < K, xor c (np k) = tm (n + k))
    (hfail : xor c (np K) ≠ tm (n + K)) :
    G c n = K := by
  unfold G
  apply le_antisymm
  · exact Nat.sInf_le hfail
  · apply le_csInf ⟨K, hfail⟩
    intro k hk
    by_contra hlt
    exact hk (hmatch k (by omega))

private lemma G_even_pos (r : ℕ) (c : Bool) (hc : (r % 2 == 1) = c) : G c (M r) = L r := by
  obtain ⟨h1, h2⟩ := schroeppel r
  rw [hc] at h1 h2
  apply G_eq_of_match
  · intro k hk
    rw [h1 k hk, xor_xor_self', Nat.add_comm k]
  · intro h
    apply h2
    rw [Nat.add_comm (L r), ← h, xor_xor_self']

private lemma G_odd_pos (r : ℕ) (c : Bool) (hc : (r % 2 == 1) = c) :
    G c (3 * 4 ^ r + M r) = 3 * 4 ^ r - M r := by
  have hMr := M_lt_pow_four r
  have hMf := M_formula r
  have hM1 := M_step r
  have hKL : 3*4^r-M r < L (r+1) := by unfold L;omega
  have hsch := (schroeppel (r+1)).1
  rw [toggle,hc] at hsch
  have hcmp (k : ℕ) (hk : k ≤ 3*4^r-M r) :
      (xor c (np k) = tm (3*4^r+M r+k) ↔ k < 3*4^r-M r) := by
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
    interval_cases j <;> cases c <;> cases tm v <;> decide
  exact G_eq_of_match (fun k h => (hcmp k h.le).2 h) (fun e => (lt_irrefl _ ((hcmp _ le_rfl).1 e)))

private lemma next_after_even (r : ℕ) (c : Bool) (hc : (r % 2 == 1) = c) :
    sInf {n : ℕ | L r < G c n} = 3*4^r+M r := by
  have hMr := M_lt_pow_four r
  have hMf := M_formula r
  have hM1 := M_step r
  have hM2 : M (r+2) = 10*4^r+M r := by rw [M,hM1];omega
  have hmem : L r < G c (3*4^r+M r) := by
    rw [G_odd_pos r c hc]; unfold L; omega
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_,hmem⟩ ?_)
  intro n hn
  change L r < G c n at hn
  have hsch := (schroeppel (r+1)).1
  rw [toggle,hc] at hsch
  apply lower 4 3 (by decide) (by decide +kernel) r n
  intro k hk
  have he : xor c (np k) = tm (n+k) := by
    by_contra hne
    have : G c n ≤ k := Nat.sInf_le hne
    unfold L at *
    omega
  rw [← he,hsch k (by unfold L;omega),hM1,Nat.add_comm k]
  cases c <;> cases tm (2*4^r+M r+k) <;> rfl

private lemma next_after_odd (r : ℕ) (c : Bool) (hc : (r % 2 == 1) = c) :
    sInf {n : ℕ | 3*4^r-M r < G c n} = M (r+2) := by
  have hMr := M_lt_pow_four r
  have hMf := M_formula r
  have hM1 := M_step r
  have hM2 : M (r+2) = 10*4^r+M r := by rw [M,hM1];omega
  have hmem : 3*4^r-M r < G c (M (r+2)) := by
    rw [G_even_pos (r+2) c (by rw [show (r+2)%2=r%2 by omega];exact hc)]; unfold L; omega
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_,hmem⟩ ?_)
  intro n hn
  change 3*4^r-M r < G c n at hn
  have hsch := (schroeppel (r+1)).1
  rw [toggle,hc] at hsch
  rw [hM2]
  apply lower 7 10 (by decide) (by decide +kernel) r n
  intro k hk
  have he : xor c (np k) = tm (n+k) := by
    by_contra hne
    have : G c n ≤ k := Nat.sInf_le hne
    unfold L at *
    omega
  rw [← he,hsch k (by unfold L;omega),hM1,Nat.add_comm k]
  cases c <;> cases tm (2*4^r+M r+k) <;> rfl

private lemma odd_r (t : ℕ) : ((2 * t + 1) % 2 == 1) = true := by
  rw [show (2 * t + 1) % 2 = 1 by omega]; rfl

private lemma G_true_zero : G true 0 = 0 := by
  apply G_eq_of_match
  · intro k hk; omega
  · rw [negaParity_zero]; decide

private lemma G_true_one : G true 1 = 1 := by
  apply G_eq_of_match
  · intro k hk
    rw [show k = 0 by omega, negaParity_zero]; decide
  · rw [negaParity_one]; decide

private lemma recordPos_one : recordPos 1 = 1 := by
  change sInf {k : ℕ | a269340 0 < a269340 k} = 1
  rw [a269340_eq, G_true_zero]
  have hmem : 0 < G true 1 := by rw [G_true_one]; omega
  apply le_antisymm (Nat.sInf_le (s := {k : ℕ | 0 < G true k}) hmem)
  apply le_csInf ⟨1, hmem⟩
  intro n hn
  by_contra hlt
  have h0 : n = 0 := by omega
  rw [Set.mem_setOf_eq, h0, G_true_zero] at hn
  omega

private lemma recordPos_two : recordPos 2 = M 1 := by
  change sInf {k : ℕ | a269340 (recordPos 1) < a269340 k} = M 1
  rw [recordPos_one, a269340_eq, G_true_one]
  have hmem : 1 < G true (M 1) := by rw [G_even_pos 1 true rfl]; decide
  apply le_antisymm (Nat.sInf_le (s := {k : ℕ | 1 < G true k}) hmem)
  apply le_csInf ⟨M 1, hmem⟩
  intro n hn
  by_contra hlt
  have h01 : n = 0 ∨ n = 1 := by
    have : M 1 = 2 := rfl
    omega
  rw [Set.mem_setOf_eq] at hn
  rcases h01 with h | h
  · rw [h, G_true_zero] at hn; omega
  · rw [h, G_true_one] at hn; omega

private lemma step_odd (t : ℕ) (h : recordPos (2 * t + 2) = M (2 * t + 1)) :
    recordPos (2 * t + 3) = 3 * 4 ^ (2 * t + 1) + M (2 * t + 1) := by
  rw [show 2 * t + 3 = (2 * t + 2) + 1 by omega]
  change sInf {k : ℕ | a269340 (recordPos (2 * t + 2)) < a269340 k} = _
  rw [h, a269340_eq, G_even_pos (2 * t + 1) true (odd_r t)]
  exact next_after_even (2 * t + 1) true (odd_r t)

private lemma recordPos_exact (t : ℕ) :
    recordPos (2 * t + 2) = M (2 * t + 1) ∧
    recordPos (2 * t + 3) = 3 * 4 ^ (2 * t + 1) + M (2 * t + 1) := by
  induction t with
  | zero =>
    have h0 : recordPos (2 * 0 + 2) = M (2 * 0 + 1) := recordPos_two
    exact ⟨h0, step_odd 0 h0⟩
  | succ t ih =>
    have hev : recordPos (2 * (t + 1) + 2) = M (2 * (t + 1) + 1) := by
      rw [show 2 * (t + 1) + 2 = (2 * t + 3) + 1 by omega]
      change sInf {k : ℕ | a269340 (recordPos (2 * t + 3)) < a269340 k} = _
      rw [ih.2, a269340_eq, G_odd_pos (2 * t + 1) true (odd_r t),
        next_after_odd (2 * t + 1) true (odd_r t), show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega]
    exact ⟨hev, step_odd (t + 1) hev⟩

private lemma M_cast (r : ℕ) : (3 : ℚ) * (M r : ℚ) = 2 * ((4 : ℚ) ^ r - 1) := by
  have hMf := M_formula r
  have h1 : 1 ≤ 4 ^ r := Nat.one_le_pow _ 4 (by norm_num)
  have hnat : 3 * M r + 2 = 2 * 4 ^ r := by omega
  have hcast : ((3 * M r + 2 : ℕ) : ℚ) = ((2 * 4 ^ r : ℕ) : ℚ) := congrArg Nat.cast hnat
  push_cast at hcast
  linarith

end OMA.A269341Proof

open OMA.A269341Proof OMA.S_oeis_a269341 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269341.main := by
  have hev : ∀ n, 2 ≤ n → Even n → ∃ t, n = 2 * t + 2 := by
    rintro n hn ⟨s, rfl⟩; exact ⟨s - 1, by omega⟩
  have hod : ∀ n, 3 ≤ n → Odd n → ∃ t, n = 2 * t + 3 := by
    rintro n hn ⟨s, rfl⟩; exact ⟨s - 1, by omega⟩
  constructor
  · intro n
    constructor
    · intro hn he
      obtain ⟨t, rfl⟩ := hev n hn he
      rw [(recordPos_exact t).1, show 2 * t + 2 - 1 = 2 * t + 1 by omega]
      have hq := M_cast (2 * t + 1)
      linarith
    · intro hn ho
      obtain ⟨t, rfl⟩ := hod n hn ho
      rw [(recordPos_exact t).2, show 2 * t + 3 - 2 = 2 * t + 1 by omega]
      have hq := M_cast (2 * t + 1)
      push_cast
      linarith
  · intro n
    constructor
    · intro hn he
      obtain ⟨t, rfl⟩ := hev n hn he
      unfold a269341
      rw [(recordPos_exact t).1, a269340_eq, G_even_pos (2 * t + 1) true (odd_r t)]
      unfold L; push_cast; ring
    · intro hn ho
      obtain ⟨t, rfl⟩ := hod n hn ho
      unfold a269341
      rw [(recordPos_exact t).2, a269340_eq, G_odd_pos (2 * t + 1) true (odd_r t)]
      have hMf := M_formula (2 * t + 1)
      have hMr := M_lt_pow_four (2 * t + 1)
      have h1 : 1 ≤ 4 ^ (2 * t + 1) := Nat.one_le_pow _ 4 (by norm_num)
      have hrel : 11 * (3 * 4 ^ (2 * t + 1) - M (2 * t + 1)) =
          7 * (3 * 4 ^ (2 * t + 1) + M (2 * t + 1)) + 12 := by
        omega
      have hcast := congrArg (Nat.cast : ℕ → ℚ) hrel
      push_cast at hcast ⊢
      linarith
