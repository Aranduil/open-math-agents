import OMAStatements.S_oeis_a351341

-- Credit: @dchaplinsky
-- Source: https://oeis.org/A351341
/-!
We resolve 11 residue classes modulo 16 in the sixth-power case.
All mixed representations reduce to targets free of a common power.
In the last question only exponent 9 and primes above 3 remain.
-/

namespace OMA.R_oeis_a351341_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb115752e85fcf957d24b3b2bc50a55d674ab4/reductions/oeis-a351341.R1.lean (via LTS Wiki)
-- Credit: @PaulClark4AWC
-- The next lemmas through four_case_two_mod_eight are copied from R1.
/-- An even power with exponent at least 4 is 0 or 1 modulo 8. -/
theorem pow_even_mod_eight (x m : ℕ) (hm : 2 ≤ m) :
    x ^ (2 * m) % 8 = 0 ∨ x ^ (2 * m) % 8 = 1 := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · left
    have hd : 8 ∣ (a + a) ^ (2 * m) := by
      rw [← two_mul, mul_pow]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega : 3 ≤ 2 * m)) _
    exact Nat.mod_eq_zero_of_dvd hd
  · right
    obtain ⟨c, hc⟩ := Nat.even_mul_succ_self a
    have h2 : (2 * a + 1) ^ 2 = 8 * c + 1 := by
      have : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
      rw [this, hc]; ring
    rw [pow_mul, h2, Nat.pow_mod]
    have : (8 * c + 1) % 8 = 1 := by omega
    rw [this, one_pow]
    rfl

/-- Conjecture 3 for even k > 3, by reduction modulo 8. -/
theorem even_case (k : ℕ) (hk : 3 < k) (he : k % 2 = 0) (x y z w : ℕ) :
    x ^ k + y ^ k ≠ z ^ k + w ^ k + 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  have hm : 2 ≤ m := by omega
  have hx := pow_even_mod_eight x m hm
  have hy := pow_even_mod_eight y m hm
  have hz := pow_even_mod_eight z m hm
  have hw := pow_even_mod_eight w m hm
  intro h
  omega

/-- First identity: 2 X^4 - (X^2 + T)^2 - (X^2 - T - 1)^2 = 2 X^2 - T^2 - (T + 1)^2. -/
theorem key_odd (X T : ℤ) : ∃ x y z w : ℕ,
    2 * X ^ 2 - T ^ 2 - (T + 1) ^ 2 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  refine ⟨X.natAbs, X.natAbs, (X ^ 2 + T).natAbs, (X ^ 2 - T - 1).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 4)]
  ring

/-- Second identity: X^4 + Y^4 - (X^2 - 1)^2 - (Y^2 + 1)^2 = 2 X^2 - 2 Y^2 - 2. -/
theorem key_even (X Y : ℤ) : ∃ x y z w : ℕ,
    2 * X ^ 2 - 2 * Y ^ 2 - 2 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  refine ⟨X.natAbs, Y.natAbs, (X ^ 2 - 1).natAbs, (Y ^ 2 + 1).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 4)]
  ring

/-- Conjecture 2 for k = 4 and every integer n that is not 2 (mod 8). -/
theorem four_case (n : ℤ) (hn : n % 8 ≠ 2) : ∃ x y z w : ℕ,
    n = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  rcases Int.emod_two_eq_zero_or_one n with h0 | h1
  · obtain ⟨N, hN⟩ : ∃ N : ℤ, n = 2 * N - 2 := ⟨n / 2 + 1, by omega⟩
    rcases Int.emod_two_eq_zero_or_one N with hN0 | hN1
    · obtain ⟨q, hq⟩ : ∃ q : ℤ, N = 4 * q := ⟨N / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := key_even (q + 1) (q - 1)
      exact ⟨x, y, z, w, by rw [← h, hN, hq]; ring⟩
    · obtain ⟨X, hX⟩ : ∃ X : ℤ, N = 2 * X - 1 := ⟨(N + 1) / 2, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := key_even X (X - 1)
      exact ⟨x, y, z, w, by rw [← h, hN, hX]; ring⟩
  · obtain ⟨M, hM⟩ : ∃ M : ℤ, n = 2 * M - 1 := ⟨(n + 1) / 2, by omega⟩
    by_cases hM1 : 1 ≤ M
    · obtain ⟨x, y, z, w, h⟩ := key_odd M (M - 1)
      exact ⟨x, y, z, w, by rw [← h, hM]; ring⟩
    · obtain ⟨x, y, z, w, h⟩ := key_odd (-M) (-M)
      exact ⟨x, y, z, w, by rw [← h, hM]; ring⟩

/-- Third identity: (2t^2-1)^4 + 1^4 - (4t^3+2t^2-6t)^2 - (4t^4-6t^2-2t+4)^2 = 16 t - 14. -/
theorem key_2_mod_16 (t : ℤ) : ∃ x y z w : ℕ,
    16 * t - 14 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  refine ⟨(2 * t ^ 2 - 1).natAbs, 1, (4 * t ^ 3 + 2 * t ^ 2 - 6 * t).natAbs,
    (4 * t ^ 4 - 6 * t ^ 2 - 2 * t + 4).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 4)]
  push_cast
  ring

/-- Fourth identity:
(2t^2-1)^4 + (2t^2+1)^4 - (4t^4+4t^3-2)^2 - (4t^4-4t^3-4t^2-4t+2)^2 = 16 t - 6. -/
theorem key_10_mod_16 (t : ℤ) : ∃ x y z w : ℕ,
    16 * t - 6 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  refine ⟨(2 * t ^ 2 - 1).natAbs, (2 * t ^ 2 + 1).natAbs, (4 * t ^ 4 + 4 * t ^ 3 - 2).natAbs,
    (4 * t ^ 4 - 4 * t ^ 3 - 4 * t ^ 2 - 4 * t + 2).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 4)]
  ring

/-- Conjecture 2 for k = 4 and every integer n = 2 (mod 8). -/
theorem four_case_two_mod_eight (n : ℤ) (hn : n % 8 = 2) : ∃ x y z w : ℕ,
    n = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 - ((z : ℤ) ^ 2 + (w : ℤ) ^ 2) := by
  by_cases h16 : n % 16 = 2
  · obtain ⟨x, y, z, w, h⟩ := key_2_mod_16 ((n + 14) / 16)
    exact ⟨x, y, z, w, by rw [← h]; omega⟩
  · obtain ⟨x, y, z, w, h⟩ := key_10_mod_16 ((n + 6) / 16)
    exact ⟨x, y, z, w, by rw [← h]; omega⟩

-- The sixth-power constructions below are new to this reduction.

/-- A free sixth power and a linear term.  The choices D = 1, 2 give slopes -8, 8. -/
theorem sixth_shift (D t Y : ℤ) : ∃ x y z w : ℕ,
    4 * D * (D^2-3) * t + Y^6 - 16 * D^2 - (1+D^2)^2 =
      (x : ℤ)^6 + (y : ℤ)^6 - ((z : ℤ)^2 + (w : ℤ)^2) := by
  refine ⟨t.natAbs, Y.natAbs, (t^3-2*t-4*D).natAbs,
    (2*t^2+2*D*t-1-D^2).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 6)]
  ring

theorem sixth_one (t Y : ℤ) : ∃ x y z w : ℕ,
    Y^6 - 256 * (t+5) = (x : ℤ)^6 + (y : ℤ)^6 - ((z : ℤ)^2 + (w : ℤ)^2) := by
  refine ⟨t.natAbs, Y.natAbs, (t^3-8*t-32).natAbs, (4*t^2+8*t-16).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 6)]
  ring

theorem sixth_fourteen (t : ℤ) : ∃ x y z w : ℕ,
    -16 * t - 178 = (x : ℤ)^6 + (y : ℤ)^6 - ((z : ℤ)^2 + (w : ℤ)^2) := by
  refine ⟨t.natAbs, t.natAbs, (t^3+2*t^2-6*t+3).natAbs,
    (t^3-2*t^2+2*t+13).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, Even.pow_abs (by decide : Even 6)]
  ring

set_option maxHeartbeats 600000 in
theorem sixth_root_256 (n : ℤ) (hn : n % 8 = 1) :
    ∃ Y : ℤ, Y ^ 6 % 256 = n % 256 := by
  have table : ∀ i : Fin 32, ∃ y : Fin 64,
      (y.val : ℤ)^6 % 256 = 8 * (i.val : ℤ) + 1 := by decide +kernel
  let i : Fin 32 := ⟨(n%256 / 8).toNat, by omega⟩
  obtain ⟨y, hy⟩ := table i
  refine ⟨y.val, hy.trans ?_⟩
  dsimp [i]
  omega

theorem sixth_classes (n : ℤ) (hn : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 4 ∨
    n % 8 = 5 ∨ n % 8 = 7 ∨ n % 16 = 14) :
    ∃ x y z w : ℕ, n = (x : ℤ)^6 + (y : ℤ)^6 - ((z : ℤ)^2 + (w : ℤ)^2) := by
  rcases hn with h | h | h | h | h | h
  · obtain ⟨x,y,z,w,he⟩ := sixth_shift 2 ((n+88)/8) 1
    exact ⟨x,y,z,w,by rw [← he]; norm_num; omega⟩
  · obtain ⟨Y,hy⟩ := sixth_root_256 n h
    obtain ⟨x,y,z,w,he⟩ := sixth_one ((Y^6 - n)/256 - 5) Y
    exact ⟨x,y,z,w,by rw [← he]; omega⟩
  · obtain ⟨x,y,z,w,he⟩ := sixth_shift 1 ((-n-20)/8) 0
    exact ⟨x,y,z,w,by rw [← he]; norm_num; omega⟩
  · obtain ⟨x,y,z,w,he⟩ := sixth_shift 1 ((-n-19)/8) 1
    exact ⟨x,y,z,w,by rw [← he]; norm_num; omega⟩
  · obtain ⟨x,y,z,w,he⟩ := sixth_shift 2 ((n+89)/8) 0
    exact ⟨x,y,z,w,by rw [← he]; norm_num; omega⟩
  · obtain ⟨x,y,z,w,he⟩ := sixth_fourteen ((-n-178)/16)
    exact ⟨x,y,z,w,by rw [← he]; omega⟩

theorem power_descent (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hbase : ∀ n : ℤ, (∀ a : ℕ, 2 ≤ a → ¬ (a:ℤ)^(k*l) ∣ n) →
      ∃ x y z w : ℕ, n = (x:ℤ)^k + (y:ℤ)^k - ((z:ℤ)^l + (w:ℤ)^l)) :
    ∀ n : ℤ, ∃ x y z w : ℕ, n = (x:ℤ)^k + (y:ℤ)^k - ((z:ℤ)^l + (w:ℤ)^l) := by
  intro n
  induction n using WellFounded.induction (measure (fun m : ℤ => m.natAbs)).wf with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨0,0,0,0,by simp [hn, zero_pow hk.ne', zero_pow hl.ne']⟩
    by_cases hf : ∀ a : ℕ, 2 ≤ a → ¬ (a:ℤ)^(k*l) ∣ n
    · exact hbase n hf
    push Not at hf
    obtain ⟨a, ha, m, hm⟩ := hf
    have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr (by
      intro h
      rw [h, mul_zero] at hm
      exact hn hm)
    have hpow : 1 < a^(k*l) := one_lt_pow₀ (by omega) (Nat.mul_pos hk hl).ne'
    have hlt : m.natAbs < n.natAbs := by
      rw [hm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hpow hpos
    obtain ⟨x,y,z,w,he⟩ := ih m hlt
    refine ⟨a^l*x, a^l*y, a^k*z, a^k*w, ?_⟩
    rw [hm, he]
    push_cast
    simp only [mul_pow, ← pow_mul, Nat.mul_comm l k]
    ring

theorem large_factor (a : ℕ) (ha : 1 < a) (h2 : ¬ 2 ∣ a) (h3 : ¬ 3 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ a := by
  have hp := Nat.minFac_prime ha.ne'
  have hd := Nat.minFac_dvd a
  refine ⟨a.minFac, hp, ?_, hd⟩
  have hfour : a.minFac ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
  have ht : a.minFac ≠ 2 := fun he => h2 (he ▸ hd)
  have hh : a.minFac ≠ 3 := fun he => h3 (he ▸ hd)
  have := hp.two_le
  omega

theorem exponent_split (k : ℕ) (hk : 3 < k) (ho : k % 2 = 1) :
    9 ∣ k ∨ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ k := by
  by_cases h3 : 3 ∣ k
  · obtain ⟨a, rfl⟩ := h3
    by_cases ht : 3 ∣ a
    · exact .inl (by omega)
    obtain ⟨p,hp,h5,hd⟩ := large_factor a (by omega) (by omega) ht
    exact .inr ⟨p,hp,h5,dvd_mul_of_dvd_right hd 3⟩
  · exact .inr (large_factor k (by omega) (by omega) h3)

theorem power_transfer (p k : ℕ) (hd : p ∣ k)
    (h : ∀ a b c d : ℕ, a^p + b^p ≠ c^p + d^p + 3) (x y z w : ℕ) :
    x^k + y^k ≠ z^k + w^k + 3 := by
  obtain ⟨t, rfl⟩ := hd
  rw [Nat.mul_comm p t]
  simp only [pow_mul]
  exact h _ _ _ _

def H1 : Prop :=
  ∀ k ∈ ({4, 5} : Finset ℕ), ∀ n : ℤ,
    (∀ a : ℕ, 2 ≤ a → ¬ (a:ℤ)^(k*3) ∣ n) →
    ∃ x y z w : ℕ, n = (x:ℤ)^k + (y:ℤ)^k - ((z:ℤ)^3 + (w:ℤ)^3)

def H2 : Prop :=
  ∀ k ∈ ({5, 7} : Finset ℕ), ∀ n : ℤ,
    (∀ a : ℕ, 2 ≤ a → ¬ (a:ℤ)^(k*2) ∣ n) →
    ∃ x y z w : ℕ, n = (x:ℤ)^k + (y:ℤ)^k - ((z:ℤ)^2 + (w:ℤ)^2)

def H3 : Prop :=
  ∀ n : ℤ, (n % 8 = 2 ∨ n % 8 = 3 ∨ n % 16 = 6) →
    (∀ a : ℕ, 2 ≤ a → ¬ (a:ℤ)^12 ∣ n) →
    ∃ x y z w : ℕ, n = (x:ℤ)^6 + (y:ℤ)^6 - ((z:ℤ)^2 + (w:ℤ)^2)

def H4 : Prop :=
  ∀ k : ℕ, (k = 9 ∨ (k.Prime ∧ 5 ≤ k)) →
    ∀ x y z w : ℕ, x^k + y^k ≠ z^k + w^k + 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a351341.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hp : 0 < k := by simp at hk; omega
    exact power_descent k 3 hp (by decide) (h1 k hk)
  · intro k hk
    by_cases h : k = 4
    · subst k
      intro n
      by_cases h8 : n % 8 = 2
      · exact four_case_two_mod_eight n h8
      · exact four_case n h8
    by_cases he : k = 6
    · subst k
      apply power_descent 6 2 (by decide) (by decide)
      intro n hn
      by_cases hr : n % 8 = 2 ∨ n % 8 = 3 ∨ n % 16 = 6
      · exact h3 n hr hn
      · exact sixth_classes n (by omega)
    simp at hk
    exact power_descent k 2 (by omega) (by decide) (h2 k (by simp; omega))
  · intro k hk x y z w
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · exact even_case k hk he x y z w
    rcases exponent_split k hk ho with h9 | ⟨p,hp,h5,hd⟩
    · exact power_transfer 9 k h9 (h4 9 (.inl rfl)) x y z w
    · exact power_transfer p k hd (h4 p (.inr ⟨hp,h5⟩)) x y z w

end OMA.R_oeis_a351341_R2

