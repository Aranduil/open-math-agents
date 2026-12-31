import OMAReductions.R_oeis_a221903_R1_H1_R1

-- Reduction oeis-a221903.R1.H1.R1.H2.R1 of step oeis-a221903.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a221903_R1_H1_R1_H2_R1

open OMA.S_oeis_a221903

/-!
For n = 3k put p = 18k(k+7)+19, M = 2^p−1 and E = (M−1)/p.
The two questions concern hits in intervals of residues. A witness in either
question can use any multiplier u^p. With u = 1, compute x = 3^E mod M
once by modular powering, then scan powers of x by modular multiplication.

If M is prime then 2 generates the p-th roots of unity and x is a single
power 2^i. A multiplier u^p can only preserve the result or send it to zero.
The two hits would give distances r = p − (ia mod p) and s = p − (id mod p)
with d·r = a·s modulo p. The bounds force a·s ≤ 3k < d·r < p.
-/

/-- Some exponent from 1 to k, with a freely chosen p-th power multiplier,
gives a residue with a nonzero bit among the leading 3k positions. -/
def H1 : Prop :=
  ∀ k : ℕ, 49 ≤ k →
    let p := 18 * k * (k + 7) + 19
    let M := 2 ^ p - 1
    p.Prime → ∃ a u : ℕ, 1 ≤ a ∧ a ≤ k ∧
      2 ^ (p - 3 * k) ≤ (3 ^ a * u ^ p) ^ ((M - 1) / p) % M

/-- The second interval allows its own exponent and multiplier.
Here we ask for a nonzero bit among just the leading three positions. -/
def H2 : Prop :=
  ∀ k : ℕ, 49 ≤ k →
    let p := 18 * k * (k + 7) + 19
    let M := 2 ^ p - 1
    p.Prime → ∃ d v : ℕ, 3 * k < d ∧ d ≤ 6 * k + 21 ∧
      2 ^ (p - 3) ≤ (3 ^ d * v ^ p) ^ ((M - 1) / p) % M

lemma shape {n : ℕ} (hn : 20 ≤ n) (h : f n % 3 = 1) :
    ∃ k : ℕ, 7 ≤ k ∧ n = 3 * k ∧ f n = 18 * k * (k + 7) + 19 := by
  have h3 : n % 3 = 0 := by
    have hm : (2 * (n % 3) ^ 2 + 42 * (n % 3) + 19) % 3 = 1 := by
      unfold f at h
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using h
    have hb := Nat.mod_lt n (by decide : 0 < 3)
    interval_cases e : n % 3 <;> simp at hm ⊢
  let k := n / 3
  have hk : n = 3 * k := by unfold k; omega
  have hp : f n = 18 * k * (k + 7) + 19 := by
    rw [hk]
    unfold f
    ring
  exact ⟨k, by omega, hk, hp⟩

-- Compare not_prime_mersenne, via LTS Wiki
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/oeis-a221903.R1.H1.R1.H1.lean#L12-L20
lemma proper_mod {p q : ℕ} (hq : 1 < q) (hlt : q + 1 < 2 ^ p)
    (hm : 2 ^ p % q = 1) : ¬ (2 ^ p - 1).Prime := by
  have hd : q ∣ 2 ^ p - 1 := by
    rw [← hm]
    exact Nat.dvd_sub_mod _
  intro h
  rcases h.eq_one_or_self_of_dvd q hd with hb | hb <;> omega

lemma prime_orbit {p : ℕ} (hp : (2 ^ p - 1).Prime) (b : ℕ) :
    b ^ (2 ^ p) ≡ b ^ 2 [MOD 2 ^ p - 1] := by
  let M := 2 ^ p - 1
  have : Fact M.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
  have he : 2 ^ p = M + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  change (b : ZMod M) ^ (2 ^ p) = (b : ZMod M) ^ 2
  refine (congrArg (fun e : ℕ => (b : ZMod M) ^ e) he).trans ?_
  rw [pow_succ, ZMod.pow_card, pow_two]

lemma iterate_mod (m b t : ℕ) :
    (fun a : ℕ => a * a % m)^[t] (b % m) = b ^ (2 ^ t) % m := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul, pow_two, ← Nat.mul_mod]

lemma witness3 {p : ℕ} (h : (fun a : ℕ => a * a % (2 ^ p - 1))^[p] (3 % (2 ^ p - 1)) ≠
    3 ^ 2 % (2 ^ p - 1)) : ¬ (2 ^ p - 1).Prime := by
  intro hm
  apply h
  rw [iterate_mod]
  exact prime_orbit hm 3

lemma chunked {t u r p : ℕ} (he : p = t * u + r)
    (h : let sq := fun a : ℕ => a * a % (2 ^ p - 1)
         sq^[r] ((sq^[t])^[u] (3 % (2 ^ p - 1))) ≠ 3 ^ 2 % (2 ^ p - 1)) :
    ¬ (2 ^ p - 1).Prime := by
  apply witness3
  generalize hM : 2 ^ p - 1 = M at *
  rw [he, Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul]
  exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma initial {k : ℕ} (hk : 7 ≤ k) (hu : k ≤ 19) (hp : (f (3*k)).Prime) :
    ¬ (2 ^ f (3*k) - 1).Prime := by
  interval_cases k
  · apply witness3
    decide +kernel
  · exact proper_mod (q := 248407) (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num [f] at hp
  · apply witness3
    decide +kernel
  · apply witness3
    decide +kernel
  all_goals norm_num [f] at hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma mid {k : ℕ} (hk : 20 ≤ k) (hu : k ≤ 31) (hp : (f (3*k)).Prime) :
    ¬ (2 ^ f (3*k) - 1).Prime := by
  interval_cases k
  · exact proper_mod (q := 263751599) (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num [f] at hp
  · exact proper_mod (q := 58918367) (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num [f] at hp
  · exact proper_mod (q := 536441) (by decide) (by decide +kernel) (by decide +kernel)
  · exact proper_mod (q := 439058551) (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num [f] at hp
  · norm_num [f] at hp
  · exact proper_mod (q := 176591) (by decide) (by decide +kernel) (by decide +kernel)
  all_goals norm_num [f] at hp

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
lemma later {k : ℕ} (hk : 32 ≤ k) (hu : k ≤ 48) (hp : (f (3*k)).Prime) :
    ¬ (2 ^ f (3*k) - 1).Prime := by
  interval_cases k
  · apply chunked (t := 150) (u := 149) (r := 133) (by decide)
    decide +kernel
  · norm_num [f] at hp
  · apply chunked (t := 159) (u := 157) (r := 148) (by decide)
    decide +kernel
  · apply chunked (t := 163) (u := 162) (r := 73) (by decide)
    decide +kernel
  · apply chunked (t := 167) (u := 166) (r := 161) (by decide)
    decide +kernel
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp
  · exact proper_mod (q := 102144937) (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num [f] at hp
  · norm_num [f] at hp
  · norm_num [f] at hp

lemma exponent_divides {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p ∣ 2 ^ p - 1 - 1 := by
  have h8 : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp3
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.sub_sub, ← Nat.modEq_iff_dvd' (show 1 + 1 ≤ 2 ^ p by omega),
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card]

lemma projection {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : (2 ^ p - 1).Prime) :
    ∃ i < p, 3 ^ ((2 ^ p - 1 - 1) / p) % (2 ^ p - 1) = 2 ^ i := by
  let M := 2 ^ p - 1
  have h2 : 2 ^ p = M + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have h3 : 3 < M := by
    have h8 : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp3
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact M.Prime := ⟨hm⟩
  have hd : p ∣ M - 1 := exponent_divides hp hp3
  have ht : (2 : ZMod M) ^ p = 1 := by
    have he := congrArg (Nat.cast : ℕ → ZMod M) h2
    simpa using he
  have hne : (2 : ZMod M) ≠ 1 := by
    intro h
    have : Fact (1 < M) := ⟨by omega⟩
    have he := congrArg ZMod.val h
    rw [ZMod.val_ofNat, Nat.mod_eq_of_lt (show 2 < M by omega), ZMod.val_one] at he
    contradiction
  have hr : IsPrimitiveRoot (2 : ZMod M) p := by
    rw [← orderOf_eq_prime ht hne]
    exact IsPrimitiveRoot.orderOf _
  have hnz : (3 : ZMod M) ≠ 0 := by
    intro h
    have hdv : M ∣ 3 := (ZMod.natCast_eq_zero_iff 3 M).mp (by exact_mod_cast h)
    exact (not_le_of_gt h3) (Nat.le_of_dvd (by decide) hdv)
  have hz : ((3 : ZMod M) ^ ((M - 1) / p)) ^ p = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hd]
    exact ZMod.pow_card_sub_one_eq_one hnz
  obtain ⟨i, hi, he⟩ := hr.eq_pow_of_pow_eq_one hz
  have hiM : 2 ^ i < M := by
    have h1 : 2 ^ (i + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hi
    rw [pow_succ] at h1
    omega
  have he' : (3 ^ ((M - 1) / p) : ℕ) ≡ 2 ^ i [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
    push_cast
    exact he.symm
  unfold Nat.ModEq at he'
  exact ⟨i, hi, he'.trans (Nat.mod_eq_of_lt hiM)⟩

lemma twist_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : (2 ^ p - 1).Prime) (b a : ℕ) :
    (b * a ^ p) ^ ((2 ^ p - 1 - 1) / p) % (2 ^ p - 1) ≤
      b ^ ((2 ^ p - 1 - 1) / p) % (2 ^ p - 1) := by
  let M := 2 ^ p - 1
  have h3 : 3 < M := by
    have h8 : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp3
    unfold M
    omega
  have hd : p ∣ M - 1 := exponent_divides hp hp3
  change (b * a ^ p) ^ ((M - 1) / p) % M ≤ b ^ ((M - 1) / p) % M
  rw [mul_pow, ← pow_mul, Nat.mul_div_cancel' hd]
  by_cases h : M ∣ a
  · have ha := dvd_pow h (by omega : M - 1 ≠ 0)
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right ha _)]
    exact Nat.zero_le _
  · have hc : a.Coprime M := (hm.coprime_iff_not_dvd.mpr h).symm
    have hu := Nat.ModEq.pow_card_sub_one_eq_one hm hc
    have hw := hu.mul_left (b ^ ((M - 1) / p))
    rw [mul_one] at hw
    exact le_of_eq hw

lemma rotate {p i : ℕ} (hp : 3 ≤ p) (a : ℕ)
    (hx : 3 ^ ((2 ^ p - 1 - 1) / p) % (2 ^ p - 1) = 2 ^ i) :
    (3 ^ a) ^ ((2 ^ p - 1 - 1) / p) % (2 ^ p - 1) = 2 ^ (i * a % p) := by
  let M := 2 ^ p - 1
  have hb : 2 ^ p ≡ 1 [MOD M] :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (dvd_refl _) |>.symm
  have hr : 2 ^ (i * a) ≡ 2 ^ (i * a % p) [MOD M] := by
    have h := (hb.pow (i * a / p)).mul_left (2 ^ (i * a % p))
    rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at h
    exact h
  have hlt : 2 ^ (i * a % p) < M := by
    have h1 : 2 ^ (i * a % p + 1) ≤ 2 ^ p :=
      Nat.pow_le_pow_right (by decide) (Nat.mod_lt _ (by omega))
    have h8 : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    rw [pow_succ] at h1
    unfold M
    omega
  rw [← pow_mul, Nat.mul_comm a, pow_mul, Nat.pow_mod, hx, ← pow_mul]
  unfold Nat.ModEq at hr
  exact hr.trans (Nat.mod_eq_of_lt hlt)

lemma distances {p a d i m : ℕ} (hp : 0 < p)
    (ha : a ≤ m) (hd : 3 * m < d) (hpd : 3 * m * d < p)
    (hu : p - 3 * m ≤ i * a % p) (hv : p - 3 ≤ i * d % p) : False := by
  let u := i * a % p
  let v := i * d % p
  have hu' : u < p := Nat.mod_lt _ hp
  have hv' : v < p := Nat.mod_lt _ hp
  have h1 : (p - u) * d < p :=
    lt_of_le_of_lt (Nat.mul_le_mul_right d (show p - u ≤ 3 * m by omega)) hpd
  have h2 : (p - v) * a ≤ 3 * m := Nat.mul_le_mul (by omega) ha
  have h3 : d ≤ (p - u) * d := by
    simpa using Nat.mul_le_mul_right d (by omega : 1 ≤ p - u)
  have hc : u * d ≡ v * a [MOD p] := by
    unfold u v Nat.ModEq
    rw [Nat.mod_mul_mod, Nat.mod_mul_mod, mul_right_comm i]
  have hx : (p - u) * d ≡ (p - v) * a [MOD p] := by
    have he : (p - u) * d + u * d = p * d := by rw [← Nat.add_mul, Nat.sub_add_cancel hu'.le]
    have hf : (p - v) * a + v * a = p * a := by rw [← Nat.add_mul, Nat.sub_add_cancel hv'.le]
    apply Nat.ModEq.add_right_cancel hc
    rw [he, hf]
    simp [Nat.ModEq]
  unfold Nat.ModEq at hx
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show (p - v) * a < p by omega)] at hx
  omega

lemma tail {k p : ℕ} (h1 : H1) (h2 : H2) (hk : 49 ≤ k)
    (he : p = 18 * k * (k + 7) + 19) (hp : p.Prime) :
    ¬ (2 ^ p - 1).Prime := by
  subst p
  let p := 18 * k * (k + 7) + 19
  have hp3 : 3 ≤ p := by unfold p; omega
  intro hm
  obtain ⟨i, _, hx⟩ := projection hp hp3 hm
  obtain ⟨a, u, _, ha, hu⟩ := h1 k hk hp
  obtain ⟨d, v, hd, hd', hv⟩ := h2 k hk hp
  have ha' := hu.trans (twist_le hp hp3 hm (3 ^ a) u)
  have hd'' := hv.trans (twist_le hp hp3 hm (3 ^ d) v)
  rw [rotate hp3 a hx] at ha'
  rw [rotate hp3 d hx] at hd''
  have hpd : 3 * k * d < p := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left (3 * k) hd') ?_
    unfold p
    nlinarith
  exact distances (i := i) (show 0 < p by omega) ha hd hpd
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ha')
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd'')

theorem main : H1 → H2 → OMA.R_oeis_a221903_R1_H1_R1.H2 := by
  intro h1 h2 n hn hp h
  obtain ⟨k, hk, rfl, he⟩ := shape hn h
  by_cases h₁ : k ≤ 19
  · exact initial hk h₁ hp
  by_cases h₂ : k ≤ 31
  · exact mid (by omega) h₂ hp
  by_cases h₃ : k ≤ 48
  · exact later (by omega) h₃ hp
  exact tail h1 h2 (by omega) he hp

end OMA.R_oeis_a221903_R1_H1_R1_H2_R1
