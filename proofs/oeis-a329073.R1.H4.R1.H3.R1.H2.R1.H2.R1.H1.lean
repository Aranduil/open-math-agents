import OMAReductions.R_oeis_a329073_R1_H4_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a329073.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @BAIPIAOKER

/-!
# The duality for the two trinomial sums

A single pass produces the exact coefficients and both homogeneous sums for
all truncations.  At index k the last two entries are (-6)^k S0(-6,k) and
(-50)^k S0(-50,k).  Multiplying by 50^k and 6^k respectively puts them on
the same scale (-300)^k.  No inverses modulo the varying p² are needed.

The certificate covers 600 < p ≤ 2400, so it suffices to restrict its upper
bound for H1. We use the recurrence and reciprocity lemmas of @MK-Henry
in the ancestor reductions. The character calculation adapts the mod-12
split of @AmbiguousBazooka (receipt 179155) in
proofs/oeis-a329073.R1.H4.R1.H3.R1.H2.R1.H1.lean.
-/

namespace OMA.TrinomialDuality

open OMA.S_oeis_a329073 OMA.R_oeis_a329073_R1 OMA.R_oeis_a329073_R1_H4_R1

private structure State where
  v : ℤ
  v' : ℤ
  t : ℤ
  t' : ℤ
  a : ℤ
  b : ℤ

private def start : State := ⟨1, 4, 1, 1, 0, 0⟩

private def step (k : ℕ) (s : State) : State :=
  let z : ℤ := k
  let u := s.v * (s.t * s.t)
  ⟨s.v', ((2*z+3)*4*s.v' - (z+1)*12*s.v) / (z+2),
   s.t', ((2*z+3)*s.t' - (z+1)*5*s.t) / (z+2),
   -6 * (s.a + u), -50 * (s.b + u)⟩

private def chi (p : ℕ) : ℤ :=
  if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1

private def delta (p : ℕ) (s : State) : ℤ :=
  ((50 ^ p : ℕ) : ℤ) * s.a - chi p * ((6 ^ p : ℕ) : ℤ) * s.b

private def test (p : ℕ) (s : State) : Bool :=
  if 600 < p ∧ Nat.gcd p (Nat.factorial 49) = 1 then delta p s % ((p : ℤ)^2) == 0 else true

private def sweep : ℕ → ℕ → State → Bool
  | 0, _, _ => true
  | r+1, k, s =>
    let t := step k s
    test (k+1) t && sweep r (k+1) t

private def Valid (k : ℕ) (s : State) : Prop :=
  s.v = T k 4 1 ∧ s.v' = T (k+1) 4 1 ∧
  s.t = T k 1 (-1) ∧ s.t' = T (k+1) 1 (-1) ∧
  (s.a : ℚ) = (-6 : ℚ)^k * S0 (-6) k ∧
  (s.b : ℚ) = (-50 : ℚ)^k * S0 (-50) k

private lemma initial : Valid 0 start := by
  simp [Valid, start, T_zero, T_one, S0]

-- T_rec3 proves exactness of the integer division, even for negative T.
private lemma nextT (b c : ℤ) (k : ℕ) :
    ((2*(k : ℤ)+3)*b*T (k+1) b c - ((k : ℤ)+1)*(b^2-4*c)*T k b c) /
      ((k : ℤ)+2) = T (k+2) b c := by
  rw [T_rec3 b c k, sub_sub_cancel, Int.mul_ediv_cancel_left _ (by omega)]

private lemma horner (q : ℚ) (hq : q ≠ 0) (k : ℕ) :
    q * (q^k * S0 q k + (U k : ℚ)) = q^(k+1) * S0 q (k+1) := by
  rw [S0, S0, Finset.sum_range_succ, pow_succ, mul_add, mul_add]
  congr 1
  · ring
  · field_simp

private lemma advance {k : ℕ} {s : State} (hs : Valid k s) :
    Valid (k+1) (step k s) := by
  obtain ⟨hv, hv', ht, ht', ha, hb⟩ := hs
  unfold Valid
  dsimp only [step]
  refine ⟨hv', ?_, ht', ?_, ?_, ?_⟩
  · rw [hv', hv]
    simpa only [show (4 : ℤ)^2-4*1 = 12 by norm_num] using nextT 4 1 k
  · rw [ht', ht]
    simpa only [show (1 : ℤ)^2-4*(-1) = 5 by norm_num, mul_one] using nextT 1 (-1) k
  · rw [hv, ht, ← sq, show T k 4 1 * T k 1 (-1)^2 = U k from rfl]
    push_cast
    rw [ha]
    exact horner (-6) (by norm_num) k
  · rw [hv, ht, ← sq, show T k 4 1 * T k 1 (-1)^2 = U k from rfl]
    push_cast
    rw [hb]
    exact horner (-50) (by norm_num) k

private lemma character {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    jacobiSym 3 p = chi p := by
  unfold chi
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro he
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
    omega
  have hm : p % 3 = p % 12 % 3 := by omega
  have hb := Nat.mod_lt p (by decide : 0 < 12)
  rcases show p % 4 = 1 ∨ p % 4 = 3 by omega with h | h
  · rw [recip_one h, jacobiSym.mod_left p 3, ← Int.natCast_emod, hm]
    interval_cases e : p % 12 <;> first | omega | norm_num
  · rw [recip_three h, jacobiSym.mod_left p 3, ← Int.natCast_emod, hm]
    interval_cases e : p % 12 <;> first | omega | norm_num

-- Clearing both denominators before reduction leaves one integer difference.
private lemma scale {p : ℕ} {s : State} (hs : Valid p s) :
    (delta p s : ℚ) = (-300 : ℚ)^p * (S0 (-6) p - (chi p : ℚ) * S0 (-50) p) := by
  obtain ⟨_, _, _, _, ha, hb⟩ := hs
  unfold delta
  push_cast
  rw [ha, hb, mul_sub]
  have h₁ : (50 : ℚ)^p * (-6)^p = (-300)^p := by rw [← mul_pow]; norm_num
  have h₂ : (6 : ℚ)^p * (-50)^p = (-300)^p := by rw [← mul_pow]; norm_num
  calc
    _ = (50^p * (-6 : ℚ)^p) * S0 (-6) p -
        (6^p * (-50 : ℚ)^p) * ((chi p : ℚ) * S0 (-50) p) := by ring
    _ = _ := by rw [h₁, h₂]

private lemma small {p m : ℕ} (hp : p.Prime) (hlo : 600 < p)
    (hm : 0 < m) (hm' : m ≤ 600) : Nat.Coprime p m := by
  exact hp.coprime_iff_not_dvd.mpr fun hd => (not_lt.mpr (Nat.le_of_dvd hm hd)) (by omega)

-- Every composite up to 2400 has a factor at most 49. For soundness
-- we need only the converse check that the sieve keeps every target prime.
private lemma passes {p : ℕ} (hp : p.Prime) (hlo : 600 < p) :
    Nat.gcd p (Nat.factorial 49) = 1 :=
  hp.coprime_factorial_of_lt (by omega)

private lemma test_sound {p : ℕ} {s : State} (hp : p.Prime) (hlo : 600 < p)
    (hs : Valid p s) (ht : test p s = true) :
    CongSq (S0 (-6) p) ((jacobiSym 3 p : ℚ) * S0 (-50) p) p := by
  unfold test at ht
  rw [if_pos ⟨hlo, passes hp hlo⟩, beq_iff_eq] at ht
  obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero ht
  have h := scale hs
  rw [hz] at h
  push_cast at h
  rw [character hp (by omega)]
  refine ⟨(z : ℚ) / ((-300 : ℚ)^p), ?_, ?_⟩
  · rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (by norm_num : (-300 : ℚ) ≠ 0)), mul_comm]
    exact h.symm
  · -- Reduction of z / (-300)^p can only remove factors from the denominator.
    have hd := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd z ((-300 : ℤ)^p))
    have hd' : ((z : ℚ) / ((-300 : ℚ)^p)).den ∣ 300^p := by
      simpa [Rat.divInt_eq_div, Int.natAbs_pow] using hd
    exact Nat.Coprime.coprime_dvd_left hd' ((small hp hlo (by decide : 0 < 300)
      (by decide)).symm.pow_left p)

private lemma sweep_sound {p : ℕ} (hp : p.Prime) (hlo : 600 < p)
    (r k : ℕ) (s : State) (hs : Valid k s) (hl : k < p) (hu : p ≤ k+r)
    (hc : sweep r k s = true) :
    CongSq (S0 (-6) p) ((jacobiSym 3 p : ℚ) * S0 (-50) p) p := by
  induction r generalizing k s with
  | zero => omega
  | succ r ih =>
    rw [sweep, Bool.and_eq_true] at hc
    by_cases he : p = k+1
    · subst p
      exact test_sound hp hlo (advance hs) hc.1
    · exact ih (k+1) (step k s) (advance hs) (by omega) (by omega) hc.2

private lemma certificate : sweep 2400 0 start = true := by decide +kernel

theorem extended_band (p : ℕ) (hlo : 600 < p) (hhi : p ≤ 2400) (hp : p.Prime) :
    CongSq (S0 (-6) p) ((jacobiSym 3 p : ℚ) * S0 (-50) p) p :=
  sweep_sound hp hlo 2400 0 start initial (by omega) (by omega) certificate

end OMA.TrinomialDuality

theorem OMA.solution : OMA.R_oeis_a329073_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 :=
  fun p hlo hhi hp _ => OMA.TrinomialDuality.extended_band p hlo (by omega) hp
