import OMAReductions.R_oeis_a329073_R1_H4_R1_H3_R1_H2_R1

namespace OMA.Proof_A329073_H3_600

open OMA.S_oeis_a329073 OMA.R_oeis_a329073_R1 OMA.R_oeis_a329073_R1_H4_R1

private lemma inv_cancel_int {m k inv : ℕ} {a b : ℤ} (hm1 : 1 < m) (hinv : (k * inv) % m = 1)
    (h : (k : ℤ) * a ≡ b [ZMOD (m : ℤ)]) :
    a ≡ b * (inv : ℤ) [ZMOD (m : ℤ)] := by
  have h1 : (k : ℤ) * (inv : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
    have : ((k * inv : ℕ) % m : ℕ) = 1 % m := by rw [hinv, Nat.mod_eq_of_lt hm1]
    exact_mod_cast this
  calc a = a * 1 := (mul_one a).symm
    _ ≡ a * ((k : ℤ) * (inv : ℤ)) [ZMOD (m : ℤ)] := Int.ModEq.mul_left a h1.symm
    _ = ((k : ℤ) * a) * (inv : ℤ) := by ring
    _ ≡ b * (inv : ℤ) [ZMOD (m : ℤ)] := Int.ModEq.mul_right (inv : ℤ) h

private lemma modEq_nat_of_eq_mod {m x y : ℕ} (h : x = y % m) : (x : ℤ) ≡ (y : ℤ) [ZMOD (m : ℤ)] := by
  rw [h]
  show ((y % m : ℕ) : ℤ) % (m : ℤ) = (y : ℤ) % (m : ℤ)
  have : (y % m) % m = y % m := Nat.mod_mod y m
  exact_mod_cast this

private lemma congSq_symm {u v : ℚ} {p : ℕ} (h : CongSq u v p) : CongSq v u p := by
  obtain ⟨r, hr, hc⟩ := h
  refine ⟨-r, by linear_combination -hr, ?_⟩
  simpa using hc

private lemma congSq_of_num_modEq {p : ℕ} {q : ℤ} {ans : ℕ}
    (hcop : Nat.Coprime q.natAbs p) (hq0 : q ≠ 0)
    (hme : q ^ (p - 1) * (ans : ℤ) ≡ ∑ k ∈ Finset.range p, U k * q ^ (p - 1 - k) [ZMOD ((p * p : ℕ) : ℤ)]) :
    CongSq (S0 (q : ℚ) p) (ans : ℚ) p := by
  have hme_sq : q ^ (p - 1) * (ans : ℤ) ≡
      ∑ k ∈ Finset.range p, U k * q ^ (p - 1 - k) [ZMOD (p : ℤ) ^ 2] := by
    simpa [sq] using hme
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hme_sq
  have hqpow_ne : (q : ℚ) ^ (p - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq0)
  have hmul_sum : (q : ℚ) ^ (p - 1) * S0 (q : ℚ) p =
      ∑ k ∈ Finset.range p, (U k : ℚ) * (q : ℚ) ^ (p - 1 - k) := by
    simp only [S0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkp : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
    have hpow_eq : (q : ℚ) ^ (p - 1) = (q : ℚ) ^ (p - 1 - k) * (q : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkp]
    rw [hpow_eq]; field_simp [hqpow_ne]
  have htq : (∑ k ∈ Finset.range p, (U k : ℚ) * (q : ℚ) ^ (p - 1 - k)) -
      (q : ℚ) ^ (p - 1) * (ans : ℚ) = (p : ℚ) ^ 2 * (t : ℚ) := by
    exact_mod_cast ht
  refine ⟨(t : ℚ) / ((q : ℚ) ^ (p - 1)), ?_, ?_⟩
  · field_simp [hqpow_ne]; linear_combination hmul_sum + htq
  · set r : ℚ := (t : ℚ) / ((q : ℚ) ^ (p - 1)) with hr_def
    have hr_mul : (r.num : ℚ) * (q : ℚ) ^ (p - 1) = (t : ℚ) * (r.den : ℚ) := by
      have hr_eq : (r.num : ℚ) / (r.den : ℚ) = r := r.num_div_den
      have hd_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
      have := congrArg (fun x => x * (r.den : ℚ) * (q : ℚ) ^ (p - 1)) hr_eq
      rw [hr_def] at this
      field_simp [hd_ne, hqpow_ne] at this; linarith
    have hr_int : r.num * q ^ (p - 1) = t * (r.den : ℤ) := by exact_mod_cast hr_mul
    have hdvd_nat : r.den ∣ r.num.natAbs * q.natAbs ^ (p - 1) := by
      have : r.den ∣ (r.num * q ^ (p - 1)).natAbs := by
        rw [hr_int, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_left _ _
      rwa [Int.natAbs_mul, Int.natAbs_pow] at this
    exact Nat.Coprime.coprime_dvd_left (r.reduced.symm.dvd_of_dvd_mul_left hdvd_nat)
      (hcop.pow_left (p - 1))

private structure BothSt where
  v0 : ℕ
  v1 : ℕ
  t0 : ℕ
  t1 : ℕ
  qk6 : ℕ
  qk50 : ℕ
  a6 : ℕ
  a50 : ℕ
deriving BEq

private def egcdLoop : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, _, old_t => old_t
  | fuel + 1, old_r, r, t, old_t =>
    if r == 0 then old_t
    else
      let q : ℤ := (old_r / r : ℕ)
      egcdLoop fuel r (old_r % r) (old_t - q * t) t

private def modInv (a m : ℕ) : ℕ :=
  let t := egcdLoop 40 m (a % m) 1 0
  ((t % (m : ℤ) + (m : ℤ)) % (m : ℤ)).toNat

private def bothRun (m qi6 qi50 : ℕ) : ℕ → ℕ → BothSt → Option BothSt
  | 0, _, s => some s
  | rem + 1, k, s =>
    let inv := modInv (k + 2) m
    if (k + 2) * inv % m == 1 then
      let c1 := (2 * k + 3) % m
      let k1 := (k + 1) % m
      let v2 := (((c1 * 4 * s.v1 + m - (k1 * 12 * s.v0) % m) % m) * inv) % m
      let t2 := (((c1 * s.t1 + m - (k1 * 5 * s.t0) % m) % m) * inv) % m
      let uk := (s.v0 * ((s.t0 * s.t0) % m)) % m
      let s2 : BothSt := {
        v0 := s.v1, v1 := v2, t0 := s.t1, t1 := t2,
        qk6 := (s.qk6 * qi6) % m, qk50 := (s.qk50 * qi50) % m,
        a6 := (s.a6 + uk * s.qk6) % m, a50 := (s.a50 + uk * s.qk50) % m
      }
      bothRun m qi6 qi50 rem (k + 1) s2
    else none

private def bothInv (m qi6 qi50 k : ℕ) (s : BothSt) : Prop :=
  (s.v0 : ℤ) ≡ T k 4 1 [ZMOD (m : ℤ)] ∧
  (s.v1 : ℤ) ≡ T (k + 1) 4 1 [ZMOD (m : ℤ)] ∧
  (s.t0 : ℤ) ≡ T k 1 (-1) [ZMOD (m : ℤ)] ∧
  (s.t1 : ℤ) ≡ T (k + 1) 1 (-1) [ZMOD (m : ℤ)] ∧
  (s.qk6 : ℤ) ≡ (qi6 : ℤ) ^ k [ZMOD (m : ℤ)] ∧
  (s.qk50 : ℤ) ≡ (qi50 : ℤ) ^ k [ZMOD (m : ℤ)] ∧
  (s.a6 : ℤ) ≡ ∑ j ∈ Finset.range k, U j * (qi6 : ℤ) ^ j [ZMOD (m : ℤ)] ∧
  (s.a50 : ℤ) ≡ ∑ j ∈ Finset.range k, U j * (qi50 : ℤ) ^ j [ZMOD (m : ℤ)]

private lemma bothRun_sound {m qi6 qi50 : ℕ} (hm : 1 < m) :
    ∀ (rem k : ℕ) (s s_out : BothSt),
      bothInv m qi6 qi50 k s →
      bothRun m qi6 qi50 rem k s = some s_out →
      bothInv m qi6 qi50 (k + rem) s_out
  | 0, k, s, s_out, hinv, hs => by
    simp only [bothRun, Option.some.injEq] at hs
    subst hs; simpa using hinv
  | rem + 1, k, s, s_out, hinv, hs => by
    simp only [bothRun] at hs
    split_ifs at hs with hok
    simp only [beq_iff_eq] at hok
    set inv := modInv (k + 2) m
    rcases hinv with ⟨hv0, hv1, ht0, ht1, hq6, hq50, ha6, ha50⟩
    have ha : (((2 * k + 3) % m : ℕ) : ℤ) ≡ (2 * (k : ℤ) + 3) [ZMOD (m : ℤ)] := by
      simpa [Nat.cast_add, Nat.cast_mul] using
        modEq_nat_of_eq_mod (m := m) (x := (2 * k + 3) % m) (y := 2 * k + 3) rfl
    have hb : (((k + 1) % m : ℕ) : ℤ) ≡ ((k : ℤ) + 1) [ZMOD (m : ℤ)] := by
      simpa [Nat.cast_add] using
        modEq_nat_of_eq_mod (m := m) (x := (k + 1) % m) (y := k + 1) rfl
    have hm0 : (m : ℤ) ≡ 0 [ZMOD (m : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have hv2 : (((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m) * inv) % m : ℕ) ≡
        T (k + 2) 4 1 [ZMOD (m : ℤ)] := by
      have hv_eq : ((k + 2 : ℕ) : ℤ) * T (k + 2) 4 1 =
          (2 * (k : ℤ) + 3) * 4 * T (k + 1) 4 1 - ((k : ℤ) + 1) * 12 * T k 4 1 := by
        push_cast; linear_combination T_rec3 4 1 k
      have hsub_le : ((k + 1) % m * 12 * s.v0) % m ≤ (2 * k + 3) % m * 4 * s.v1 + m :=
        le_trans (Nat.le_of_lt (Nat.mod_lt _ (by omega))) (Nat.le_add_left _ _)
      have hnum : ((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m : ℕ) : ℤ) ≡
          (2 * (k : ℤ) + 3) * 4 * T (k + 1) 4 1 - ((k : ℤ) + 1) * 12 * T k 4 1 [ZMOD (m : ℤ)] := by
        refine (modEq_nat_of_eq_mod rfl).trans ?_
        rw [Nat.cast_sub hsub_le]; push_cast
        have hc : ((((k + 1) % m * 12 * s.v0) % m : ℕ) : ℤ) ≡
            (((k + 1) % m : ℕ) : ℤ) * 12 * (s.v0 : ℤ) [ZMOD (m : ℤ)] := by
          simpa [Nat.cast_mul] using modEq_nat_of_eq_mod (m := m)
            (x := ((k + 1) % m * 12 * s.v0) % m) (y := (k + 1) % m * 12 * s.v0) rfl
        have hL := (ha.mul_right 4).mul hv1
        have hR := hc.trans ((hb.mul_right 12).mul hv0)
        simpa [add_zero] using (hL.add hm0).sub hR
      have hmul : (((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m) * inv) % m : ℕ) ≡
          ((2 * (k : ℤ) + 3) * 4 * T (k + 1) 4 1 - ((k : ℤ) + 1) * 12 * T k 4 1) * (inv : ℤ) [ZMOD (m : ℤ)] := by
        refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; exact hnum.mul_right _
      exact hmul.trans (inv_cancel_int hm hok (by rw [hv_eq])).symm
    have ht2 : (((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m) * inv) % m : ℕ) ≡
        T (k + 2) 1 (-1) [ZMOD (m : ℤ)] := by
      have ht_eq : ((k + 2 : ℕ) : ℤ) * T (k + 2) 1 (-1) =
          (2 * (k : ℤ) + 3) * T (k + 1) 1 (-1) - ((k : ℤ) + 1) * 5 * T k 1 (-1) := by
        push_cast; linear_combination T_rec3 1 (-1) k
      have hsub_le : ((k + 1) % m * 5 * s.t0) % m ≤ (2 * k + 3) % m * s.t1 + m :=
        le_trans (Nat.le_of_lt (Nat.mod_lt _ (by omega))) (Nat.le_add_left _ _)
      have hnum : ((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m : ℕ) : ℤ) ≡
          (2 * (k : ℤ) + 3) * T (k + 1) 1 (-1) - ((k : ℤ) + 1) * 5 * T k 1 (-1) [ZMOD (m : ℤ)] := by
        refine (modEq_nat_of_eq_mod rfl).trans ?_
        rw [Nat.cast_sub hsub_le]; push_cast
        have hc : ((((k + 1) % m * 5 * s.t0) % m : ℕ) : ℤ) ≡
            (((k + 1) % m : ℕ) : ℤ) * 5 * (s.t0 : ℤ) [ZMOD (m : ℤ)] := by
          simpa [Nat.cast_mul] using modEq_nat_of_eq_mod (m := m)
            (x := ((k + 1) % m * 5 * s.t0) % m) (y := (k + 1) % m * 5 * s.t0) rfl
        have hL := ha.mul ht1
        have hR := hc.trans ((hb.mul_right 5).mul ht0)
        simpa [add_zero] using (hL.add hm0).sub hR
      have hmul : (((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m) * inv) % m : ℕ) ≡
          ((2 * (k : ℤ) + 3) * T (k + 1) 1 (-1) - ((k : ℤ) + 1) * 5 * T k 1 (-1)) * (inv : ℤ) [ZMOD (m : ℤ)] := by
        refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; exact hnum.mul_right _
      exact hmul.trans (inv_cancel_int hm hok (by rw [ht_eq])).symm
    have huk : ((s.v0 * ((s.t0 * s.t0) % m) % m : ℕ) : ℤ) ≡ U k [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_
      have htt : (((s.t0 * s.t0) % m : ℕ) : ℤ) ≡ T k 1 (-1) ^ 2 [ZMOD (m : ℤ)] := by
        refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; simpa [sq] using ht0.mul ht0
      push_cast; simpa [U] using hv0.mul htt
    have hq6_2 : (((s.qk6 * qi6) % m : ℕ) : ℤ) ≡ (qi6 : ℤ) ^ (k + 1) [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; rw [pow_succ]; exact hq6.mul_right _
    have hq50_2 : (((s.qk50 * qi50) % m : ℕ) : ℤ) ≡ (qi50 : ℤ) ^ (k + 1) [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; rw [pow_succ]; exact hq50.mul_right _
    have ha6_2 : (((s.a6 + (s.v0 * ((s.t0 * s.t0) % m) % m) * s.qk6) % m : ℕ) : ℤ) ≡
        ∑ j ∈ Finset.range (k + 1), U j * (qi6 : ℤ) ^ j [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
      rw [Finset.sum_range_succ]; exact ha6.add (huk.mul hq6)
    have ha50_2 : (((s.a50 + (s.v0 * ((s.t0 * s.t0) % m) % m) * s.qk50) % m : ℕ) : ℤ) ≡
        ∑ j ∈ Finset.range (k + 1), U j * (qi50 : ℤ) ^ j [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
      rw [Finset.sum_range_succ]; exact ha50.add (huk.mul hq50)
    let s2 : BothSt := {
      v0 := s.v1,
      v1 := ((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m) * inv) % m,
      t0 := s.t1,
      t1 := ((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m) * inv) % m,
      qk6 := (s.qk6 * qi6) % m,
      qk50 := (s.qk50 * qi50) % m,
      a6 := (s.a6 + (s.v0 * ((s.t0 * s.t0) % m) % m) * s.qk6) % m,
      a50 := (s.a50 + (s.v0 * ((s.t0 * s.t0) % m) % m) * s.qk50) % m
    }
    have hinv2 : bothInv m qi6 qi50 (k + 1) s2 :=
      ⟨hv1, hv2, ht1, ht2, hq6_2, hq50_2, ha6_2, ha50_2⟩
    have ih := bothRun_sound hm rem (k + 1) s2 s_out hinv2 hs
    rwa [show k + (rem + 1) = k + 1 + rem by omega]

private lemma bothInv_init {m qi6 qi50 : ℕ} :
    bothInv m qi6 qi50 0 ⟨1, 4 % m, 1, 1 % m, 1, 1, 0, 0⟩ := by
  refine ⟨by simp [T_zero], ?_, by simp [T_zero], ?_, by simp, by simp, by simp, by simp⟩
  · rw [T_one]; exact modEq_nat_of_eq_mod rfl
  · rw [T_one]; exact modEq_nat_of_eq_mod rfl

private lemma congSq_of_sum_mod {p qi ans : ℕ} {q : ℤ}
    (_hp : p.Prime) (hcop : Nat.Coprime q.natAbs p) (hq0 : q ≠ 0)
    (hqi : q * (qi : ℤ) ≡ 1 [ZMOD ((p * p : ℕ) : ℤ)])
    (hsum : (ans : ℤ) ≡ ∑ j ∈ Finset.range p, U j * (qi : ℤ) ^ j [ZMOD ((p * p : ℕ) : ℤ)]) :
    CongSq (S0 (q : ℚ) p) (ans : ℚ) p := by
  apply congSq_of_num_modEq hcop hq0
  refine (hsum.mul_left (q ^ (p - 1))).trans ?_
  rw [Finset.mul_sum]
  refine Int.ModEq.sum fun k hk => ?_
  have hkp : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
  have hpow_eq : q ^ (p - 1) = q ^ (p - 1 - k) * q ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkp]
  calc q ^ (p - 1) * (U k * (qi : ℤ) ^ k)
      = U k * q ^ (p - 1 - k) * (q * (qi : ℤ)) ^ k := by rw [hpow_eq, mul_pow]; ring
    _ ≡ U k * q ^ (p - 1 - k) * 1 ^ k [ZMOD ((p * p : ℕ) : ℤ)] := (hqi.pow k).mul_left _
    _ = U k * q ^ (p - 1 - k) := by simp

private lemma finish_both {p qi6 qi50 : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (s : BothSt)
    (hs : bothInv (p * p) qi6 qi50 (p - 2) s)
    (hqi6 : (-6 : ℤ) * (qi6 : ℤ) ≡ 1 [ZMOD ((p * p : ℕ) : ℤ)])
    (hqi50 : (-50 : ℤ) * (qi50 : ℤ) ≡ 1 [ZMOD ((p * p : ℕ) : ℤ)])
    (hduality :
      let m := p * p
      let uk0 := (s.v0 * ((s.t0 * s.t0) % m)) % m
      let uk1 := (s.v1 * ((s.t1 * s.t1) % m)) % m
      let f6 := (s.a6 + uk0 * s.qk6 + uk1 * ((s.qk6 * qi6) % m)) % m
      let f50 := (s.a50 + uk0 * s.qk50 + uk1 * ((s.qk50 * qi50) % m)) % m
      (f6 : ℤ) ≡ (if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1) * (f50 : ℤ) [ZMOD ((p * p : ℕ) : ℤ)]) :
    CongSq (S0 (-6) p) ((jacobiSym 3 p : ℚ) * S0 (-50) p) p := by
  set m := p * p
  rcases hs with ⟨hv0, hv1, ht0, ht1, hq6, hq50, ha6, ha50⟩
  have huk0 : ((s.v0 * ((s.t0 * s.t0) % m) % m : ℕ) : ℤ) ≡ U (p - 2) [ZMOD (m : ℤ)] := by
    refine (modEq_nat_of_eq_mod rfl).trans ?_
    have htt : (((s.t0 * s.t0) % m : ℕ) : ℤ) ≡ T (p - 2) 1 (-1) ^ 2 [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; simpa [sq] using ht0.mul ht0
    push_cast; simpa [U] using hv0.mul htt
  have huk1 : ((s.v1 * ((s.t1 * s.t1) % m) % m : ℕ) : ℤ) ≡ U (p - 1) [ZMOD (m : ℤ)] := by
    have hidx : p - 2 + 1 = p - 1 := by omega
    rw [hidx] at hv1 ht1
    refine (modEq_nat_of_eq_mod rfl).trans ?_
    have htt : (((s.t1 * s.t1) % m : ℕ) : ℤ) ≡ T (p - 1) 1 (-1) ^ 2 [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; simpa [sq] using ht1.mul ht1
    push_cast
    simpa [U] using hv1.mul htt
  set uk0 := (s.v0 * ((s.t0 * s.t0) % m)) % m
  set uk1 := (s.v1 * ((s.t1 * s.t1) % m)) % m
  set f6 := (s.a6 + uk0 * s.qk6 + uk1 * ((s.qk6 * qi6) % m)) % m
  set f50 := (s.a50 + uk0 * s.qk50 + uk1 * ((s.qk50 * qi50) % m)) % m
  have hf6 : (f6 : ℤ) ≡ ∑ j ∈ Finset.range p, U j * (qi6 : ℤ) ^ j [ZMOD (m : ℤ)] := by
    have hq6_1 : (((s.qk6 * qi6) % m : ℕ) : ℤ) ≡ (qi6 : ℤ) ^ (p - 1) [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
      rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]; exact hq6.mul_right _
    have hrhs : ∑ j ∈ Finset.range p, U j * (qi6 : ℤ) ^ j =
        (∑ j ∈ Finset.range (p - 2), U j * (qi6 : ℤ) ^ j) +
        U (p - 2) * (qi6 : ℤ) ^ (p - 2) + U (p - 1) * (qi6 : ℤ) ^ (p - 1) := by
      rw [show p = (p - 2) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      simp [show p - 2 + 1 = p - 1 by omega]
    rw [hrhs]
    refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
    exact (ha6.add (huk0.mul hq6)).add (huk1.mul hq6_1)
  have hf50 : (f50 : ℤ) ≡ ∑ j ∈ Finset.range p, U j * (qi50 : ℤ) ^ j [ZMOD (m : ℤ)] := by
    have hq50_1 : (((s.qk50 * qi50) % m : ℕ) : ℤ) ≡ (qi50 : ℤ) ^ (p - 1) [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
      rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]; exact hq50.mul_right _
    have hrhs : ∑ j ∈ Finset.range p, U j * (qi50 : ℤ) ^ j =
        (∑ j ∈ Finset.range (p - 2), U j * (qi50 : ℤ) ^ j) +
        U (p - 2) * (qi50 : ℤ) ^ (p - 2) + U (p - 1) * (qi50 : ℤ) ^ (p - 1) := by
      rw [show p = (p - 2) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      simp [show p - 2 + 1 = p - 1 by omega]
    rw [hrhs]
    refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
    exact (ha50.add (huk0.mul hq50)).add (huk1.mul hq50_1)
  have hcop6 : Nat.Coprime (-6 : ℤ).natAbs p := by
    show Nat.Coprime 6 p; rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    rw [show 6 = 2 * 3 by norm_num] at hd
    rcases hp.dvd_mul.mp hd with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := Nat.le_of_dvd (by norm_num) h3; omega
  have hcop50 : Nat.Coprime (-50 : ℤ).natAbs p := by
    show Nat.Coprime 50 p; rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    rw [show 50 = 2 * 5 * 5 by norm_num] at hd
    rcases hp.dvd_mul.mp hd with h25 | h5
    · rcases hp.dvd_mul.mp h25 with h2 | h5
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  have hc6 : CongSq (S0 (-6) p) (f6 : ℚ) p := congSq_of_sum_mod hp hcop6 (by norm_num) hqi6 hf6
  have hc50 : CongSq (S0 (-50) p) (f50 : ℚ) p := congSq_of_sum_mod hp hcop50 (by norm_num) hqi50 hf50
  have hjac : jacobiSym 3 p = if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1 := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have h3 : p % 3 ≠ 0 := by
      intro h; have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
    have hlt12 : p % 12 < 12 := Nat.mod_lt p (by norm_num)
    by_cases h4 : p % 4 = 1
    · rw [recip_one h4, jacobiSym.mod_left p 3, ← Int.natCast_emod]
      have hm3 : p % 3 = p % 12 % 3 := by omega
      rw [hm3]
      interval_cases h12 : p % 12 <;> first | omega | norm_num
    · have h43 : p % 4 = 3 := by omega
      rw [recip_three h43, jacobiSym.mod_left p 3, ← Int.natCast_emod]
      have hm3 : p % 3 = p % 12 % 3 := by omega
      rw [hm3]
      interval_cases h12 : p % 12 <;> first | omega | norm_num
  have hduality_sq : (f6 : ℤ) ≡ jacobiSym 3 p * (f50 : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    rw [hjac, sq, ← Nat.cast_mul]
    exact hduality
  have hmid : CongSq (f6 : ℚ) ((jacobiSym 3 p : ℚ) * (f50 : ℚ)) p :=
    congSq_of_modEq (by push_cast; rfl) hduality_sq
  have hmul50 := congSq_mul (jacobiSym 3 p) hc50
  exact congSq_trans hc6 (congSq_trans hmid (congSq_symm hmul50))

private def checkDuality (p : ℕ) : Bool :=
  let m := p * p
  let qi6 := modInv (m - 6 % m) m
  let qi50 := modInv (m - 50 % m) m
  if ((-6 : ℤ) * (qi6 : ℤ)) % (m : ℤ) == 1 && ((-50 : ℤ) * (qi50 : ℤ)) % (m : ℤ) == 1 then
    match bothRun m qi6 qi50 (p - 2) 0 ⟨1, 4 % m, 1, 1 % m, 1, 1, 0, 0⟩ with
    | none => false
    | some s =>
      let uk0 := (s.v0 * ((s.t0 * s.t0) % m)) % m
      let uk1 := (s.v1 * ((s.t1 * s.t1) % m)) % m
      let f6 := (s.a6 + uk0 * s.qk6 + uk1 * ((s.qk6 * qi6) % m)) % m
      let f50 := (s.a50 + uk0 * s.qk50 + uk1 * ((s.qk50 * qi50) % m)) % m
      let j3 : ℤ := if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1
      ((f6 : ℤ) - j3 * (f50 : ℤ)) % (m : ℤ) == 0
  else false

private lemma checkDuality_sound {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (h : checkDuality p = true) :
    CongSq (S0 (-6) p) ((jacobiSym 3 p : ℚ) * S0 (-50) p) p := by
  unfold checkDuality at h
  dsimp only at h
  set m := p * p
  set qi6 := modInv (m - 6 % m) m
  set qi50 := modInv (m - 50 % m) m
  have hm1 : 1 < m := by dsimp only [m]; nlinarith
  by_cases hinv : ((-6 : ℤ) * (qi6 : ℤ)) % (m : ℤ) == 1 && ((-50 : ℤ) * (qi50 : ℤ)) % (m : ℤ) == 1
  · rw [if_pos hinv] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hinv
    cases hrun : bothRun m qi6 qi50 (p - 2) 0 ⟨1, 4 % m, 1, 1 % m, 1, 1, 0, 0⟩ with
    | none => simp [hrun] at h
    | some s =>
      rw [hrun] at h
      dsimp only at h
      simp only [beq_iff_eq] at h
      have hs : bothInv m qi6 qi50 (p - 2) s := by
        simpa using bothRun_sound hm1 (p - 2) 0 _ s bothInv_init hrun
      have hqi6 : (-6 : ℤ) * (qi6 : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
        show ((-6 : ℤ) * (qi6 : ℤ)) % (m : ℤ) = (1 : ℤ) % (m : ℤ)
        rw [hinv.1, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hm1)]
      have hqi50 : (-50 : ℤ) * (qi50 : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
        show ((-50 : ℤ) * (qi50 : ℤ)) % (m : ℤ) = (1 : ℤ) % (m : ℤ)
        rw [hinv.2, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hm1)]
      have hdual :
          let uk0 := (s.v0 * ((s.t0 * s.t0) % m)) % m
          let uk1 := (s.v1 * ((s.t1 * s.t1) % m)) % m
          let f6 := (s.a6 + uk0 * s.qk6 + uk1 * ((s.qk6 * qi6) % m)) % m
          let f50 := (s.a50 + uk0 * s.qk50 + uk1 * ((s.qk50 * qi50) % m)) % m
          (f6 : ℤ) ≡ (if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1) * (f50 : ℤ) [ZMOD (m : ℤ)] := by
        dsimp only
        have hd : (m : ℤ) ∣ _ := Int.dvd_of_emod_eq_zero h
        exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hd.neg_right)
      exact finish_both hp hp5 s hs hqi6 hqi50 hdual
  · rw [if_neg hinv] at h
    cases h

private def primes1 : List ℕ :=
  [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]

private def primes2 : List ℕ :=
  [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491]

private def primes3 : List ℕ :=
  [499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

private lemma check_primes1 : primes1.all checkDuality = true := by decide +kernel
private lemma check_primes2 : primes2.all checkDuality = true := by decide +kernel
private lemma check_primes3 : primes3.all checkDuality = true := by decide +kernel

private lemma mem_primes_all (p : ℕ) (hlo : 300 < p) (hhi : p ≤ 600) (hp : p.Prime) :
    p ∈ primes1 ++ primes2 ++ primes3 := by
  have hall : ∀ n < 601, (300 < n ∧ n.Prime) → n ∈ primes1 ++ primes2 ++ primes3 := by decide +kernel
  exact hall p (by omega) ⟨hlo, hp⟩

theorem solve_H1 : OMA.R_oeis_a329073_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro p hlo hhi hp hp5
  have hmem := mem_primes_all p hlo hhi hp
  have hchk : checkDuality p = true := by
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact List.all_eq_true.mp check_primes1 p h1
    · exact List.all_eq_true.mp check_primes2 p h2
    · exact List.all_eq_true.mp check_primes3 p h3
  exact checkDuality_sound hp hp5 hchk

end OMA.Proof_A329073_H3_600

theorem OMA.solution : OMA.R_oeis_a329073_R1_H4_R1_H3_R1_H2_R1.H1 :=
  OMA.Proof_A329073_H3_600.solve_H1
