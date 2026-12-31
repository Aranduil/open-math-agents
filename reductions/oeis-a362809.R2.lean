import OMAStatements.S_oeis_a362809

/-! Prime-power completion for Hoft’s first-component width conjecture. -/
namespace OMA.R_oeis_a362809_R2


/-- The allowable interval and the exact exponent equation for a prime-power completion.
The product form avoids division, including when the integer deficiency is negative. -/
theorem prime_power_window {a q e : ℕ} (ha : 0 < a) (hq : q.Prime)
    (he : e ≠ 0) (hc : Nat.Coprime a q)
    (h : 2 * ArithmeticFunction.sigma 1 (a*q^e) = 3 * (a*q^e+1)) :
    let s : ℤ := ArithmeticFunction.sigma 1 a
    let d : ℤ := 3*(a:ℤ) - 2*s
    0 < d ∧ 2*s-3 ≤ d*q ∧ d*q < 3*a ∧
      (q:ℤ)^e * (3*a - d*q) = 3*q+2*s-3 := by
  dsimp only
  let s : ℤ := ArithmeticFunction.sigma 1 a
  let z : ℤ := q
  let b : ℤ := a
  let d := 3*b-2*s
  change 0 < d ∧ 2*s-3 ≤ d*z ∧ d*z < 3*b ∧ z^e*(3*b-d*z) = 3*z+2*s-3
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e),
    ArithmeticFunction.sigma_one_apply_prime_pow hq] at h
  have hcast : 2*s*(∑ i ∈ Finset.range (e+1), z^i) = 3*(b*z^e+1) := by
    dsimp [s,z,b]
    exact_mod_cast (show 2 * ArithmeticFunction.sigma 1 a * _ = _ by simpa [Nat.mul_assoc] using h)
  have geom := geom_sum_mul z (e+1)
  rw [pow_succ] at geom
  have identity : z^e*(3*b-d*z) = 3*z+2*s-3 := by
    dsimp [d]
    linear_combination (z-1)*hcast - 2*s*geom
  have hz : 1 < z := by dsimp [z]; exact_mod_cast hq.one_lt
  have hb : 0 < b := by dsimp [b]; exact_mod_cast ha
  have hs : 0 ≤ s := Int.natCast_nonneg _
  have hpower : z ≤ z^e := le_self_pow₀ hz.le he
  have hpos : 0 < 3*b-d*z := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ z^e by omega) hn
    omega
  have hlo : 2*s-3 ≤ d*z := by
    by_contra! hn
    have hsign := mul_pos (sub_pos.mpr hz) (sub_pos.mpr hn)
    have bound := mul_le_mul_of_nonneg_right hpower hpos.le
    dsimp [d] at *
    nlinarith only [hsign,bound,identity]
  refine ⟨?_,hlo,by omega,identity⟩
  by_contra! hn
  have hz0 : 0 ≤ z := by omega
  have hdq := mul_nonpos_of_nonpos_of_nonneg hn hz0
  dsimp [d] at hn hlo hdq
  omega
/-- An odd cofactor determines both the missing odd prime and its exponent. -/
theorem decode_completion {a q e : ℕ} (ha : 1 < a) (hodd : Odd a)
    (hq : q.Prime) (hqo : Odd q) (he : e ≠ 0) (hc : Nat.Coprime a q)
    (h : 2 * ArithmeticFunction.sigma 1 (a*q^e) = 3 * (a*q^e+1)) :
    let s : ℤ := ArithmeticFunction.sigma 1 a
    let d := 3*(a:ℤ)-2*s
    let Q := 2*((2*s-3+d-1)/(2*d))+1
    let H := (3*Q+2*s-3)/(3*(a:ℤ)-d*Q)
    Q = (q:ℤ) ∧ H.toNat = q^e ∧ Nat.log Q.toNat H.toNat = e := by
  let s : ℤ := ArithmeticFunction.sigma 1 a
  let d := 3*(a:ℤ)-2*s
  obtain ⟨hd,hl,hu,eqn⟩ := prime_power_window (by omega : 0<a) hq he hc h
  change 0 < d at hd
  change 2*s-3 ≤ d*q at hl
  change d*q < 3*(a:ℤ) at hu
  change (q:ℤ)^e*(3*(a:ℤ)-d*q) = 3*(q:ℤ)+2*s-3 at eqn
  have cutoff : d*((q:ℤ)-2) < 2*s-3 := by
    by_cases hd3 : 3 ≤ d
    · dsimp [d] at *
      linarith
    · have oddA : Odd (a:ℤ) := by exact_mod_cast hodd
      obtain ⟨u,hu'⟩ := oddA
      have hd1 : d = 1 := by dsimp [d] at *; omega
      have hpos : 0 < 2*s-3 := by dsimp [d] at hd1; omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
      have hv : (q:ℤ) ∣ 2*s-3 := by
        refine ⟨(q:ℤ)^k*(3*(a:ℤ)-d*q)-3, ?_⟩
        rw [pow_succ] at eqn
        linear_combination -eqn
      have bound := Int.le_of_dvd hpos hv
      rw [hd1]
      linarith
  obtain ⟨u,hu'⟩ : Odd (q:ℤ) := by exact_mod_cast hqo
  have hd2 : 0 < 2*d := by omega
  have uq : (2*s-3+d-1)/(2*d) = u := by
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      apply (Int.ediv_lt_iff_lt_mul hd2).mpr
      rw [hu'] at hl
      linarith
    · apply (Int.le_ediv_iff_mul_le hd2).mpr
      rw [hu'] at cutoff
      have hstep : d*((2*u+1)-2)+1 ≤ 2*s-3 := by omega
      linarith only [hstep]
  let Q := 2*((2*s-3+d-1)/(2*d))+1
  have hQ : Q = (q:ℤ) := by dsimp [Q]; rw [uq]; omega
  change Q = (q:ℤ) ∧ ((3*Q+2*s-3)/(3*(a:ℤ)-d*Q)).toNat = q^e ∧
    Nat.log Q.toNat ((3*Q+2*s-3)/(3*(a:ℤ)-d*Q)).toNat = e
  rw [hQ]
  have hdiv : (3*(q:ℤ)+2*s-3)/(3*(a:ℤ)-d*q) = (q:ℤ)^e := by
    rw [← eqn, Int.mul_ediv_cancel _ (by omega)]
  rw [hdiv]
  have hcst : ((q:ℤ)^e).toNat = q^e := by rw [← Int.natCast_pow]; rfl
  simp only [hcst, Int.toNat_natCast, Nat.log_pow hq.one_lt, and_self]

open OMA.S_oeis_a362809

/-- Geometric transfer of Air-crypto and jh005479-sudo (desk notes 829441 and 864073). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 3*(firstPart n).ncard = ArithmeticFunction.sigma 1 n →
    (∃ k ∈ Finset.Icc 1 (rowLen n), (∀ j ∈ Finset.Icc 1 k, A249223 n j ≠ 0) ∧
      1 < A249223 n k) →
    ∃ v : ℕ, Nat.Coprime 2310 v ∧ 2*ArithmeticFunction.sigma 1 v = 3*(v+1)

/-- Each proper rough cofactor yields a single candidate prime and a single
candidate exponent by integer division and logarithm. -/
def H2 : Prop := ∀ a : ℕ, 1 < a → Nat.Coprime 2310 a →
    let s : ℤ := ArithmeticFunction.sigma 1 a
    let d := 3*(a:ℤ)-2*s
    let Q := 2*((2*s-3+d-1)/(2*d))+1
    let h := ((3*Q+2*s-3)/(3*(a:ℤ)-d*Q)).toNat
    let q := Q.toNat
    let e := Nat.log q h
    0 < d → 11 < q → q.Prime → Nat.Coprime a q → 0 < e → q^e = h →
      2*ArithmeticFunction.sigma 1 (a*h) ≠ 3*(a*h+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362809.main := by
  intro geo arith n hn harea k hk hbefore
  by_contra! hwide
  obtain ⟨v, hv, eqn⟩ := geo n hn harea ⟨k,hk,hbefore,hwide⟩
  have hv1 : 1 < v := by
    by_contra! h
    interval_cases v <;> norm_num at *
  let q := v.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqv : q ∣ v := v.minFac_dvd
  have hcq := hv.of_dvd_right hqv
  have hbig : 11 < q := by
    by_contra! hh
    interval_cases q <;> contradiction
  obtain ⟨e,a,hnot,veq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : v ≠ 0) q hq.ne_one
  have he : e ≠ 0 := by rintro rfl; simp at veq; exact hnot (veq ▸ hqv)
  have hc : a.Coprime q := (hq.coprime_iff_not_dvd.mpr hnot).symm
  have eqn' : 2*ArithmeticFunction.sigma 1 (a*q^e) = 3*(a*q^e+1) := by
    simpa only [veq, Nat.mul_comm a] using eqn
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun hz => hnot (hz ▸ dvd_zero q))
  have ha : 1 < a := by
    by_contra! ht
    have ha1 : a = 1 := by omega
    obtain ⟨_,_,bound,_⟩ := prime_power_window ha0 hq he hc eqn'
    simp [ha1] at bound
    omega
  have hca := hv.of_dvd_right (show a ∣ v by rw [veq]; exact dvd_mul_left _ _)
  have odd_of_rough (x : ℕ) (hx : Nat.Coprime 2310 x) : Odd x := by
    have h2 := hx.of_dvd_left (by decide : 2 ∣ 2310)
    exact Nat.odd_iff.mpr (by have := Nat.prime_two.coprime_iff_not_dvd.mp h2; omega)
  obtain ⟨hQ,hH,hE⟩ := decode_completion ha (odd_of_rough _ hca) hq (odd_of_rough _ hcq) he hc eqn'
  have test := arith a ha hca
  dsimp only at test
  rw [hQ] at test hH hE
  simp only [Int.toNat_natCast] at test hE
  rw [hH] at test hE
  rw [hE] at test
  exact test (prime_power_window ha0 hq he hc eqn').1 hbig hq hc (by omega) rfl eqn'

end OMA.R_oeis_a362809_R2
