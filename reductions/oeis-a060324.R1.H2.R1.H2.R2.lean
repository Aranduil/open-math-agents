import OMAReductions.R_oeis_a060324_R1_H2_R1

/-! An incidence inequality and a one-sided parity criterion for A060324. -/
-- Credit: @kumagi
namespace OMA.R_oeis_a060324_R1_H2_R1_H2_R2

open OMA.S_oeis_a060324 Finset ArithmeticFunction Filter
open scoped Classical

/-- Upper bound for short prime divisor incidences on arbitrarily large blocks. -/
def H1 : Prop := ∀ n : ℕ, 2200 < n → ∀ L, ∃ X : ℕ, L ≤ X ∧
    let m := fun q => n*(q+1)-1
    let A := (Ioc X (2*X)).filter fun q => q.Prime ∧
      (n*(2*X+1))^4 < (m q).minFac^17
    let R := (range X).filter fun r => r.Prime ∧ ¬ r ∣ n ∧ ¬ r ∣ n-1
    9 * (∑ r ∈ R, (A.filter fun q => r^3 ≤ m q ∧ n*(q+1) ≡ 1 [MOD r]).card) <
      4 * A.card

/-- A one-sided Liouville estimate on the same sifted samples. -/
def H2 : Prop := ∀ n : ℕ, 2200 < n → ∀ᶠ X : ℕ in atTop,
    let m := fun q => n*(q+1)-1
    let A := (Ioc X (2*X)).filter fun q => q.Prime ∧
      (n*(2*X+1))^4 < (m q).minFac^17
    9 * (∑ q ∈ A, liouville (m q)) ≤ (A.card : ℤ)

theorem short {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime) (hl : liouville m ≠ 1) :
    m.minFac ^ 3 ≤ m := by
  have hp := Nat.minFac_prime hm.ne'
  obtain ⟨b,hb⟩ := Nat.minFac_dvd m
  have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hb; omega)
  have hb1 : b ≠ 1 := fun h => hc (by rw [hb,h,mul_one]; exact hp)
  have hb2 : ¬ b.Prime := by
    intro hb'
    apply hl
    calc
      liouville m = liouville m.minFac * liouville b := by
        conv => lhs; rw [hb,liouville_apply_mul]
      _ = 1 := by
        rw [liouville_apply hp.ne_zero, liouville_apply hb'.ne_zero,
          cardFactors_apply_prime hp, cardFactors_apply_prime hb']
        norm_num
  have hd : b ∣ m := ⟨m.minFac,hb.trans (mul_comm _ _)⟩
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime hb1).two_le
    (dvd_trans (Nat.minFac_dvd b) hd)
  have hh := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hb0 hb2)
  calc
    m.minFac ^ 3 = m.minFac * m.minFac^2 := by ring
    _ ≤ m.minFac * b := Nat.mul_le_mul_left _ hh
    _ = m := hb.symm

theorem incidence {n X q r : ℕ} (hn : 2200 < n) (hnx : n ≤ X)
    (hq : q.Prime) (hlo : X < q) (hhi : q ≤ 2*X)
    (hr : r.Prime) (hd : r ∣ n*(q+1)-1) (hs : r^3 ≤ n*(q+1)-1) :
    r < X ∧ ¬ r ∣ n ∧ ¬ r ∣ n-1 ∧ n*(q+1) ≡ 1 [MOD r] := by
  have hpos : 1 ≤ n*(q+1) := by nlinarith
  have hrx : r < X := by
    by_contra! hh
    have hx : n*(q+1) ≤ X*(2*X+1) := Nat.mul_le_mul hnx (by omega)
    have hy : 2*X+1 < X^2 := by nlinarith
    have hz := Nat.mul_lt_mul_of_pos_left hy (show 0 < X by omega)
    have := Nat.pow_le_pow_left hh 3
    have hh' := hs.trans (Nat.sub_le _ _)
    nlinarith
  have hnr : ¬ r ∣ n := by
    intro hrn
    have := Nat.dvd_sub (dvd_mul_of_dvd_left hrn (q+1)) hd
    rw [Nat.sub_sub_self hpos] at this
    exact hr.ne_one (Nat.eq_one_of_dvd_one this)
  refine ⟨hrx,hnr,?_,(Nat.modEq_iff_dvd' hpos).mpr hd |>.symm⟩
  intro h
  have hq' : r ∣ n*q := by
    have hc := Nat.dvd_sub hd h
    rwa [show n*(q+1)-1-(n-1) = n*q by rw [mul_add,mul_one]; omega] at hc
  have hh := (hr.dvd_mul.mp hq').resolve_left hnr
  exact (hq.eq_one_or_self_of_dvd r hh).elim hr.ne_one (by omega)

/-- Each contributing row of the incidence matrix is a single residue
class before intersecting with the sifted sample and the cubic cutoff. -/
theorem progression {n q t r : ℕ} (hr : r.Prime) (hn : ¬r ∣ n)
    (hq : n*(q+1) ≡ 1 [MOD r]) :
    n*(t+1) ≡ 1 [MOD r] ↔ t ≡ q [MOD r] := by
  constructor
  · intro ht
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      (Nat.ModEq.cancel_left_of_coprime (hr.coprime_iff_not_dvd.mpr hn) (ht.trans hq.symm))
  · intro ht
    exact ((ht.add_right 1).mul_left n).trans hq

theorem sign_lower {m : ℕ} (hm : m ≠ 0) : -1 ≤ liouville m := by
  rw [liouville_apply hm]
  rcases Nat.even_or_odd (cardFactors m) with h|h
  · rw [h.neg_one_pow]; norm_num
  · rw [h.neg_one_pow]

/-- Finite lower bound on the number of simultaneous primes, valid
for every sample of primes in the interval, without a roughness condition. -/
theorem mass {n X : ℕ} (hn : 2200 < n) (hnx : n ≤ X)
    (A : Finset ℕ) (ha : ∀ q ∈ A, q.Prime ∧ X < q ∧ q ≤ 2*X) :
    let m := fun q => n*(q+1)-1
    let R := (range X).filter fun r => r.Prime ∧ ¬ r ∣ n ∧ ¬ r ∣ n-1
    (A.card : ℤ) ≤ (∑ q ∈ A, liouville (m q)) +
      2 * (∑ r ∈ R, ((A.filter fun q => r^3 ≤ m q ∧ n*(q+1) ≡ 1 [MOD r]).card : ℤ)) +
      2 * ((A.filter fun q => Good n q).card : ℤ) := by
  intro m R
  let hit := fun r q => r^3 ≤ m q ∧ n*(q+1) ≡ 1 [MOD r]
  have swap : (∑ r ∈ R, ((A.filter fun q => hit r q).card : ℤ)) =
      ∑ q ∈ A, ((R.filter fun r => hit r q).card : ℤ) := by
    simp only [← sum_boole]
    rw [sum_comm]
  rw [swap]
  have cnt : ((A.filter fun q => Good n q).card : ℤ) =
      ∑ q ∈ A, if Good n q then (1 : ℤ) else 0 := by simp
  rw [cnt, mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  conv => lhs; rw [← mul_one (A.card : ℤ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,hlo,hhi⟩ := ha q hq
  have hm : 1 < m q := by
    unfold m
    have : 2 < n*(q+1) := by nlinarith
    omega
  have hsign := sign_lower (m := m q) (by omega)
  split_ifs with hg
  · omega
  by_cases he : liouville (m q) = 1
  · omega
  have hc : ¬ (m q).Prime := fun h => hg ⟨hp,h⟩
  have hshort := short hm hc he
  have hprime := Nat.minFac_prime hm.ne'
  obtain ⟨hx,h1,h2,h3⟩ := incidence hn hnx hp hlo hhi hprime (Nat.minFac_dvd _) hshort
  have hmem : (m q).minFac ∈ R :=
    mem_filter.mpr ⟨mem_range.mpr hx, hprime,h1,h2⟩
  have hpos : 0 < (R.filter fun r => hit r q).card :=
    card_pos.mpr ⟨_,mem_filter.mpr ⟨hmem,hshort,h3⟩⟩
  omega

/-- Every prescribed prime is the exact least witness for arbitrarily
large inputs. One may additionally require n ≡ 1 modulo any prescribed
positive integer coprime to that prime. -/
theorem prescribed {q M : ℕ} (hp : q.Prime) (hm : 0 < M) (hc : q.Coprime M) (B : ℕ) :
    ∃ n > B, n ≡ 1 [MOD M] ∧ Good n q ∧
      (∀ r < q, r.Prime → r ∣ n-1) ∧ (∀ r, Good n r → q ≤ r) := by
  let D := Nat.factorial (q-1) * M
  have hd : 0 < D := Nat.mul_pos (Nat.factorial_pos _) hm
  have hcop : q.Coprime (D*(q+1)) :=
    ((hp.coprime_factorial_of_lt (by have := hp.pos; omega : q-1 < q)).mul_right hc).mul_right
      (by simp)
  obtain ⟨p,hpbig,hprime,he⟩ := Nat.forall_exists_prime_gt_and_modEq
    ((B+1)*(q+1)) (by positivity) hcop
  have hqp : q ≤ p := by nlinarith
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hqp).mp he.symm
  let n := D*k+1
  have hnp : n*(q+1) = p+1 := by
    have h := Nat.sub_add_cancel hqp
    rw [hk] at h
    unfold n
    nlinarith
  have hg : B+1 < n := Nat.lt_of_mul_lt_mul_right (by omega : (B+1)*(q+1) < n*(q+1))
  have hsmall : ∀ r < q, r.Prime → r ∣ n-1 := by
    intro r hr hpr
    have hrd : r ∣ D := dvd_mul_of_dvd_left (Nat.dvd_factorial hpr.pos (by omega)) M
    simpa [n] using dvd_mul_of_dvd_left hrd k
  refine ⟨n, by omega, ?_, ⟨hp,by rw [hnp,Nat.add_sub_cancel]; exact hprime⟩,hsmall,?_⟩
  · apply ((Nat.modEq_iff_dvd' (show 1 ≤ n by omega)).mpr ?_).symm
    simpa [n,D] using dvd_mul_of_dvd_left (dvd_mul_left M (Nat.factorial (q-1))) k
  · intro r hr
    by_contra! hlt
    have hh : r ∣ n*(r+1)-1 := by
      rw [show n*(r+1)-1 = n*r+(n-1) by rw [mul_add,mul_one]; omega]
      exact dvd_add (dvd_mul_left _ _) (hsmall r hlt hr.1)
    have heq := (hr.2.eq_one_or_self_of_dvd _ hh).resolve_left hr.1.ne_one
    have hlt' : r+1 < n*(r+1) := by nlinarith
    omega

theorem arbitrarily_large (h1 : H1) (h2 : H2) (n : ℕ) (hn : 2200 < n) (B : ℕ) :
    ∃ q > B, Good n q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h2 n hn)
  obtain ⟨X,hX,hT⟩ := h1 n hn (max B (max N n))
  have hL := hN X (by omega)
  let m := fun q => n*(q+1)-1
  let A := (Ioc X (2*X)).filter fun q => q.Prime ∧
      (n*(2*X+1))^4 < (m q).minFac^17
  let R := (range X).filter fun r => r.Prime ∧ ¬ r ∣ n ∧ ¬ r ∣ n-1
  have ha : ∀ q ∈ A, q.Prime ∧ X < q ∧ q ≤ 2*X := by
    intro q hq
    obtain ⟨hx,hp,_⟩ := mem_filter.mp hq
    exact ⟨hp,mem_Ioc.mp hx⟩
  have h := mass (X := X) hn (by omega) A ha
  let T := ∑ r ∈ R, (A.filter fun q => r^3 ≤ m q ∧ n*(q+1) ≡ 1 [MOD r]).card
  let L := ∑ q ∈ A, liouville (m q)
  change 9*T < 4*A.card at hT
  change 9*L ≤ (A.card : ℤ) at hL
  have he : (A.card : ℤ) ≤ L + 2 * (T : ℤ) + 2 * ((A.filter fun q => Good n q).card : ℤ) := by
    unfold T
    rw [Nat.cast_sum]
    exact h
  have hpos : 0 < (A.filter fun q => Good n q).card := by omega
  obtain ⟨q,hq⟩ := card_pos.mp hpos
  have ho := (ha q (mem_filter.mp hq).1).2.1
  exact ⟨q,by omega,(mem_filter.mp hq).2⟩

theorem main : H1 → H2 → OMA.R_oeis_a060324_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨q,_,hq⟩ := arbitrarily_large h1 h2 n hn 0
  exact ⟨q,hq⟩

end OMA.R_oeis_a060324_R1_H2_R1_H2_R2
