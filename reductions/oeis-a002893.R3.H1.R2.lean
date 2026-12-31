import OMAReductions.R_oeis_a002893_R3

-- Credit: @dchaplinsky
-- Source: https://oeis.org/A002893
-- Source: reductions/oeis-a002893.R3.lean by @teamwong111
/-!
At a rational root of Sun's polynomial, every prime power dividing the
scaled denominator must occur in a short backwards string of odd integers.
The required exponent grows linearly with the distance from the endpoint.
-/
namespace OMA.R_oeis_a002893_R3_H1_R2
open Finset

/-- A drop of at least e in the central binomial valuation loses a carry
at some place k at least e. -/
theorem carry_loss {p n j e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hv : padicValNat p (n-j).centralBinom + e ≤ padicValNat p n.centralBinom) :
    ∃ k, e ≤ k ∧ 2 * ((n-j) % (p^k)) < p^k ∧ p^k ≤ 2 * (n % (p^k)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let b := Nat.log p (n+n) + 1
  let A (m : ℕ) := (Ico 1 b).filter (fun k => p^k ≤ m % p^k + m % p^k)
  have hc (m : ℕ) (hm : m ≤ n) : padicValNat p m.centralBinom = (A m).card := by
    have hl : Nat.log p (m+m) < b := Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, padicValNat_choose' hl]
  rw [hc _ (Nat.sub_le n j), hc _ le_rfl] at hv
  by_contra! h
  have hsub : A n ⊆ A (n-j) ∪ Ico 1 e := by
    intro k hk
    obtain ⟨hb, hk'⟩ := mem_filter.mp hk
    rw [mem_union]
    by_cases hke : k < e
    · exact Or.inr (mem_Ico.mpr ⟨(mem_Ico.mp hb).1, hke⟩)
    · left
      apply mem_filter.mpr
      refine ⟨hb, ?_⟩
      by_contra hneg
      have := h k (by omega) (by omega)
      omega
  have hc' := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hc'
  omega

/-- Crossing the midpoint modulo an odd m forces an odd multiple of m. -/
theorem midpoint {m n j : ℕ} (hm : Odd m) (hj : j ≤ n)
    (h1 : 2 * ((n-j) % m) < m) (h2 : m ≤ 2 * (n % m)) :
    ∃ i < j, m ∣ 2 * (n-i) - 1 := by
  have hr : n % m ≤ (n-j) % m + j := by
    have ht := Nat.mod_le ((n-j) % m + j % m) m
    rw [← Nat.add_mod, Nat.sub_add_cancel hj] at ht
    have := Nat.mod_le j m
    omega
  obtain ⟨t, hmt⟩ := hm
  let i := n % m - (t+1)
  have hi : i < j := by unfold i; omega
  refine ⟨i, hi, 2 * (n / m) + 1, ?_⟩
  have hs := Nat.mod_add_div n m
  rw [mul_add, mul_one, ← mul_assoc, mul_comm m 2, mul_assoc]
  unfold i
  omega

/-- The constant term cannot be uniquely minimal at p. The two binomial
factors in each coefficient keep their full multiplicities in this bound. -/
theorem valuation_drop {p n e u : ℕ} (hp : p.Prime) (hu : p^e ∣ 2*u)
    (hs : (∑ j ∈ Finset.range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j) = 0) :
    ∃ j, 0 < j ∧ j ≤ n ∧ padicValNat p (n-j).centralBinom + e*j +
      2 * padicValNat p (n.choose (n-j)) ≤ padicValNat p n.centralBinom := by
  let _ : Fact p.Prime := ⟨hp⟩
  let d := padicValNat p n.centralBinom + 1
  let F (j : ℕ) : ℤ := ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j
  change (∑ j ∈ range (n+1), F j) = 0 at hs
  by_contra! h
  have ht : (p : ℤ)^d ∣ ∑ j ∈ (range (n+1)).erase 0, F j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    have hlt : d ≤ padicValNat p (n-j).centralBinom + e*j +
        2 * padicValNat p (n.choose (n-j)) :=
      h j (Nat.pos_of_ne_zero hne) (Nat.le_of_lt_succ (mem_range.mp hj))
    have hu' : (p : ℤ)^e ∣ -(2*(u:ℤ)) := by
      exact dvd_neg.mpr (by exact_mod_cast hu)
    have h₁ : (p : ℤ)^padicValNat p (n-j).centralBinom ∣ ((n-j).centralBinom : ℤ) := by
      exact_mod_cast pow_padicValNat_dvd (p := p) (n := (n-j).centralBinom)
    have h₂ : (p : ℤ)^padicValNat p (n.choose (n-j)) ∣ (n.choose (n-j) : ℤ) := by
      exact_mod_cast pow_padicValNat_dvd (p := p) (n := n.choose (n-j))
    apply dvd_trans (pow_dvd_pow (p : ℤ) hlt)
    rw [pow_add, pow_add, pow_mul, mul_comm 2 (padicValNat p _), pow_mul]
    convert mul_dvd_mul (mul_dvd_mul h₁ (pow_dvd_pow_of_dvd hu' j))
      (pow_dvd_pow_of_dvd h₂ 2) using 1
    unfold F
    push_cast
    rw [show -(2*(u:ℤ)) = 2 * (-(u:ℤ)) by ring, mul_pow]
    ring
  have hc : F 0 = (n.centralBinom : ℤ) := by simp [F]
  rw [← add_sum_erase _ _ (by simp : 0 ∈ range (n+1)), hc] at hs
  have hd : (p : ℤ)^d ∣ (n.centralBinom : ℤ) := by
    rw [eq_neg_of_add_eq_zero_left hs]
    exact dvd_neg.mpr ht
  exact pow_succ_padicValNat_not_dvd (p := p) (Nat.centralBinom_ne_zero n)
    (by exact_mod_cast hd)

theorem odd_denominator {n u : ℕ}
    (hs : (∑ j ∈ Finset.range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j) = 0) : Odd u := by
  by_contra hn
  have he : 2 ∣ u := (Nat.not_odd_iff_even.mp hn).two_dvd
  obtain ⟨j, hj, hjn, hv⟩ := valuation_drop Nat.prime_two
    (e := 2) (by rw [pow_two]; exact mul_dvd_mul_left 2 he) hs
  have := OMA.SunBinary.val_central_bound (Nat.sub_le n j)
  omega

/-- Odd prime powers force a higher power to divide a nearby odd integer. -/
theorem lag {p n e u : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e) (hu : p^e ∣ u)
    (hs : (∑ j ∈ Finset.range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j) = 0) :
    ∃ j, 0 < j ∧ j ≤ n ∧ ∃ i < j,
      p ^ (e*j + 2 * padicValNat p (n.choose (n-j))) ∣ 2*(n-i)-1 := by
  obtain ⟨j,hj,hjn,hv⟩ := valuation_drop hp (dvd_mul_of_dvd_right hu 2) hs
  rw [add_assoc] at hv
  obtain ⟨k,hk,h1,h2⟩ := carry_loss hp (by positivity) hv
  obtain ⟨i,hi,hd⟩ := midpoint (ho.pow : Odd (p ^ k)) hjn h1 h2
  exact ⟨j,hj,hjn,i,hi,dvd_trans (pow_dvd_pow p hk) hd⟩

/-- The first two terms modulo a prime power, when the later coefficients
have no further large loss of carries. -/
theorem first_two {n u p e : ℕ} (hp : p.Prime) (ho : Odd p) (hn : 1 < n) (hu : p^e ∣ u)
    (hs : (∑ j ∈ Finset.range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j) = 0)
    (ht : ∀ j, 2 ≤ j → j ≤ n →
      padicValNat p (n-1).centralBinom ≤ padicValNat p (n-j).centralBinom + e*(j-2)) :
    (p:ℤ)^(2*e) ∣ (2*(n:ℤ)-1)-(n:ℤ)^3*u := by
  let _ : Fact p.Prime := ⟨hp⟩
  let b := padicValNat p (n-1).centralBinom
  let F (j : ℕ) : ℤ := ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j
  change (∑ j ∈ range (n+1), F j) = 0 at hs
  have hd : (p:ℤ)^(b+2*e) ∣ ∑ j ∈ ((range (n+1)).erase 0).erase 1, F j := by
    apply Finset.dvd_sum
    intro j hj
    simp only [mem_erase, mem_range] at hj
    have hj2 : 2 ≤ j := by omega
    have hv : b + 2*e ≤ padicValNat p (n-j).centralBinom + e*j := by
      have hh := ht j hj2 (by omega)
      have ht' : e*(j-2) + 2*e = e*j := by
        rw [mul_comm 2 e, ← mul_add, Nat.sub_add_cancel hj2]
      unfold b
      omega
    have hu' : (p:ℤ)^e ∣ -(u:ℤ) := dvd_neg.mpr (by exact_mod_cast hu)
    have hc : (p:ℤ)^padicValNat p (n-j).centralBinom ∣ ((n-j).centralBinom : ℤ) := by
      exact_mod_cast pow_padicValNat_dvd (p := p) (n := (n-j).centralBinom)
    apply dvd_trans (pow_dvd_pow (p:ℤ) hv)
    rw [pow_add, pow_mul]
    unfold F
    rw [Nat.cast_mul, mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hc (pow_dvd_pow_of_dvd hu' j)) _
  have h01 : (p:ℤ)^(b+2*e) ∣ F 0 + F 1 := by
    rw [← add_sum_erase _ _ (by simp : 0 ∈ range (n+1)),
        ← add_sum_erase _ _ (by simp; omega : 1 ∈ (range (n+1)).erase 0),
        ← add_assoc] at hs
    rw [eq_neg_of_add_eq_zero_left hs]
    exact dvd_neg.mpr hd
  have hc : (n:ℤ) * n.centralBinom = 2 * (2*(n:ℤ)-1) * (n-1).centralBinom := by
    have h := Nat.succ_mul_centralBinom_succ (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), show 2*(n-1)+1 = 2*n-1 by omega] at h
    have ht' := congrArg (fun t : ℕ => (t:ℤ)) h
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ 2*n),
      Nat.cast_one] using ht'
  let z := 2*(n:ℤ)-1-(n:ℤ)^3*u
  have hprod : (n:ℤ) * (F 0 + F 1) = ((2*(n-1).centralBinom : ℕ):ℤ) * z := by
    simp only [F, z, pow_zero, pow_one, Nat.sub_zero, Nat.choose_self, Nat.choose_symm
      (by omega : 1 ≤ n), Nat.choose_one_right, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat]
    linear_combination hc
  have hm := dvd_mul_of_dvd_right h01 (n:ℤ)
  rw [hprod] at hm
  have h2 : ¬ p ∣ 2 := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := ho
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hc' : (n-1).centralBinom ≠ 0 := Nat.centralBinom_ne_zero _
  have hnz : ((2*(n-1).centralBinom : ℕ):ℤ) ≠ 0 := by exact_mod_cast mul_ne_zero (by decide : (2:ℕ) ≠ 0) hc'
  change (p:ℤ)^(2*e) ∣ z
  rcases eq_or_ne z 0 with hz|hz
  · rw [hz]; exact dvd_zero _
  rw [padicValInt_dvd_iff, or_iff_right (mul_ne_zero hnz hz), padicValInt.mul hnz hz,
    padicValInt.of_nat, padicValNat.mul (by decide : (2:ℕ) ≠ 0) hc',
    padicValNat.eq_zero_of_not_dvd h2, zero_add] at hm
  rw [padicValInt_dvd_iff]
  exact Or.inr (Nat.le_of_add_le_add_left hm)

/-- Losing no carry beyond the first odd factor forces a congruence
to twice the exponent. The alternative is a square prime power in a
strictly earlier odd number, with a bound on how far back it can be. -/
theorem square_or_lag {n u p e : ℕ} (hp : p.Prime) (ho : Odd p) (hn : 1 < n)
    (he : 0 < e) (hu : p^e ∣ u)
    (hs : (∑ j ∈ Finset.range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j) = 0) :
    (p:ℤ)^(2*e) ∣ 8*(2*(n:ℤ)-1)-u ∨
      ∃ i < n, 0 < i ∧ p ^ (max (2*e) (e*(i-1)+1)) ∣ 2*(n-i)-1 := by
  by_cases ht : p^e ∣ 2*n-1
  · have hT : (p:ℤ)^e ∣ 2*(n:ℤ)-1 := by
      have ht' : ((p^e : ℕ):ℤ) ∣ ((2*n-1 : ℕ):ℤ) := by exact_mod_cast ht
      simpa only [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2*n), Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one] using ht'
    by_cases h : ∀ j, 2 ≤ j → j ≤ n →
        padicValNat p (n-1).centralBinom ≤ padicValNat p (n-j).centralBinom + e*(j-2)
    · left
      have hl := first_two hp ho hn hu hs h
      have hU : (p:ℤ)^e ∣ (u:ℤ) := by exact_mod_cast hu
      have hTU := mul_dvd_mul hT hU
      rw [← pow_add, ← two_mul] at hTU
      rw [show 8*(2*(n:ℤ)-1)-u = 8*(2*(n:ℤ)-1-(n:ℤ)^3*u) +
        (4*(n:ℤ)^2+2*n+1)*((2*(n:ℤ)-1)*u) by ring]
      exact dvd_add (dvd_mul_of_dvd_right hl _) (dvd_mul_of_dvd_right hTU _)
    · right
      push Not at h
      obtain ⟨j,hj,hjn,hv⟩ := h
      have hl : padicValNat p ((n-1)-(j-1)).centralBinom + (e*(j-2)+1) ≤
          padicValNat p (n-1).centralBinom := by
        rw [show n-1-(j-1) = n-j by omega]
        omega
      obtain ⟨k,hk,h1,h2⟩ := carry_loss hp (by omega) hl
      obtain ⟨i,hi,hd⟩ := midpoint (ho.pow : Odd (p ^ k)) (by omega : j-1 ≤ n-1) h1 h2
      have hpt := dvd_trans (dvd_pow_self p (by omega : e ≠ 0)) ht
      have hpd := dvd_trans (dvd_pow_self p (by omega : k ≠ 0)) hd
      have hpi : p ∣ 2*(i+1) := by
        rw [show 2*(i+1) = (2*n-1) - (2*(n-1-i)-1) by omega]
        exact Nat.dvd_sub hpt hpd
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        obtain ⟨m,hm⟩ := ho
        omega
      have hpi' := (hp.dvd_mul.mp hpi).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) hp3)
      have := Nat.le_of_dvd (by omega : 0 < i+1) hpi'
      refine ⟨i+1, by omega, by omega, ?_⟩
      rw [show n-(i+1) = n-1-i by omega]
      apply dvd_trans (pow_dvd_pow p ?_) hd
      have hle := Nat.mul_le_mul_left e (show i ≤ j-2 by omega)
      have hle' := Nat.mul_le_mul_left e (show 2 ≤ i by omega)
      rw [mul_comm e 2] at hle'
      rw [Nat.add_sub_cancel]
      omega
  · right
    obtain ⟨j,hj,hjn,i,hi,hd⟩ := lag hp ho he hu hs
    have hle := Nat.mul_le_mul_left e (show i+1 ≤ j by omega)
    have hpos : 0 < i := by
      by_contra! hz
      have hi0 : i = 0 := by omega
      subst i
      simp only [Nat.sub_zero, zero_add, mul_one] at hd hle
      exact ht (dvd_trans (pow_dvd_pow p (by omega)) hd)
    refine ⟨i, by omega, hpos, dvd_trans (pow_dvd_pow p ?_) hd⟩
    have hm := Nat.mul_le_mul_left e (show 2 ≤ i+1 by omega)
    rw [mul_comm e 2] at hm
    have heq : e*(i+1) = e*(i-1)+2*e := by
      rw [mul_comm 2 e, ← mul_add, show i-1+2=i+1 by omega]
    omega

theorem small_of_square {n u : ℕ} (hn : 1 < n) (hu : Odd u)
    (hd : (u:ℤ)^2 ∣ 8*(2*(n:ℤ)-1)-u) : u^2+u ≤ 8*(2*n-1) := by
  obtain ⟨k,hk⟩ := hu
  have hnz : 8*(2*(n:ℤ)-1)-u ≠ 0 := by omega
  rw [← Nat.cast_pow, Int.natCast_dvd] at hd
  have h := Nat.le_of_dvd (by omega : 0 < (8*(2*(n:ℤ)-1)-u).natAbs) hd
  have hsq : u ≤ u^2 := by nlinarith
  omega

theorem alternatives {n u : ℕ} (hn : 1 < n)
    (hs : (∑ j ∈ Finset.range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j) = 0) :
    ((u:ℤ)^2 ∣ 8*(2*(n:ℤ)-1)-u ∧ u^2+u ≤ 8*(2*n-1)) ∨
      ∃ p e i : ℕ, p.Prime ∧ Odd p ∧ 0 < e ∧ p^e ∣ u ∧ 0 < i ∧ i < n ∧
        p ^ (max (2*e) (e*(i-1)+1)) ∣ 2*(n-i)-1 := by
  have hu := odd_denominator hs
  have hu0 : u ≠ 0 := by obtain ⟨k,hk⟩ := hu; omega
  by_cases hd : (u:ℤ)^2 ∣ 8*(2*(n:ℤ)-1)-u
  · exact Or.inl ⟨hd, small_of_square hn hu hd⟩
  right
  rw [← Nat.cast_pow, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd] at hd
  push Not at hd
  obtain ⟨p,k,hp,hk,hnk⟩ := hd
  let _ : Fact p.Prime := ⟨hp⟩
  let e := padicValNat p u
  have he : k ≤ 2*e := by
    rw [padicValNat_dvd_iff_le (pow_ne_zero _ hu0), padicValNat.pow] at hk
    simpa [e, mul_comm] using hk
  have hpos : 0 < e := by
    have hk0 : k ≠ 0 := by intro heq; simp [heq] at hnk
    omega
  have hpu : p^e ∣ u := pow_padicValNat_dvd
  have ho : Odd p := by
    apply hp.odd_of_ne_two
    intro heq
    have h2 := dvd_trans (dvd_pow_self p (by omega : e ≠ 0)) hpu
    rw [heq] at h2
    obtain ⟨m,hm⟩ := hu
    omega
  rcases square_or_lag hp ho hn hpos hpu hs with h|⟨i,hi,hi',hv⟩
  · rw [← Nat.cast_pow, Int.natCast_dvd] at h
    exact (hnk (dvd_trans (pow_dvd_pow p he) h)).elim
  · exact ⟨p,e,i,hp,ho,hpos,hpu,hi',hi,hv⟩

/-- The selected denominator is small and satisfies a common quadratic congruence. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    let S (u : ℕ) : ℤ := ∑ j ∈ range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j
    let M : ℤ := 2^(padicValNat 2 n.centralBinom + Nat.log 2 (n^2) + 1)
    let u := Nat.findGreatest (fun u => 2*u ∣ n.centralBinom ∧ M ∣ S u) (n^2)
    Odd u → (u:ℤ)^2 ∣ 8*(2*(n:ℤ)-1)-u → u^2+u ≤ 8*(2*n-1) → S u ≠ 0

/-- Otherwise a prime power in the denominator forces a square in a
nearby odd number. Every prime power must pass both position tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    let S (u : ℕ) : ℤ := ∑ j ∈ range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j
    let M : ℤ := 2^(padicValNat 2 n.centralBinom + Nat.log 2 (n^2) + 1)
    let u := Nat.findGreatest (fun u => 2*u ∣ n.centralBinom ∧ M ∣ S u) (n^2)
    Odd u → ¬ (u:ℤ)^2 ∣ 8*(2*(n:ℤ)-1)-u →
    (∃ p e i : ℕ, p.Prime ∧ Odd p ∧ 0 < e ∧ p^e ∣ u ∧ 0 < i ∧ i < n ∧
        p ^ (max (2*e) (e*(i-1)+1)) ∣ 2*(n-i)-1) →
    (∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ u →
      (∃ j, 0 < j ∧ j ≤ n ∧ ∃ i < j,
        p ^ (e*j + 2 * padicValNat p (n.choose (n-j))) ∣ 2*(n-i)-1) ∧
      ((p:ℤ)^(2*e) ∣ 8*(2*(n:ℤ)-1)-u ∨
        ∃ i < n, 0 < i ∧ p ^ (max (2*e) (e*(i-1)+1)) ∣ 2*(n-i)-1)) →
    S u ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a002893_R3.H1 := by
  intro small other n hn ho
  let S (u : ℕ) : ℤ := ∑ j ∈ range (n+1), ((2^j * (n.choose (n-j))^2 * (n-j).centralBinom : ℕ) : ℤ) * (-(u:ℤ))^j
  let M : ℤ := 2^(padicValNat 2 n.centralBinom + Nat.log 2 (n^2) + 1)
  let u := Nat.findGreatest (fun u => 2*u ∣ n.centralBinom ∧ M ∣ S u) (n^2)
  change S u ≠ 0
  intro hs
  have hu := odd_denominator (n := n) (u := u) hs
  by_cases hd : (u:ℤ)^2 ∣ 8*(2*(n:ℤ)-1)-u
  · exact small n hn ho hu hd (small_of_square hn hu hd) hs
  · have hl := (alternatives (u := u) hn hs).resolve_left (fun h => hd h.1)
    apply other n hn ho hu hd hl _ hs
    intro p e hp hpo he hpu
    exact ⟨lag hp hpo he hpu hs, square_or_lag hp hpo hn he hpu hs⟩

end OMA.R_oeis_a002893_R3_H1_R2
