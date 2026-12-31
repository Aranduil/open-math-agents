import OMAReductions.R_oeis_a224887_R1

-- Reduction oeis-a224887.R1.H1.R1 of step oeis-a224887.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a224887_R1_H1_R1

open OMA.S_oeis_a224887

/-- Above the certified range, only strict new records of the single prime
gap need the first estimate. -/
def H1 : Prop :=
  ∀ p : ℕ, 4194304 ≤ p → p.Prime →
    (∀ s : ℕ, 4194304 ≤ s → s < p → s.Prime → nextPrime s - s < nextPrime p - p) →
    2*(nextPrime p - p)^2 + 1 < 5*p

/-- A separate record list for symmetric prime pairs whose gap divides
half the predecessor of the first prime and has square below that prime. -/
def H2 : Prop :=
  ∀ p : ℕ, 4194304 ≤ p → p.Prime →
    2*(nextPrime p - p) ∣ p-1 → (nextPrime p - p)^2 < p →
    (∀ s : ℕ, 4194304 ≤ s → s < p → s.Prime →
      2*(nextPrime s - s) ∣ s-1 → (nextPrime s - s)^2 < s →
      nextPrime s - s < nextPrime p - p) →
    13*(nextPrime p - p)^2 ≤ 3*p

-- The sibling proof of oeis-a224887.R1.H2 suggests working with
-- Nat.sInf_mem and Nat.sInf_le. Here only the one-sided bound is needed.
theorem step (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  obtain ⟨q,hq,h⟩ := Nat.exists_infinite_primes (p+1)
  exact Nat.sInf_mem (s := {q : ℕ | p < q ∧ q.Prime}) ⟨q,hq,h⟩

theorem step_le {p q : ℕ} (h : p < q) (hq : q.Prime) : nextPrime p ≤ q :=
  Nat.sInf_le (s := {q : ℕ | p < q ∧ q.Prime}) ⟨h,hq⟩

-- Gap product from Caldwell and Cheng, Determining Mills' Constant
-- and a Note on Honaker's Problem, J. Integer Seq. 8 (2005), section 4.
theorem gap_dvd {p q r : ℕ} (hpq : p < q) (hqr : q < r) (h : p ∣ q*r+1) :
    p ∣ (q-p)*(r-p)+1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hpq.le
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ r by omega)
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have e : (p+a)*(p+b)+1 = p*(p+a+b)+(a*b+1) := by ring
  rw [e] at h
  exact (Nat.dvd_add_right (dvd_mul_right p (p+a+b))).mp h

theorem prime_of_gcd {n k : ℕ} (hn : 2 ≤ n) (hb : n < (k+1)^2)
    (h : Nat.gcd n k.factorial = 1) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro m hm hle hd
  have h₁ : n.sqrt < k+1 := Nat.sqrt_lt'.mpr hb
  have h₂ : m ∣ 1 := by
    rw [← h]
    exact Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (by omega))
  exact absurd (Nat.dvd_one.mp h₂) (by omega)

theorem test64 {n : ℕ} (h : n < 4225) :
    (if n ≤ 64 then decide n.Prime else decide (Nat.gcd n (Nat.factorial 64) = 1)) = true ↔ n.Prime := by
  split
  · exact decide_eq_true_iff
  · rw [decide_eq_true_eq]
    refine ⟨prime_of_gcd (by omega) h, fun hp => ?_⟩
    rw [← Nat.coprime_iff_gcd_eq_one, hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega

theorem correct_search {p j : ℕ} (hp : p < 4000)
    (h : (List.range 64).find? (fun i => if p+1+i ≤ 64 then decide (p+1+i).Prime else decide (Nat.gcd (p+1+i) (Nat.factorial 64) = 1)) = some j) :
    nextPrime p = p+1+j := by
  obtain ⟨hP,i,hi,eq,none⟩ := List.find?_eq_some_iff_getElem.mp h
  simp only [List.getElem_range] at eq none
  rw [List.length_range] at hi
  subst j
  apply le_antisymm (step_le (by omega) ((test64 (n := p+1+i) (by omega)).mp hP))
  by_contra! hn
  obtain ⟨hu,he⟩ := step p
  have hz := none (nextPrime p - (p+1)) (by omega)
  rw [Nat.add_sub_of_le hu, (test64 (n := nextPrime p) (by omega)).mpr he] at hz
  contradiction

-- Exact search for the small starting values, with an independent test
-- of primality and a proof that the first hit equals the infimum.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem first_block {p : ℕ} (hp : p.Prime) (hsmall : p < 2304)
    (h : p ∣ nextPrime p * nextPrime (nextPrime p) + 1) :
    p ∈ ({2,3,61} : Set ℕ) := by
  let test := fun x : ℕ => if x ≤ 64 then decide x.Prime else decide (Nat.gcd x (Nat.factorial 64) = 1)
  let scan := fun n : ℕ => (List.range 64).find? (fun i => test (n+1+i))
  let val := fun n => n+1+(scan n).getD 0
  have real (n : ℕ) (hn : n < 4000) (h : (scan n).isSome = true) : nextPrime n = val n := by
    unfold val
    cases he : scan n with
    | none => simp [he] at h
    | some i => exact correct_search hn he
  let check := fun n : ℕ => decide (test n = true → n=2 ∨ n=3 ∨ n=61 ∨
    ((scan n).isSome = true ∧ (scan (val n)).isSome = true ∧ ¬ n ∣ val n * val (val n) + 1))
  have cert : (List.range 2304).all check = true := by
    unfold check val scan test
    decide +kernel
  have result := List.all_eq_true.mp cert p (List.mem_range.mpr hsmall)
  unfold check at result
  rcases of_decide_eq_true result ((test64 (n := p) (by omega)).mpr hp) with h2|h3|h61|⟨h1,h2,hnd⟩
  · simp [h2]
  · simp [h3]
  · simp [h61]
  · have hle : val p < 4000 := by
      unfold val
      cases hx : scan p with
      | none => simp; omega
      | some i =>
        have hi : i < 64 := List.mem_range.mp (List.mem_of_find?_eq_some hx)
        change p+1+i < 4000
        omega
    rw [real p (by omega) h1, real _ hle h2] at h
    exact (hnd h).elim

theorem cover_bound {a p q r : ℕ}
    (ha : a ≤ p) (h1 : p < q) (h2 : q < r) (hq : q.Prime) (hr : r.Prime)
    (hb : (q-a)*(r-a)+1 < a) :
    ¬ p ∣ nextPrime p * nextPrime (nextPrime p) + 1 := by
  intro h
  have hq' := step_le h1 hq
  have hr' := step_le (lt_of_le_of_lt hq' h2) hr
  have hm := Nat.mul_le_mul (show nextPrime p - p ≤ q-a by omega)
    (show nextPrime (nextPrime p) - p ≤ r-a by omega)
  have hk := Nat.le_of_dvd (by omega : 0 < (nextPrime p-p)*(nextPrime (nextPrime p)-p)+1)
    (gap_dvd (step p).1 (step _).1 h)
  omega

-- For i = floor(sqrt(16p)) cover the whole interval from floor(i²/16)
-- to floor((i+1)²/16) with a single pair of certified primes above it.
-- The primes need not be consecutive. Only the two upper bounds matter.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem mesh {p : ℕ} (hlo : 2304 ≤ p) (hhi : p < 4194304) :
    ¬ p ∣ nextPrime p * nextPrime (nextPrime p) + 1 := by
  let seek := fun x : ℕ => x + 1 + x%2 + 2*((List.range 64).find? (fun j =>
    Nat.gcd (x + 1 + x%2 + 2*j) (Nat.factorial 2048) == 1)).getD 0
  let valid := fun x : ℕ => decide (x < 2049^2 ∧ Nat.gcd x (Nat.factorial 2048) = 1)
  let check := fun i : ℕ =>
    let a := i^2 / 16
    let b := (i+1)^2 / 16
    let q := seek b
    let r := seek q
    valid q && valid r && decide ((q-a)*(r-a)+1 < a)
  have hc : (List.range 8000).all (fun j => check (j+192)) = true := by
    unfold check valid seek
    decide +kernel
  let i := (16*p).sqrt
  have hl : 192 ≤ i := Nat.le_sqrt.mpr (by omega)
  have hh : i < 8192 := Nat.sqrt_lt.mpr (by omega)
  have h := List.all_eq_true.mp hc (i-192) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at h
  let a := i^2 / 16
  let b := (i+1)^2 / 16
  let q := seek b
  let r := seek q
  have ha : a ≤ p := by
    have hsq : i^2 ≤ 16*p := by rw [sq]; exact Nat.sqrt_le _
    unfold a
    omega
  have hb : p ≤ b := by
    have hsq : 16*p < (i+1)^2 := Nat.lt_succ_sqrt' _
    unfold b
    omega
  have larger (x : ℕ) : x < seek x := by unfold seek; omega
  have hq : p < q := lt_of_le_of_lt hb (larger _)
  have hr : q < r := larger _
  change ((valid q && valid r) && decide ((q-a)*(r-a)+1 < a)) = true at h
  simp only [Bool.and_eq_true, valid, decide_eq_true_eq] at h
  exact cover_bound ha hq hr (prime_of_gcd (by omega) h.1.1.1 h.1.1.2)
    (prime_of_gcd (by omega) h.1.2.1 h.1.2.2) h.2

-- Propagate each estimate from its own records by strong induction.
theorem ordinary (h : H1) (p : ℕ) (hp : 4194304 ≤ p) (hP : p.Prime) :
    2*(nextPrime p - p)^2 + 1 < 5*p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases recd : ∀ s : ℕ, 4194304 ≤ s → s < p → s.Prime → nextPrime s - s < nextPrime p - p
    · exact h p hp hP recd
    push Not at recd
    obtain ⟨s, hs, hl, hsP, hg⟩ := recd
    have hsq := Nat.pow_le_pow_left hg 2
    have hu := ih s hl hs hsP
    omega

theorem symmetric (h : H2) (p : ℕ) (hp : 4194304 ≤ p) (hP : p.Prime)
    (hd : 2*(nextPrime p - p) ∣ p-1) (hsq : (nextPrime p - p)^2 < p) :
    13*(nextPrime p - p)^2 ≤ 3*p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases recd : ∀ s : ℕ, 4194304 ≤ s → s < p → s.Prime →
      2*(nextPrime s - s) ∣ s-1 → (nextPrime s - s)^2 < s →
      nextPrime s - s < nextPrime p - p
    · exact h p hp hP hd hsq recd
    push Not at recd
    obtain ⟨s, hs, hl, hsP, hdiv, hss, hg⟩ := recd
    have hsq' := Nat.pow_le_pow_left hg 2
    have hu := ih s hl hs hsP hdiv hss
    omega

theorem nonzero3 {p : ℕ} (hp : p.Prime) (h : 3 < p) : p%3 ≠ 0 := by
  intro he
  have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
  omega

-- Modulo three the two differences can only be zero or equal nonzero
-- residues, since none of the three primes is divisible by three.
theorem residue3 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : 3 < p) (h1 : p < q) (h2 : q < r) :
    ((q-p)*(r-p)+1)%3 ≠ 0 := by
  have a := nonzero3 hp h
  have b := nonzero3 hq (by omega)
  have c := nonzero3 hr (by omega)
  have b1 : (q-p)%3 ≤ 2 := by omega
  have c1 : (r-p)%3 ≤ 2 := by omega
  rw [Nat.add_mod, Nat.mul_mod]
  interval_cases hq' : (q-p)%3 <;> interval_cases hr' : (r-p)%3 <;> norm_num <;> omega

theorem quotient {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : 3 < p) (h1 : p < q) (h2 : q < r)
    (he : (q-p)*(r-p)+1 = p*k) :
    k=1 ∨ 5 ≤ k := by
  have ha := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hb := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have e : ((q-p)*(r-p)+1)%2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, show (q-p)%2=0 by omega]
    simp
  rw [he,Nat.mul_mod,ha] at e
  simp at e
  have hh := residue3 hp hq hr h h1 h2
  rw [he] at hh
  by_cases ht : k=3
  · subst k
    omega
  omega

-- Let d,e denote consecutive gaps. When the second is larger, the
-- two-unit improvement d ≤ e-2 absorbs the change of base from p to q.
theorem small_quotient {p d e : ℕ} (hd2 : d%2=0) (he2 : e%2=0)
    (h1 : 2*d^2+1 < 5*p) (h2 : 2*e^2+1 < 5*(p+d)) :
    d*(d+e)+1 < 5*p := by
  by_cases h : e ≤ d
  · nlinarith [Nat.mul_le_mul_left d h]
  · have hl : d+2 ≤ e := by omega
    have hm := Nat.mul_le_mul hl (show d+e+5 ≤ 2*e+3 by omega)
    nlinarith

-- At quotient one, p-1 = d(d+e). The bound on the gap after q
-- forces 3p < 13d². This is the only use of the stronger record list
-- in the final contradiction.
theorem balanced {p d e : ℕ} (hd : 0 < d) (hp : 10000 < p)
    (he : d*(d+e)+1=p) (h : 2*e^2+1 < 5*(p+d)) :
    3*p < 13*d^2 := by
  have hd' : 16 ≤ d := by
    by_contra! hh
    have hu : 200 ≤ e := by nlinarith
    nlinarith [Nat.mul_le_mul (show d ≤ 15 by omega) (show d+e ≤ 15+e by omega)]
  by_contra! hn
  have hg : 10*d ≤ 3*e := by
    by_contra! hc
    nlinarith [Nat.mul_le_mul_left d (show 3*e+1 ≤ 10*d by omega)]
  nlinarith [Nat.mul_le_mul_left e hg, Nat.mul_le_mul_left d hg]

theorem large (h1 : H1) (h2 : H2) (p : ℕ) (hp : p.Prime) (hmin : 4194304 ≤ p) :
    ¬ p ∣ nextPrime p * nextPrime (nextPrime p) + 1 := by
  intro h
  let q := nextPrime p
  let r := nextPrime q
  let d := q-p
  let e := r-q
  obtain ⟨h1p,hq⟩ := step p
  obtain ⟨h2p,hr⟩ := step q
  change p < q at h1p
  change q < r at h2p
  change q.Prime at hq
  change r.Prime at hr
  have hd : p+d=q := Nat.add_sub_of_le h1p.le
  have he : q+e=r := Nat.add_sub_of_le h2p.le
  have haa := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hbb := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hcc := hr.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hd2 : d%2=0 := by omega
  have he2 : e%2=0 := by omega
  have hq' : 2*e^2+1 < 5*(p+d) := by
    rw [hd]
    exact ordinary h1 q (by omega) hq
  have hlim := small_quotient hd2 he2 (ordinary h1 p hmin hp) hq'
  obtain ⟨k,hk⟩ := gap_dvd h1p h2p h
  have hcases := quotient hp hq hr (by omega) h1p h2p hk
  change d*(r-p)+1 = p*k at hk
  rw [show r-p=d+e by omega] at hk
  rcases hcases with h|h
  · rw [h, mul_one] at hk
    have hdiv : 2*d ∣ p-1 := by
      refine ⟨(d+e)/2, ?_⟩
      calc
        p-1 = d*(d+e) := by omega
        _ = d*(2*((d+e)/2)) := by rw [show 2*((d+e)/2) = d+e by omega]
        _ = 2*d*((d+e)/2) := by ring
    have hs : d^2 < p := by nlinarith [Nat.mul_le_mul_left d (show d ≤ d+e by omega)]
    have hf : 13*d^2 ≤ 3*p := symmetric h2 p hmin hp hdiv hs
    exact (not_lt.mpr hf) (balanced (by omega) (by omega) hk hq')
  · nlinarith [Nat.mul_le_mul_left p h]

theorem main : H1 → H2 → OMA.R_oeis_a224887_R1.H1 := by
  intro h1 h2 p hp
  change p.Prime ∧ p ∣ nextPrime p * nextPrime (nextPrime p) + 1 at hp
  by_cases hs : p < 2304
  · exact first_block hp.1 hs hp.2
  by_cases hm : p < 4194304
  · exact (mesh (by omega) hm hp.2).elim
  exact (large h1 h2 p hp.1 (by omega) hp.2).elim

end OMA.R_oeis_a224887_R1_H1_R1
