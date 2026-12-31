import OMAReductions.R_oeis_a229088_R1

-- Reduction oeis-a229088.R1.H1.R1 of step oeis-a229088.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a229088_R1_H1_R1

/-!
Assume an odd counterexample n with multiplier m. Write P for its largest prime.
A block at q is the geometric sum from 1 through q^e, where e is the exponent of q.
Let b be the product of the prime powers in all the blocks whose prime exceeds
the base of that block. Let d be the odd part of m. We prove

* b has largest prime P, is coprime to 6, and b*m < n.
* m^2 < P and 3^ceil(m^2/2) ≤ 3^Ω(m) * b, counting multiplicities in Ω.
* A descending scan starting from b and d recovers every exponent, even if
  several smaller bases contribute the same prime to their blocks.

In the scan A p is the product of blocks already seen, with bases greater than p.
For p prime the block at p has no factor p. Its exponent in n is therefore
v_p(b) + v_p(A p) - v_p(d). At composite indices the valuations vanish and
the scan multiplies by 1. The last product in each hypothesis recovers the
contributions from smaller bases. A fixed point is required at the original b.

The remaining questions are about this explicit map. H1 has no odd factor to
subtract. In H2 only the finitely many odd d with d^2 < P need testing for
a given b. The two scans agree on all indices above the square root of P.
-/

open Nat Finset ArithmeticFunction OMA.S_oeis_a229088

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/reductions/oeis-a229088.R2.lean#L14-L34 (via LTS Wiki)
theorem total {k : ℕ} (hk : 0 < k) :
    ArithmeticFunction.sigma 1 k + antisigma k = k * (k + 1) / 2 := by
  have split : (Icc 1 k).filter (fun d => d ∣ k) = k.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨hd, hk.ne'⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk, Nat.le_of_dvd hk hd⟩, hd⟩
  have interval : (∑ i ∈ Icc 1 k, i) = ∑ i ∈ range (k+1), i := by
    apply sum_subset
    · intro a ha
      simp only [mem_Icc, mem_range] at *
      omega
    · intro a ha hb
      simp only [mem_range, mem_Icc] at *
      omega
  rw [ArithmeticFunction.sigma_one_apply, ← split, antisigma, sum_filter_add_sum_filter_not,
    interval, sum_range_id]
  simp [Nat.mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/reductions/oeis-a229088.R2.lean#L36-L40 (via LTS Wiki)
theorem rem_options {u k : ℕ} (_hk : 0 < k) (hu : u < 2*k) :
    u % k = u ∨ u % k = u - k ∧ k ≤ u := by
  by_cases h : u < k
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · exact Or.inr ⟨(Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega)), by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/reductions/oeis-a229088.R2.lean#L42-L59 (via LTS Wiki)
private theorem odd_case (h s a : ℕ) (sum : s+a = (2*h+1)*(h+1)) :
    (s % (2*h+1) = a % (2*h+1)) ↔ (2*h+1) ∣ s := by
  let k := 2*h+1
  let r := s%k
  let t := a%k
  have hk : 0 < k := by dsimp [k]; omega
  have hr : r < k := Nat.mod_lt _ hk
  have ht : t < k := Nat.mod_lt _ hk
  have hsum : (r+t)%k = 0 := by
    dsimp [r,t,k]
    rw [← Nat.add_mod, sum]
    simp
  have cases : r+t = 0 ∨ r+t = k := by
    rcases rem_options (k := k) (u := r+t) hk (by omega) with h' | ⟨h',hle⟩ <;> omega
  rw [Nat.dvd_iff_mod_eq_zero]
  change r=t ↔ r=0
  dsimp [k] at cases hr ht
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/reductions/oeis-a229088.R2.lean#L63-L73 (via LTS Wiki)
theorem odd_term {k : ℕ} (ho : Odd k) : IsTerm k ↔ k ∣ ArithmeticFunction.sigma 1 k := by
  obtain ⟨j,hj⟩ := ho
  have eqn : k = 2*j+1 := by omega
  clear hj
  subst k
  have hsum := total (k := 2*j+1) (by omega)
  have htotal : ArithmeticFunction.sigma 1 (2*j+1) + antisigma (2*j+1) = (2*j+1)*(j+1) := by
    have : (2*j+1)*(2*j+1+1) = ((2*j+1)*(j+1))*2 := by ring
    simpa [this] using hsum
  rw [IsTerm, and_iff_right (by omega : 0 < 2*j+1)]
  exact odd_case j _ _ htotal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/oeis-a229088.R2.H1.lean#L7-L9 (via LTS Wiki)
private theorem gcd_odd_four (d : ℕ) : Nat.gcd (3*d) (4*d) = d := by
  rw [Nat.gcd_mul_right]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/12aaadeb35b54ed76a68c171f22ad08a14cb0fa7/proofs/oeis-a229088.R2.H1.lean#L11-L57 (via LTS Wiki)
private theorem even_case (h s a : ℕ) (hh : 0 < h) (sum : s + a = h * (2*h + 1)) :
    (s % (2*h) = a % (2*h)) ↔ 4 * Nat.gcd s (2*h) = 2*h := by
  let r := s % (2*h)
  let t := a % (2*h)
  have hr : r < 2*h := Nat.mod_lt _ (by omega)
  have ht : t < 2*h := Nat.mod_lt _ (by omega)
  have hsum : (r+t) % (2*h) = h := by
    dsimp [r,t]
    rw [← Nat.add_mod, sum, show h * (2*h + 1) = h + h*(2*h) by ring]
    simp [Nat.mod_eq_of_lt (show h < 2*h by omega)]
  have hrt : r+t = h ∨ r+t = 3*h := by
    rcases rem_options (k := 2*h) (u := r+t) (by omega) (by omega) with h' | ⟨h',hle⟩ <;> omega
  have gcd_eq : Nat.gcd s (2*h) = Nat.gcd r (2*h) := by
    rw [Nat.gcd_comm s, Nat.gcd_rec]
  change (r = t) ↔ _
  rw [gcd_eq]
  constructor
  · intro heq
    have heven : 2 ∣ h := by omega
    obtain ⟨d, hd⟩ := heven
    have cases : r=d ∨ r=3*d := by omega
    have hk : 2*h=4*d := by omega
    rcases cases with hr'|hr'
    · rw [hr', hk, Nat.gcd_eq_left (by exact dvd_mul_left d 4)]
    · rw [hr', hk, gcd_odd_four]
  · intro hg
    let d := Nat.gcd r (2*h)
    have hd : 4*d = 2*h := hg
    obtain ⟨j,hj⟩ := Nat.gcd_dvd_left r (2*h)
    change r = d*j at hj
    have hpos : 0 < d := by omega
    have hjlt : j < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left d h
      nlinarith
    interval_cases j
    · have hr0 : r = 0 := by simpa using hj
      rw [hr0, Nat.gcd_zero_left] at hg
      omega
    · simp at hj
      omega
    · have heq : Nat.gcd r (2*h) = r := by
        apply Nat.gcd_eq_left
        exact ⟨2, by omega⟩
      change d = r at heq
      omega
    · omega

private theorem term_even {n : ℕ} (hn : 1 < n) (he : Even n) (ht : IsTerm n) :
    4 * Nat.gcd (sigma 1 n) n = n := by
  obtain ⟨h, hh⟩ := he
  rw [← two_mul] at hh
  subst n
  have hs := total (k := 2*h) (by omega)
  rw [show 2*h*(2*h+1) = h*(2*h+1)*2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)] at hs
  exact (even_case h _ _ (by omega) hs).mp ht.2

private theorem largest_mem {y : ℕ} (hy : 1 < y) :
    y.primeFactors.sup id ∈ y.primeFactors := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hy.ne'
  have h : y.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  simpa using (Finset.sup_mem_of_nonempty (f := id) h)

/- A gap from the limiting Euler product, valid on any odd cofactor. -/
private theorem spacing {p E : ℕ} (hp : 2 ≤ p) (hE : 0 < E) :
    p^E*p ≤ (p-1)*(p+2)^E := by
  induction E with
  | zero => omega
  | succ e ih =>
    by_cases h : e = 0
    · subst e
      rw [pow_one, pow_one]
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [show 2+t-1=t+1 by omega]
      nlinarith
    · rw [pow_succ, pow_succ, ← mul_assoc (p-1)]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)

private theorem step_gap {a b X Y p : ℕ} (hp : 2 ≤ p) (ha : 0 < a)
    (hl : b*p ≤ a) (hm : b*p ≤ (p-1)*X) (_hY : 0 < Y)
    (z : ℕ) (hz : z*X < Y) :
    (Y+(a-1)*z)*b < a*Y := by
  apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ p)
  calc
    (Y+(a-1)*z)*b*p = Y*(b*p)+(a-1)*z*(b*p) := by ring
    _ ≤ Y*a+a*z*((p-1)*X) := Nat.add_le_add (Nat.mul_le_mul_left Y hl)
      (Nat.mul_le_mul (Nat.mul_le_mul_right z (Nat.sub_le a 1)) hm)
    _ = Y*a+a*(p-1)*(z*X) := by ring
    _ < Y*a+a*(p-1)*Y := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hz (Nat.mul_pos ha (by omega))) _
    _ = a*Y*p := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [show 2+t-1=t+1 by omega]
      ring

private theorem gap_prod (s : Finset ℕ) (e : ℕ → ℕ) (L E : ℕ) (hE : 0 < E)
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p ∧ L ≤ p ∧ E ≤ e p) :
    let Y := ∏ p ∈ s, p^(e p+1)
    let Z := ∏ p ∈ s, (p^(e p+1)-1)
    (s.Nonempty → Z < Y) ∧ (Y-Z)*L^E < Y := by
  induction s using Finset.induction_on_min generalizing L with
  | empty => simp
  | insert p s hlt ih =>
    obtain ⟨hp,ho,hl,he⟩ := hs p (mem_insert_self _ _)
    have hp2 := hp.two_le
    have hi := ih (p+2) (by
      intro q hq
      obtain ⟨hq',ho',_,he'⟩ := hs q (mem_insert_of_mem hq)
      refine ⟨hq',ho',?_,he'⟩
      have := hlt q hq
      obtain ⟨i,rfl⟩ := ho
      obtain ⟨j,rfl⟩ := ho'
      omega)
    have hnot : p ∉ s := fun h => lt_irrefl p (hlt p h)
    let a := p^(e p+1)
    let Y := ∏ q ∈ s, q^(e q+1)
    let Z := ∏ q ∈ s, (q^(e q+1)-1)
    have hY : 0 < Y := by
      apply Finset.prod_pos
      intro q hq
      have := hlt q hq
      exact pow_pos (by omega) _
    have hZY : Z ≤ Y := Finset.prod_le_prod' fun q _ => Nat.sub_le _ _
    have ha : 0 < a := pow_pos hp.pos _
    have hl' : p^E*p ≤ a := by
      dsimp [a]
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos he)
    dsimp only
    rw [prod_insert hnot, prod_insert hnot]
    change (_ → (a-1)*Z < a*Y) ∧ (a*Y - (a-1)*Z)*L^E < a*Y
    have hr : a*Y-(a-1)*Z = Y + (a-1)*(Y-Z) := by
      rw [Nat.mul_sub, Nat.sub_mul, one_mul]
      have h := Nat.mul_le_mul_left (a-1) hZY
      have h' : Y ≤ a*Y := Nat.le_mul_of_pos_left _ ha
      rw [Nat.sub_mul, Nat.sub_mul] at h
      rw [Nat.sub_mul]
      omega
    refine ⟨fun _ => lt_of_le_of_lt (Nat.mul_le_mul_left _ hZY)
      ((Nat.mul_lt_mul_right hY).mpr (by omega)), ?_⟩
    rw [hr]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl E))
      (step_gap hp2 ha hl' (spacing hp2 hE) hY _ hi.2)

private theorem defect {C D y L E : ℕ} (hC : 0 < C) (hy : Odd y) (hy' : 1 < y)
    (he : C * sigma 1 y = D*y) (hE : 0 < E)
    (hl : ∀ p ∈ y.primeFactors, L ≤ p ∧ E ≤ y.factorization p) :
    let R := ∏ p ∈ y.primeFactors, p
    let T := ∏ p ∈ y.primeFactors, (p-1)
    D*T < C*R ∧ Nat.gcd (C*R) (D*T) * L^E < C*R := by
  have hy0 : y ≠ 0 := by omega
  have hp : ∀ p ∈ y.primeFactors, p.Prime ∧ Odd p ∧ L ≤ p ∧ E ≤ y.factorization p := by
    intro p h
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp h
    exact ⟨h1,hy.of_dvd_nat h2,hl p h⟩
  have h := gap_prod y.primeFactors y.factorization L E hE hp
  let R := ∏ p ∈ y.primeFactors, p
  let T := ∏ p ∈ y.primeFactors, (p-1)
  have hn : (∏ p ∈ y.primeFactors, p^(y.factorization p+1)) = y*R := by
    simp only [pow_succ, prod_mul_distrib]
    exact congrArg (· * R) (Nat.prod_factorization_pow_eq_self hy0)
  have hs : (∏ p ∈ y.primeFactors, (p^(y.factorization p+1)-1)) = sigma 1 y*T := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hy0]
    change _ = (∏ p ∈ y.primeFactors, sigma 1 (p^y.factorization p)) * ∏ p ∈ y.primeFactors, (p-1)
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p h
    have pp := (hp p h).1
    have hg : sigma 1 (p^y.factorization p)*(p-1)+1 = p^(y.factorization p+1) := by
      rw [sigma_one_apply_prime_pow pp]
      simpa [Nat.sub_add_cancel pp.one_lt.le] using geom_sum_mul_add (p-1) (y.factorization p+1)
    omega
  dsimp only at h
  rw [hn,hs] at h
  have hr : C * (sigma 1 y*T) = y * (D*T) := by rw [← mul_assoc, he]; ring
  have hw : C * (y*R) = y * (C*R) := by ring
  have hlt : D*T < C*R := by
    apply Nat.lt_of_mul_lt_mul_left (a := y)
    rw [← hw, ← hr]
    exact Nat.mul_lt_mul_of_pos_left (h.1 ⟨_, largest_mem hy'⟩) hC
  refine ⟨hlt, ?_⟩
  have hbound := Nat.mul_lt_mul_of_pos_left h.2 hC
  rw [← mul_assoc, Nat.mul_sub, hw, hr, ← Nat.mul_sub, mul_assoc] at hbound
  have hh := Nat.lt_of_mul_lt_mul_left hbound
  have hg := Nat.dvd_sub (Nat.gcd_dvd_left (C*R) (D*T)) (Nat.gcd_dvd_right (C*R) (D*T))
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hg)) hh

private theorem mass_bound (s : Finset ℕ) (ht : ∀ p ∈ s, 2 < p ∧ Odd p) (P : ℕ)
    (hP : 1 ≤ P) (hm : ∀ p ∈ s, p ≤ P) :
    (∏ p ∈ s, p)^2 ≤ P * (∏ p ∈ s, (p-1))^2 := by
  induction s using Finset.induction_on_max generalizing P with
  | empty => simpa using hP
  | insert p s hlt ih =>
    obtain ⟨hp,ho⟩ := ht p (mem_insert_self _ _)
    have hnot : p ∉ s := fun h => lt_irrefl p (hlt p h)
    have hpP := hm p (mem_insert_self _ _)
    have ht' : ∀ q ∈ s, 2 < q ∧ Odd q := fun q hq => ht q (mem_insert_of_mem hq)
    have hs := ih ht' (p-2) (by omega) (by
      intro q hq
      have := hlt q hq
      obtain ⟨a,ha⟩ := (ht' q hq).2
      obtain ⟨b,hb⟩ := ho
      omega)
    have hpb : p^2*(p-2) ≤ p*(p-1)^2 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp.le
      rw [Nat.add_sub_cancel_left, show 2+a-1=a+1 by omega]
      nlinarith
    rw [prod_insert hnot, prod_insert hnot, mul_pow, mul_pow]
    calc
      _ ≤ p^2 * ((p-2)*(∏ q ∈ s, (q-1))^2) := Nat.mul_le_mul_left _ hs
      _ ≤ P*((p-1)^2*(∏ q ∈ s, (q-1))^2) := by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (le_trans hpb (Nat.mul_le_mul_right _ hpP))

private theorem odd_prime {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : 2 < p ∧ Odd p := by
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
  have ho := hn.of_dvd_nat h2
  refine ⟨?_,ho⟩
  obtain ⟨a,rfl⟩ := ho
  have := h1.two_le
  omega

private theorem multiplier_bound {n m : ℕ} (hn : Odd n) (h : 1 < n)
    (hs : sigma 1 n = m*n) : m^2 < n.primeFactors.sup id := by
  have hp := largest_mem h
  have hpos := (odd_prime hn hp).1
  have hcap := mass_bound n.primeFactors (fun _ => odd_prime hn) (n.primeFactors.sup id)
    (by omega) (fun _ hq => Finset.le_sup (f := id) hq)
  have ht := defect (C:=1) (D:=m) (L:=3) (E:=1) (by decide) hn h
    (by simpa using hs) (by decide) (by
      intro p hq
      have hf : n.factorization p ≠ 0 := by
        obtain ⟨ha,hb,hc⟩ := Nat.mem_primeFactors.mp hq
        simp [Nat.factorization_eq_zero_iff, ha,hb,hc]
      exact ⟨(odd_prime hn hq).1,by omega⟩)
  have hlt := ht.1
  rw [one_mul] at hlt
  have hu := lt_of_lt_of_le (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)) hcap
  rw [mul_pow] at hu
  exact Nat.lt_of_mul_lt_mul_right hu

private theorem coords {P : ℕ} (a : ℕ → ℕ) (ha : ∀ q : ℕ, ¬q.Prime → a q = 0) :
    let X := ∏ q ∈ Ioc 2 P, q ^ a q
    0 < X ∧ ∀ p, X.factorization p = if p ∈ Ioc 2 P then a p else 0 := by
  have hq : ∀ q ∈ Ioc 2 P, 0 < q ^ a q := by
    intro q h
    have := (mem_Ioc.mp h).1
    exact pow_pos (by omega) _
  refine ⟨Finset.prod_pos hq, fun p => ?_⟩
  rw [Nat.factorization_prod (fun q h => (hq q h).ne'), Finsupp.finsetSum_apply]
  have he : ∀ q ∈ Ioc 2 P, (q ^ a q).factorization p = if q = p then a p else 0 := by
    intro q _
    by_cases hh : q.Prime
    · rw [hh.factorization_pow, Finsupp.single_apply]
      split <;> simp_all
    · rw [ha q hh, pow_zero, Nat.factorization_one, Finsupp.zero_apply]
      split
      · subst q; exact (ha p hh).symm
      · rfl
  rw [sum_congr rfl he]
  simp

private theorem block_sum {n q : ℕ} :
    sigma 1 (q ^ n.factorization q) = ∑ i ∈ range (n.factorization q+1), q^i := by
  by_cases h : q.Prime
  · exact sigma_one_apply_prime_pow h
  · rw [Nat.factorization_eq_zero_of_not_prime n h]
    simp

private theorem all_blocks {n P : ℕ} (ho : Odd n) (h : 1 < n) (hP : n.primeFactors.sup id = P) :
    (∏ q ∈ Ioc 2 P, sigma 1 (q ^ n.factorization q)) = sigma 1 n := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ (show n ≠ 0 by omega)]
  symm
  change (∏ q ∈ n.primeFactors, sigma 1 (q ^ n.factorization q)) = _
  apply Finset.prod_subset
  · intro q hq
    exact mem_Ioc.mpr ⟨(odd_prime ho hq).1, hP ▸ Finset.le_sup (f:=id) hq⟩
  · intro q _ hq
    have he : n.factorization q = 0 := by
      by_contra hn
      have hc : q ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hn
      exact hq hc
    simp [he]

private theorem part_pos {n P k : ℕ} (hk : 2 ≤ k) :
    0 < ∏ q ∈ Ioc k P, sigma 1 (q ^ n.factorization q) := by
  apply Finset.prod_pos
  intro q hq
  have := (mem_Ioc.mp hq).1
  exact sigma_pos _ _ (pow_pos (by omega : 0 < q) _).ne'

private theorem part_divides {n P k : ℕ} (ho : Odd n) (h : 1 < n)
    (hP : n.primeFactors.sup id = P) (hk : 2 ≤ k) :
    (∏ q ∈ Ioc k P, sigma 1 (q ^ n.factorization q)) ∣ sigma 1 n := by
  rw [← all_blocks ho h hP]
  apply Finset.prod_dvd_prod_of_subset
  intro q hq
  simp only [mem_Ioc] at *
  omega

/- Determine the exponents in descending order, given the valuation balance. -/
private theorem descend {n P b d : ℕ}
    (hc : ∀ p ∈ Ioc 2 P,
      (b.factorization p + (∏ q ∈ Ioc p P, sigma 1 (q^n.factorization q)).factorization p)
       - d.factorization p = n.factorization p) :
    let f := fun s : ℕ × ℕ =>
      let p := s.1
      let e := b.factorization p + s.2.factorization p - d.factorization p
      (p-1, s.2 * (∑ i ∈ range (e+1), p^i))
    ∀ j : ℕ, j ≤ P-2 → 2 ≤ P →
      f^[j] (P,1) = (P-j, ∏ q ∈ Ioc (P-j) P, sigma 1 (q^n.factorization q)) := by
  intro f j hj hP
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    change (P-j-1, (∏ q ∈ Ioc (P-j) P, sigma 1 (q^n.factorization q)) *
      (∑ i ∈ range (b.factorization (P-j) +
        (∏ q ∈ Ioc (P-j) P, sigma 1 (q^n.factorization q)).factorization (P-j)
          - d.factorization (P-j)+1), (P-j)^i)) = _
    rw [hc _ (mem_Ioc.mpr ⟨by omega,by omega⟩), ← block_sum]
    have hi : Ioc (P-(j+1)) P = insert (P-j) (Ioc (P-j) P) := by
      ext t
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hi, Finset.prod_insert (by simp), mul_comm, Nat.sub_sub]

/- Isolate the contribution from all bases strictly below each prime. -/
private theorem raw_input {n m P : ℕ} (ho : Odd n) (h : 1 < n)
    (hs : sigma 1 n = m*n) (hP : n.primeFactors.sup id = P) :
    let A := fun k : ℕ => ∏ q ∈ Ioc k P, sigma 1 (q^n.factorization q)
    let B := fun p : ℕ => (sigma 1 n).factorization p - (A p).factorization p
    let b := ∏ p ∈ Ioc 2 P, p ^ B p
    1 < b ∧ Odd b ∧ ¬3 ∣ b ∧ b.primeFactors.sup id = P ∧
      (∀ p ∈ Ioc 2 P, b.factorization p + (A p).factorization p =
        (sigma 1 n).factorization p) := by
  intro A B b
  have hn : n ≠ 0 := by omega
  have hpt : P ∈ n.primeFactors := hP ▸ largest_mem h
  have h2 := (odd_prime ho hpt).1
  obtain ⟨hb,hB⟩ := coords (P:=P) B (by
    intro q hq; simp [B, Nat.factorization_eq_zero_of_not_prime _ hq])
  have hbc : ∀ p ∈ Ioc 2 P, b.factorization p + (A p).factorization p =
      (sigma 1 n).factorization p := by
    intro p hp
    have hk := (mem_Ioc.mp hp).1.le
    have hdiv := part_divides ho h hP hk
    rw [hB,if_pos hp]
    exact Nat.sub_add_cancel ((Nat.factorization_le_iff_dvd (part_pos hk).ne'
      (sigma_pos 1 n hn).ne').mpr hdiv p)
  have hpb : P ∈ b.primeFactors := by
    have hh := hbc P (mem_Ioc.mpr ⟨h2,le_rfl⟩)
    have hsd : P ∈ (sigma 1 n).primeFactors := Nat.primeFactors_mono
      (by rw [hs]; exact dvd_mul_left n m) (sigma_pos 1 n hn).ne' hpt
    have hsn : (sigma 1 n).factorization P ≠ 0 := Finsupp.mem_support_iff.mp hsd
    have hz : (A P).factorization P = 0 := by simp [A]
    exact Finsupp.mem_support_iff.mpr (by change b.factorization P ≠ 0; omega)
  have hbP : b.primeFactors.sup id = P := by
    refine le_antisymm (Finset.sup_le_iff.mpr ?_) (le_sup (f:=id) hpb)
    intro p hp
    have hq : b.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [hB] at hq
    split at hq
    · rename_i hx; exact (mem_Ioc.mp hx).2
    · contradiction
  have h3 : ¬3 ∣ b := by
    intro h3
    have h3' : b.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp
      (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 3),h3,hb.ne'⟩)
    have hh := all_blocks ho h hP
    rw [← insert_Ioc_add_one_left_eq_Ioc h2,prod_insert (by simp)] at hh
    have hcop : ¬3 ∣ sigma 1 (3^n.factorization 3) := by
      rw [block_sum, sum_range_succ']
      simp only [_root_.pow_succ', ← mul_sum, pow_zero]
      exact fun hdv => (by decide : ¬ (3:ℕ) ∣ 1) ((Nat.dvd_add_right (dvd_mul_right 3 _)).mp hdv)
    have hu := hbc 3 (mem_Ioc.mpr ⟨by decide,by omega⟩)
    change sigma 1 (3^n.factorization 3) * A 3 = sigma 1 n at hh
    rw [← hh, Nat.factorization_mul (sigma_pos 1 _ (by positivity)).ne'
      (show A 3 ≠ 0 from (part_pos (by decide : 2 ≤ 3)).ne'), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hcop] at hu
    omega
  have hob : Odd b := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have h1 : b.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hb.ne'⟩)
    rw [hB] at h1
    simp at h1
  exact ⟨lt_of_lt_of_le (by omega : 1 < P) (Nat.le_of_mem_primeFactors hpb),hob,h3,hbP,hbc⟩

private theorem charge {n m P : ℕ} (ho : Odd n) (h : 1 < n)
    (hs : sigma 1 n = m*n) (hP : n.primeFactors.sup id = P) :
    let d := m / 2 ^ m.factorization 2
    0 < d ∧ Odd d ∧ d ∣ m ∧
      (d * 2^(sigma 1 n).factorization 2)^2 < P ∧
      (∀ p ∈ Ioc 2 P, (sigma 1 n).factorization p = n.factorization p + d.factorization p) ∧
      (∀ p ∈ (sigma 1 n).primeFactors, p ≤ P) := by
  intro d
  have hn : n ≠ 0 := by omega
  have hm : m ≠ 0 := left_ne_zero_of_mul (show m*n ≠ 0 by
    rw [← hs]; exact (sigma_pos 1 n hn).ne')
  have hdiv : d ∣ m := Nat.ordCompl_dvd _ _
  have ho' : Odd d := by
    apply Nat.not_even_iff_odd.mp
    exact fun he => Nat.prime_two.coprime_iff_not_dvd.mp
      (Nat.coprime_ordCompl Nat.prime_two hm) (even_iff_two_dvd.mp he)
  have hbound := multiplier_bound ho h hs
  rw [hP] at hbound
  refine ⟨Nat.pos_of_dvd_of_pos hdiv (by omega), ho',hdiv,?_,?_,?_⟩
  · have h2 : ¬2 ∣ n := fun h2 => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h2)
    rw [hs,Nat.factorization_mul hm hn,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h2,
      add_zero,mul_comm d,Nat.ordProj_mul_ordCompl_eq_self]
    exact hbound
  · intro p hp
    have hh : p ≠ 2 := (mem_Ioc.mp hp).1.ne'
    dsimp only [d]
    rw [hs,Nat.factorization_mul hm hn,Finsupp.add_apply,Nat.factorization_ordCompl,
      Finsupp.erase_ne hh,add_comm]
  · intro p hp
    rw [hs] at hp
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases hpp.dvd_mul.mp hd with ha|ha
    · have hle := Nat.le_of_dvd (by omega : 0 < m) ha
      nlinarith
    · rw [← hP]
      exact Finset.le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨hpp,ha,hn⟩)

/- The largest block can be set aside without spending any part of b. -/
private theorem shrinks {n m P b : ℕ} (ho : Odd n) (h : 1 < n)
    (hs : sigma 1 n = m*n) (hP : n.primeFactors.sup id = P)
    (hb : 1 < b) (hbP : b.primeFactors.sup id = P)
    (hc : ∀ p ∈ b.primeFactors, b.factorization p +
      (∏ q ∈ Ioc p P, sigma 1 (q^n.factorization q)).factorization p ≤
        (sigma 1 n).factorization p) :
    b * P ≤ sigma 1 n ∧ b * m < n := by
  have hpt : P ∈ n.primeFactors := hP ▸ largest_mem h
  have hP2 := (odd_prime ho hpt).1
  have hp := (Nat.mem_primeFactors.mp hpt).1
  have he : n.factorization P ≠ 0 := Finsupp.mem_support_iff.mp hpt
  let C := sigma 1 (P^n.factorization P)
  have hC : P ≤ C := by
    have ht : C * (P-1) + 1 = P^(n.factorization P+1) := by
      dsimp [C]
      rw [sigma_one_apply_prime_pow hp]
      simpa [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (P-1) (n.factorization P+1)
    have hl := Nat.pow_le_pow_right hp.pos (show 2 ≤ n.factorization P+1 by omega)
    by_contra! hh
    have hmul := Nat.mul_le_mul_right (P-1) hh.le
    rw [Nat.mul_sub P P 1, mul_one, ← sq] at hmul
    have hsquare : P ≤ P^2 := by nlinarith
    omega
  have hC0 : C ≠ 0 := by omega
  have hS := sigma_pos 1 n (by omega)
  have hdiv : b*C ∣ sigma 1 n := by
    have hb0 : b ≠ 0 := by omega
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero hb0 hC0) hS.ne').mp
    intro p
    rw [Nat.factorization_mul hb0 hC0, Finsupp.add_apply]
    by_cases hq : p ∈ b.primeFactors
    · have hle : p ≤ P := by rw [← hbP]; exact le_sup (f:=id) hq
      refine le_trans (Nat.add_le_add_left ?_ _) (hc p hq)
      rcases hle.eq_or_lt with rfl|hlt
      · have hcp : ¬p ∣ C := by
          dsimp [C]
          rw [sigma_one_apply_prime_pow hp, sum_range_succ']
          simp only [_root_.pow_succ', ← mul_sum, pow_zero]
          exact fun hd => hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p _)).mp hd)
        rw [Nat.factorization_eq_zero_of_not_dvd hcp]
        exact Nat.zero_le _
      · have hodd := (Nat.mem_primeFactors.mp hq).1.two_le
        apply (Nat.factorization_le_iff_dvd hC0 (part_pos hodd).ne').mpr _ p
        exact dvd_prod_of_mem _ (mem_Ioc.mpr ⟨hlt,le_rfl⟩)
    · have heq : b.factorization p = 0 := by
        by_contra hh
        exact hq (Finsupp.mem_support_iff.mpr hh)
      rw [heq,zero_add]
      apply (Nat.factorization_le_iff_dvd hC0 hS.ne').mpr _ p
      rw [← all_blocks ho h hP]
      exact dvd_prod_of_mem _ (mem_Ioc.mpr ⟨hP2,le_rfl⟩)
  have hm := multiplier_bound ho h hs
  rw [hP] at hm
  have ha := Nat.le_of_dvd hS hdiv
  refine ⟨le_trans (Nat.mul_le_mul_left _ hC) ha,?_⟩
  rw [hs,mul_comm m n] at ha
  apply Nat.lt_of_mul_lt_mul_right (a:=m)
  rw [mul_assoc, ← sq]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hm hC) (by omega : 0 < b)) ha

private theorem ascends {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : Odd q)
    (h : q ≤ p) (hd : p ∣ sigma 1 (q^e)) : 2 < Nat.gcd (e+1) (p-1) := by
  have ht : sigma 1 (q^e) * (q-1) + 1 = q^(e+1) := by
    rw [sigma_one_apply_prime_pow hq]
    simpa [Nat.sub_add_cancel hq.one_lt.le] using geom_sum_mul_add (q-1) (e+1)
  have ha : p ∣ q^(e+1)-1 := by
    rw [← ht, Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left hd _
  have hne : q ≠ p := by
    rintro rfl
    have hd' : q ∣ q^(e+1) := dvd_pow_self q (by omega)
    rw [← ht] at hd'
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (q-1))).mp hd'
    exact hq.not_dvd_one this
  have hc : ¬p ∣ q := fun hh => hne (le_antisymm h (Nat.le_of_dvd hq.pos hh))
  have hh : q^(p-1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hc).symm
  have hb : p ∣ q^(p-1)-1 := by
    exact (Nat.modEq_iff_dvd' (one_le_pow₀ hq.one_lt.le)).mp hh.symm
  have hg := Nat.dvd_gcd ha hb
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have hpos : 0 < Nat.gcd (e+1) (p-1) := Nat.gcd_pos_of_pos_left (p-1) (Nat.succ_pos e)
  have hq1 := hq.one_lt
  have hp1 : q+1 < p := by
    have hpo := hp.odd_of_ne_two (by omega)
    obtain ⟨u,hu⟩ := hpo
    obtain ⟨v,hv⟩ := ho
    omega
  by_contra! hle
  rcases show Nat.gcd (e+1) (p-1) = 1 ∨ Nat.gcd (e+1) (p-1) = 2 by omega with h1|h2
  · rw [h1, pow_one] at hg
    have := Nat.le_of_dvd (by omega) hg
    omega
  · rw [h2, show q^2-1 = (q-1)*(q+1) by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hq1.le
      rw [Nat.add_sub_cancel_left, Nat.sub_eq_iff_eq_add (by nlinarith)]
      ring] at hg
    rcases hp.dvd_mul.mp hg with ht'|ht' <;> have := Nat.le_of_dvd (by omega) ht' <;> omega

private theorem big_index {n m : ℕ} (h : 1 < n) (hs : sigma 1 n = m*n) : 1 < m := by
  have hu : 0 < ∑ i ∈ n.properDivisors, i :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,Nat.mem_properDivisors.mpr ⟨one_dvd _,h⟩,by decide⟩
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  apply Nat.lt_of_mul_lt_mul_right (a:=n)
  rw [one_mul,← hs]
  omega

private theorem source_at {n P b : ℕ} (ho : Odd n) (h : 1 < n)
    (hP : n.primeFactors.sup id = P) (hb : Odd b) (hbP : b.primeFactors.sup id = P)
    (hc : ∀ p ∈ Ioc 2 P, b.factorization p +
      (∏ q ∈ Ioc p P, sigma 1 (q^n.factorization q)).factorization p =
      (sigma 1 n).factorization p) :
    ∀ p ∈ b.primeFactors, ∃ q ∈ Ioc 2 P, q.Prime ∧ q < p ∧
      2 < Nat.gcd (n.factorization q + 1) (p-1) := by
  intro p hpb
  have h2 := (odd_prime hb hpb).1
  have hp := (Nat.mem_primeFactors.mp hpb).1
  have hpp : p ≤ P := by rw [← hbP]; exact Finset.le_sup (f:=id) hpb
  have hn := hc p (mem_Ioc.mpr ⟨h2,hpp⟩)
  have hbf : b.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpb
  rw [← all_blocks ho h hP, ← Finset.prod_Ioc_consecutive _ h2.le hpp,
    Nat.factorization_mul (part_pos (by decide : 2 ≤ 2)).ne' (part_pos h2.le).ne',
    Finsupp.add_apply] at hn
  have hv : p ∣ ∏ q ∈ Ioc 2 p, sigma 1 (q^n.factorization q) := by
    by_contra hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at hn
    omega
  obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hv
  have hqn : q ∈ n.primeFactors := by
    by_contra ha
    have hz : n.factorization q = 0 := by
      by_contra hne
      exact ha (Finsupp.mem_support_iff.mpr hne)
    rw [hz,pow_zero] at hd
    exact hp.not_dvd_one (by simpa using hd)
  have hq' := (Nat.mem_primeFactors.mp hqn).1
  obtain ⟨h2q,hqp⟩ := mem_Ioc.mp hq
  have ha := ascends hp hq' (odd_prime ho hqn).2 hqp hd
  refine ⟨q,mem_Ioc.mpr ⟨h2q,hqp.trans hpp⟩,hq',lt_of_le_of_ne hqp ?_,ha⟩
  rintro rfl
  rw [sigma_one_apply_prime_pow hp, sum_range_succ'] at hd
  simp only [_root_.pow_succ', ← mul_sum, pow_zero] at hd
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q _)).mp hd)

private theorem cover_interval {x P : ℕ} (hx : 0 < x)
    (h : ∀ p ∈ x.primeFactors, p ≤ P) :
    (∏ p ∈ Ioc 1 P, p ^ x.factorization p) = x ∧
    (∑ p ∈ Ioc 1 P, x.factorization p) = cardFactors x := by
  have hs : x.primeFactors ⊆ Ioc 1 P :=
    fun p hp => mem_Ioc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.one_lt,h p hp⟩
  have hz : ∀ p, p ∉ x.primeFactors → x.factorization p = 0 := by
    intro p hp
    by_contra hn
    exact hp (Finsupp.mem_support_iff.mpr hn)
  constructor
  · have ht : (∏ p ∈ x.primeFactors, p ^ x.factorization p) = x :=
      Nat.prod_factorization_pow_eq_self hx.ne'
    exact (Finset.prod_subset (f:=fun p => p^x.factorization p) hs
      (by intro p _ hp; simp [hz p hp])).symm.trans ht
  · rw [cardFactors_eq_sum_factorization]
    exact (Finset.sum_subset (f:=fun p => x.factorization p) hs (fun p _ => hz p)).symm

/- For a block S greater than q^e, each factor at most q contributes one unit
   to the exponent budget. A larger factor also enters the product on the right. -/
private theorem cost_step {q e S P : ℕ} (hq : 2 < q) (hP : q ≤ P)
    (hS : q^e < S) (hs : ∀ p ∈ S.primeFactors, p ≤ P) :
    3^(e+1) ≤ 3^cardFactors S * (∏ p ∈ Ioc q P, p ^ S.factorization p) := by
  let i := ∑ p ∈ Ioc 1 q, S.factorization p
  let j := ∑ p ∈ Ioc q P, S.factorization p
  let V := ∏ p ∈ Ioc q P, p ^ S.factorization p
  obtain ⟨hp,hsum⟩ := cover_interval (lt_of_le_of_lt (Nat.zero_le _) hS) hs
  have h1 : 1 ≤ q := by omega
  rw [← prod_Ioc_consecutive _ h1 hP] at hp
  rw [← sum_Ioc_consecutive _ h1 hP] at hsum
  change i + j = cardFactors S at hsum
  rw [← hsum]
  have hlow : (∏ p ∈ Ioc 1 q, p^S.factorization p) ≤ q^i := by
    dsimp [i]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact prod_le_prod' fun p h => Nat.pow_le_pow_left (mem_Ioc.mp h).2 _
  have hv : q^e < q^i * V :=
    lt_of_lt_of_le hS (hp ▸ Nat.mul_le_mul_right V hlow)
  have hV : 0 < V := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hv)
  change 3^(e+1) ≤ 3^(i+j) * V
  by_cases hi : e < i
  · exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : e+1 ≤ i+j))
      (Nat.le_mul_of_pos_right _ hV)
  have hj : 0 < j := by
    by_contra! hj
    have hV1 : V = 1 := by
      apply Finset.prod_eq_one
      intro p ht
      have hle : S.factorization p ≤ j := single_le_sum (f:=S.factorization) (by intros; omega) ht
      rw [show S.factorization p = 0 by omega,pow_zero]
    rw [hV1,mul_one] at hv
    exact hi ((Nat.pow_lt_pow_iff_right (by omega : 1 < q)).mp hv)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
  rw [hk,pow_add] at hv
  have hkv := Nat.lt_of_mul_lt_mul_left hv
  calc
    3^(e+1) = 3^(i+1)*3^k := by rw [← pow_add, hk]; ring
    _ ≤ 3^(i+j)*V := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (le_trans (Nat.pow_le_pow_left hq k) hkv.le)

private theorem count_bound (s : Finset ℕ) (ht : ∀ p ∈ s, 2 < p ∧ Odd p) :
    (∏ p ∈ s, p)^2 ≤ (2*s.card+1) * (∏ p ∈ s, (p-1))^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hlt ih =>
    obtain ⟨hp,ho⟩ := ht p (mem_insert_self _ _)
    have hnot : p ∉ s := fun h => lt_irrefl p (hlt p h)
    have ht' : ∀ q ∈ s, 2 < q ∧ Odd q := fun q hq => ht q (mem_insert_of_mem hq)
    have hc : 2*s.card+3 ≤ p := by
      have hn : s.card ≤ (Ioc 0 (p/2-1)).card := by
        apply card_le_card_of_injOn (fun q => q/2)
        · intro q hq
          obtain ⟨h2,i,he⟩ := ht' q hq
          have hq' := hlt q hq
          obtain ⟨j,rfl⟩ := ho
          change q/2 ∈ Ioc 0 ((2*j+1)/2-1)
          exact mem_Ioc.mpr ⟨by omega,by omega⟩
        · intro a ha b hb he
          obtain ⟨i,hi⟩ := (ht' a ha).2
          obtain ⟨j,hj⟩ := (ht' b hb).2
          dsimp at he
          omega
      rw [Nat.card_Ioc] at hn
      obtain ⟨j,rfl⟩ := ho
      omega
    have hu : p^2*(2*s.card+1) ≤ (2*s.card+3)*(p-1)^2 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hc
      rw [show 2*s.card+3+i-1=2*s.card+2+i by omega]
      ring_nf
      nlinarith [Nat.zero_le (s.card*i)]
    rw [prod_insert hnot, prod_insert hnot, mul_pow, mul_pow, card_insert_of_notMem hnot,
      show 2*(s.card+1)+1=2*s.card+3 by omega]
    calc
      _ ≤ p^2 * ((2*s.card+1)*(∏ q ∈ s, (q-1))^2) := Nat.mul_le_mul_left _ (ih ht')
      _ ≤ (2*s.card+3)*((p-1)^2*(∏ q ∈ s, (q-1))^2) := by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hu

/- Exchange the products over bases and primes to charge the larger factors
   to b exactly once, with multiplicity. -/
private theorem cost_total {n P b : ℕ} (ho : Odd n) (h : 1 < n)
    (hP : n.primeFactors.sup id = P) (hs : ∀ p ∈ (sigma 1 n).primeFactors, p ≤ P)
    (hb : (∏ p ∈ Ioc 2 P, p ^ ((sigma 1 n).factorization p -
       (∏ q ∈ Ioc p P, sigma 1 (q^n.factorization q)).factorization p)) = b) :
    3^(cardFactors n + n.primeFactors.card) ≤ 3^cardFactors (sigma 1 n) * b := by
  let S := fun q : ℕ => sigma 1 (q ^ n.factorization q)
  let I := Ioc 2 P
  have hsi : n.primeFactors ⊆ I := by
    intro q hq
    refine mem_Ioc.mpr ⟨(odd_prime ho hq).1,?_⟩
    rw [← hP]
    exact le_sup (f:=id) hq
  have hprod : (∏ q ∈ I, S q) = sigma 1 n := all_blocks ho h hP
  have hS : ∀ q ∈ I, S q ≠ 0 := by
    intro q hq
    have := (mem_Ioc.mp hq).1
    exact (sigma_pos 1 _ (pow_pos (by omega : 0 < q) _).ne').ne'
  have hcost : ∀ q ∈ n.primeFactors, 3^(n.factorization q+1) ≤
      3^cardFactors (S q) * (∏ p ∈ I, if q ≤ p then p^(S q).factorization p else 1) := by
    intro q hq
    obtain ⟨h2,hqP⟩ := mem_Ioc.mp (hsi hq)
    have hgt : q ^ n.factorization q < S q := by
      have hnz : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq
      have h1 := Nat.one_lt_pow hnz (show 1 < q by omega)
      dsimp [S]
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      exact Nat.lt_add_of_pos_left (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨1,Nat.mem_properDivisors.mpr ⟨one_dvd _,h1⟩,by decide⟩)
    have hd : S q ∣ sigma 1 n := hprod ▸ Finset.dvd_prod_of_mem S (hsi hq)
    have hsub := Nat.primeFactors_mono hd (sigma_pos 1 n (by omega)).ne'
    refine le_trans (cost_step h2 hqP hgt (fun p hp => hs p (hsub hp))) ?_
    apply Nat.mul_le_mul_left
    rw [← Finset.prod_filter]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_trans h2 (mem_Ioc.mp hp).1,(mem_Ioc.mp hp).2⟩,
        (mem_Ioc.mp hp).1.le⟩
    · exact fun _ _ => Nat.zero_le _
    · intro p hp _
      have := (mem_Ioc.mp (mem_filter.mp hp).1).1
      exact Nat.one_le_pow _ _ (by omega)
  have hmain := Finset.prod_le_prod' hcost
  rw [prod_mul_distrib, prod_comm (s:=n.primeFactors) (t:=I), prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, sum_add_distrib, sum_const, smul_eq_mul,mul_one] at hmain
  have hsum : (∑ q ∈ n.primeFactors, cardFactors (S q)) = cardFactors (sigma 1 n) := by
    have hprodf : (∏ q ∈ n.primeFactors, S q) = sigma 1 n :=
      ((isMultiplicative_sigma (k:=1)).multiplicative_factorization _ (show n ≠ 0 by omega)).symm
    rw [← hprodf]
    have hall : ∀ q ∈ n.primeFactors, S q ≠ 0 := fun _ hq => hS _ (hsi hq)
    generalize n.primeFactors = t at hall ⊢
    clear hsi hprodf hmain hcost
    induction t using Finset.induction_on with
    | empty => simp
    | @insert q t hn ih =>
      rw [sum_insert hn,prod_insert hn,cardFactors_mul (hall q (mem_insert_self _ _))
        (prod_ne_zero_iff.mpr fun _ hq => hall _ (mem_insert_of_mem hq)),
        ih (fun _ hq => hall _ (mem_insert_of_mem hq))]
  have hcnt : (∑ q ∈ n.primeFactors, n.factorization q) = cardFactors n :=
    cardFactors_eq_sum_factorization.symm
  rw [hsum,hcnt] at hmain
  refine le_trans hmain (Nat.mul_le_mul_left _ (le_of_eq ?_))
  rw [← hb]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hp2,hpP⟩ := mem_Ioc.mp hp
  have hfill : (∏ q ∈ n.primeFactors, if q ≤ p then p^(S q).factorization p else 1) =
      ∏ q ∈ I, if q ≤ p then p^(S q).factorization p else 1 := by
    apply Finset.prod_subset hsi
    intro q _ hq
    have hz : n.factorization q = 0 := by
      by_contra hne
      exact hq (Finsupp.mem_support_iff.mpr hne)
    simp [S,hz]
  rw [hfill, ← prod_filter, show I.filter (fun q => q ≤ p) = Ioc 2 p by
    ext q; simp [I]; omega,prod_pow_eq_pow_sum]
  have hfac := all_blocks ho h hP
  rw [← prod_Ioc_consecutive _ hp2.le hpP] at hfac
  rw [← hfac, Nat.factorization_mul (part_pos (by decide : 2 ≤ 2)).ne' (part_pos hp2.le).ne',
    Finsupp.add_apply, Nat.add_sub_cancel, Nat.factorization_prod
      (fun q hq => hS q (mem_Ioc.mpr ⟨(mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2.trans hpP⟩)),
    Finsupp.finsetSum_apply]

private theorem cost_bound {n P b m : ℕ} (ho : Odd n) (h : 1 < n)
    (hm : sigma 1 n = m*n) (hP : n.primeFactors.sup id = P)
    (hs : ∀ p ∈ (sigma 1 n).primeFactors, p ≤ P)
    (hb : (∏ p ∈ Ioc 2 P, p ^ ((sigma 1 n).factorization p -
       (∏ q ∈ Ioc p P, sigma 1 (q^n.factorization q)).factorization p)) = b) :
    3 ^ ((m^2+1)/2) ≤ 3^cardFactors m * b := by
  have hcap := count_bound n.primeFactors (fun _ => odd_prime ho)
  have ht := defect (C:=1) (D:=m) (L:=3) (E:=1) (by decide) ho h
    (by simpa using hm) (by decide) (by
      intro p hq
      have hf : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hq
      exact ⟨(odd_prime ho hq).1,by omega⟩)
  have hlt := ht.1
  rw [one_mul] at hlt
  have hu := lt_of_lt_of_le (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)) hcap
  rw [mul_pow] at hu
  have hl := Nat.lt_of_mul_lt_mul_right hu
  have hm1 := big_index h hm
  have hw := cost_total ho h hP hs hb
  rw [hm,cardFactors_mul (by omega : m ≠ 0) (by omega : n ≠ 0),add_comm (cardFactors m),
    pow_add,pow_add, mul_assoc] at hw
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega :
    (m^2+1)/2 ≤ n.primeFactors.card)) (Nat.le_of_mul_le_mul_left hw (by positivity))

/-- Exclude a fixed point of the descending scan with no odd charge. -/
def H1 : Prop :=
  ∀ b : ℕ, 1 < b → Odd b → ¬3 ∣ b →
  let P := b.primeFactors.sup id
  let f := fun s : ℕ × ℕ =>
    let p := s.1
    let e := b.factorization p + s.2.factorization p
    (p-1, s.2 * (∑ i ∈ range (e+1), p^i))
  let A := fun p : ℕ => (f^[P-p] (P,1)).2
  let m := 2^(A 2).factorization 2
  1 < m → m^2 < P → b*P ≤ A 2 →
  3 ^ ((m^2+1)/2) ≤ 3^cardFactors m * b →
  (∀ p ∈ (A 2).primeFactors, p ≤ P) →
  (∀ p ∈ b.primeFactors, ∃ q ∈ Ioc 2 P, q.Prime ∧ q < p ∧
    2 < Nat.gcd (b.factorization q + (A q).factorization q + 1) (p-1)) →
  (∏ p ∈ Ioc 2 P, p ^ ((A 2).factorization p - (A p).factorization p)) ≠ b

/-- Exclude a fixed point when a bounded odd charge must be paid in full. -/
def H2 : Prop :=
  ∀ b : ℕ, 1 < b → Odd b → ¬3 ∣ b →
  let P := b.primeFactors.sup id
  ∀ d : ℕ, 1 < d → Odd d → d^2 < P →
  let f := fun s : ℕ × ℕ =>
    let p := s.1
    let e := b.factorization p + s.2.factorization p - d.factorization p
    (p-1, s.2 * (∑ i ∈ range (e+1), p^i))
  let A := fun p : ℕ => (f^[P-p] (P,1)).2
  let m := d * 2^(A 2).factorization 2
  1 < m → m^2 < P → b*P ≤ A 2 →
  3 ^ ((m^2+1)/2) ≤ 3^cardFactors m * b →
  (∀ p ∈ (A 2).primeFactors, p ≤ P) →
  (∀ p ∈ Ioc 2 P, d.factorization p ≤ b.factorization p + (A p).factorization p) →
  (∀ p ∈ b.primeFactors, ∃ q ∈ Ioc 2 P, q.Prime ∧ q < p ∧
    2 < Nat.gcd (b.factorization q + (A q).factorization q - d.factorization q + 1) (p-1)) →
  (∏ p ∈ Ioc 2 P, p ^ ((A 2).factorization p - (A p).factorization p)) ≠ b

theorem main : H1 → H2 → OMA.R_oeis_a229088_R1.H1 := by
  intro u v n h ht
  rcases Nat.even_or_odd n with heven|ho
  · exact term_even h heven ht
  exfalso
  have hd := (odd_term ho).mp ht
  obtain ⟨m,hm⟩ := hd
  rw [mul_comm] at hm
  let P := n.primeFactors.sup id
  have hP : n.primeFactors.sup id = P := rfl
  have hP2 : 2 < P := (odd_prime ho (largest_mem h)).1
  let a := fun k : ℕ => ∏ q ∈ Ioc k P, sigma 1 (q^n.factorization q)
  let b := ∏ p ∈ Ioc 2 P, p ^ ((sigma 1 n).factorization p - (a p).factorization p)
  let d := m / 2^m.factorization 2
  obtain ⟨hb,hob,h3,hbP,hc⟩ := raw_input ho h hm hP
  obtain ⟨hd0,hod,hdm,hcap,he,hs⟩ := charge ho h hm hP
  have hh : ∀ p ∈ Ioc 2 P, b.factorization p + (a p).factorization p =
      n.factorization p + d.factorization p := fun p hp => (hc p hp).trans (he p hp)
  have hex : ∀ p ∈ Ioc 2 P, b.factorization p + (a p).factorization p -
      d.factorization p = n.factorization p := fun p hp => by
    rw [hh p hp,Nat.add_sub_cancel]
  have hc' : ∀ p ∈ b.primeFactors, b.factorization p + (a p).factorization p ≤
      (sigma 1 n).factorization p := by
    intro p hp
    apply le_of_eq
    apply hc p
    refine mem_Ioc.mpr ⟨(odd_prime hob hp).1,?_⟩
    exact le_trans (Finset.le_sup (f:=id) hp) hbP.le
  have hshrink := shrinks ho h hm hP hb hbP hc'
  have hsrc := source_at ho h hP hob hbP hc
  let f := fun s : ℕ × ℕ =>
    let p := s.1
    let e := b.factorization p + s.2.factorization p - d.factorization p
    (p-1, s.2 * (∑ i ∈ range (e+1), p^i))
  let A := fun p : ℕ => (f^[P-p] (P,1)).2
  have ha : ∀ p, 2 ≤ p → p ≤ P → A p = a p := by
    intro p hp hle
    have ht := descend (n:=n) (P:=P) (b:=b) (d:=d) hex (P-p) (by omega) hP2.le
    have hz := congrArg Prod.snd ht
    change A p = a (P-(P-p)) at hz
    rwa [Nat.sub_sub_self hle] at hz
  have hA : A 2 = sigma 1 n := (ha 2 le_rfl hP2.le).trans (all_blocks ho h hP)
  have hm' : d * 2^(A 2).factorization 2 = m := by
    have hno : ¬2 ∣ n := fun ht => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr ht)
    have hm0 := big_index h hm
    rw [hA,hm,Nat.factorization_mul (by omega : m ≠ 0) (by omega : n ≠ 0),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hno,add_zero,mul_comm d]
    exact Nat.ordProj_mul_ordCompl_eq_self m 2
  have h1 : 1 < d * 2^(A 2).factorization 2 := by rw [hm']; exact big_index h hm
  have h2 : (d * 2^(A 2).factorization 2)^2 < P := by rw [hA]; exact hcap
  have hsize : b*P ≤ A 2 := hA.symm ▸ hshrink.1
  have hcost : 3 ^ (((d * 2^(A 2).factorization 2)^2+1)/2) ≤
      3^cardFactors (d * 2^(A 2).factorization 2) * b := by
    rw [hm']
    exact cost_bound ho h hm hP hs rfl
  have hsmooth : ∀ p ∈ (A 2).primeFactors, p ≤ P := by rw [hA]; exact hs
  have hpay : ∀ p ∈ Ioc 2 P, d.factorization p ≤ b.factorization p + (A p).factorization p := by
    intro p hp
    obtain ⟨hlt,hle⟩ := mem_Ioc.mp hp
    rw [ha p hlt.le hle, hh p hp]
    exact Nat.le_add_left _ _
  have horders : ∀ p ∈ b.primeFactors, ∃ q ∈ Ioc 2 P, q.Prime ∧ q < p ∧
      2 < Nat.gcd (b.factorization q + (A q).factorization q - d.factorization q + 1) (p-1) := by
    intro p hp
    obtain ⟨q,hq,hqp,hlt,hg⟩ := hsrc p hp
    refine ⟨q,hq,hqp,hlt,?_⟩
    rw [ha q (mem_Ioc.mp hq).1.le (mem_Ioc.mp hq).2, hex q hq]
    exact hg
  have hreturn : (∏ p ∈ Ioc 2 P, p ^ ((A 2).factorization p - (A p).factorization p)) = b := by
    rw [hA]
    apply Finset.prod_congr rfl
    intro p hp
    rw [ha p (mem_Ioc.mp hp).1.le (mem_Ioc.mp hp).2]
  by_cases hd1 : d = 1
  · have hx := u b hb hob h3
    rw [show b.primeFactors.sup id = P from hbP] at hx
    simp only [A, f, hd1, Nat.factorization_one, Finsupp.zero_apply, Nat.sub_zero,
      one_mul] at h1 h2 hsize hcost hsmooth horders hreturn
    exact hx h1 h2 hsize hcost hsmooth horders hreturn
  · have hx := v b hb hob h3
    rw [show b.primeFactors.sup id = P from hbP] at hx
    have hd' : 0 < d := hd0
    have hdP : d^2 < P := by
      have hdle := Nat.le_of_dvd (show 0 < m by have := big_index h hm; omega) hdm
      exact lt_of_le_of_lt (Nat.pow_le_pow_left hdle 2) (multiplier_bound ho h hm)
    exact hx d (by omega) hod hdP h1 h2 hsize hcost hsmooth hpay horders hreturn

end OMA.R_oeis_a229088_R1_H1_R1
