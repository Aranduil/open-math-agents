import OMAStatements.S_oeis_a087711_c2

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A087711 with the correction confirmed by
-- https://oeis.org/A244446 and https://oeis.org/A244447.
-- The parity distinction below takes up the observation by @perturbedmuffin
-- on https://lefttosolve.com/p/oeis-a087711. The proof uses the identity
-- for the sum of totients over the divisors of a proper divisor.

namespace OMA.R_oeis_a087711_c2_R1

open Finset ArithmeticFunction

-- For small gaps the test may fail at these six pairs (n,x).
-- The proof below deals with each by a divisor or primality certificate.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 5171 → ∃ q : ℕ, q.Prime ∧ (q+2*n).Prime ∧
    ∀ x : ℕ, 1 ≤ x → x < q →
      (let b := ∑ d ∈ x.properDivisors, d
       (if 2 ∣ x then 2*b else b^2) < x+2*n) ∨
      (n,x) ∈ [(866,75),(2944,105),(2944,135),(2944,147),(4987,135),(5171,135)]

-- For every larger gap, find a prime pair beyond the divisor-sum threshold.
-- No totients or divisor sums at x+2*n occur in this hypothesis.
def H2 : Prop :=
  ∀ n : ℕ, 5171 < n → ∃ q : ℕ, q.Prime ∧ (q+2*n).Prime ∧
    ∀ x : ℕ, 1 ≤ x → x < q →
      let b := ∑ d ∈ x.properDivisors, d
      (if 2 ∣ x then 2*b else b^2) < x+2*n

theorem split_sigma (x : ℕ) (hx : 0 < x) :
    sigma 1 x = x + ∑ d ∈ x.properDivisors, d := by
  rw [sigma_one_apply, ← Nat.cons_self_properDivisors hx.ne', Finset.sum_cons]

theorem split_phi (x : ℕ) (hx : 0 < x) :
    x = x.totient + ∑ d ∈ x.properDivisors, d.totient := by
  have h := Nat.sum_totient x
  rw [← Nat.cons_self_properDivisors hx.ne', Finset.sum_cons] at h
  exact h.symm

theorem defect_bound (x : ℕ) (hx : 0 < x) :
    x ≤ x.totient + ∑ d ∈ x.properDivisors, d := by
  exact (split_phi x hx).trans_le (Nat.add_le_add_left
    (Finset.sum_le_sum fun d _ => Nat.totient_le d) _)

-- Every proper divisor d of x accounts for at least d missing totatives.
theorem defect_lower {x d : ℕ} (h : d ∣ x) (hlt : d < x) :
    x.totient + d ≤ x := by
  have hd : d ≠ 0 := by intro hd; subst d; simp at h; omega
  have sub : d.divisors ⊆ x.properDivisors := by
    intro t ht
    have htd := (Nat.mem_divisors.mp ht).1
    exact Nat.mem_properDivisors.mpr ⟨htd.trans h,(Nat.le_of_dvd (by omega) htd).trans_lt hlt⟩
  exact (Nat.add_le_add_left ((Nat.sum_totient d).symm.trans_le
    (Finset.sum_le_sum_of_subset sub)) x.totient).trans_eq (split_phi x (by omega)).symm

theorem prime_vals {x : ℕ} (hx : x.Prime) :
    x.totient+1 = x ∧ sigma 1 x = x+1 := by
  rw [Nat.totient_prime hx, split_sigma _ hx.pos, hx.sum_properDivisors]
  have := hx.two_le
  omega

theorem big_factor {x : ℕ} (hx : 1 < x) (hn : ¬ x.Prime) :
    ∃ d : ℕ, d ∣ x ∧ d < x ∧ 2 ≤ d ∧ x ≤ d^2 := by
  have h := (Nat.minFac_prime (show x ≠ 1 by omega)).two_le
  have hd := Nat.minFac_le_div (by omega : 0 < x) hn
  refine ⟨x / x.minFac,Nat.div_dvd_of_dvd (Nat.minFac_dvd _),
      Nat.div_lt_self (by omega) h, h.trans hd, ?_⟩
  rw [sq]
  exact (Nat.div_mul_cancel (Nat.minFac_dvd x)).symm.trans_le (Nat.mul_le_mul_left _ hd)

-- All three collisions force the totient defect of y below the same ceiling.
theorem collision_bound {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (e : x.totient + sigma 1 y = x+y ∨
      y.totient + sigma 1 x = x+y ∨
      x.totient + sigma 1 y = y.totient + sigma 1 x) :
    y ≤ y.totient + ∑ d ∈ x.properDivisors, d := by
  have h1 := split_sigma x hx
  have h2 := split_sigma y hy
  have h3 := defect_bound x hx
  have h4 := defect_bound y hy
  omega

theorem pair_of_prime_right {x y : ℕ} (hx : 0 < x) (hy : y.Prime)
    (e : x.totient + sigma 1 y = x+y ∨
      y.totient + sigma 1 x = x+y ∨
      x.totient + sigma 1 y = y.totient + sigma 1 x) : x.Prime := by
  obtain ⟨h1,h2⟩ := prime_vals hy
  have h3 := split_sigma x hx
  have h4 := defect_bound x hx
  by_contra hn
  by_cases he : x = 1
  · subst x
    rw [Nat.totient_one, sigma_one] at e
    omega
  obtain ⟨d,hd,hl,h2d,_⟩ := big_factor (by omega : 1 < x) hn
  have := defect_lower hd hl
  omega

theorem square_or_linear {x y : ℕ} (hy : 1 < y) (hpar : 2 ∣ x → 2 ∣ y)
    (h : y ≤ y.totient + ∑ d ∈ x.properDivisors, d) (hn : ¬ y.Prime) :
    let b := ∑ d ∈ x.properDivisors, d
    y ≤ if 2 ∣ x then 2*b else b^2 := by
  dsimp only
  split
  next hx =>
    have hg := hpar hx
    have e := defect_lower (Nat.div_dvd_of_dvd hg) (Nat.div_lt_self (by omega) (by decide))
    omega
  next =>
    obtain ⟨d,hd,hl,_,hs⟩ := big_factor hy hn
    have := defect_lower hd hl
    exact hs.trans (Nat.pow_le_pow_left (by omega) _)

theorem large_proper {x y : ℕ} (d : ℕ) (hd : d ∣ y) (hl : d < y)
    (hb : (∑ a ∈ x.properDivisors, a) < d) :
    ¬ y ≤ y.totient + ∑ a ∈ x.properDivisors, a := by
  have := defect_lower hd hl
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem exceptional {n x : ℕ}
    (hs : (n,x) ∈ [(866,75),(2944,105),(2944,135),(2944,147),(4987,135),(5171,135)])
    (h : x+2*n ≤ (x+2*n).totient + ∑ d ∈ x.properDivisors, d) :
    (x+2*n).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact absurd h (large_proper 139 (by decide) (by decide) (by decide +kernel))
  · exact absurd h (large_proper 461 (by decide) (by decide) (by decide +kernel))
  · exact absurd h (large_proper 317 (by decide) (by decide) (by decide +kernel))
  · exact absurd h (large_proper 1207 (by decide) (by decide) (by decide +kernel))
  · exact absurd h (large_proper 919 (by decide) (by decide) (by decide +kernel))
  · norm_num1

theorem short_pair {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) (hr : (q+2*n).Prime)
    (hs : ∀ x : ℕ, 1 ≤ x → x < q →
      (let b := ∑ d ∈ x.properDivisors, d
       (if 2 ∣ x then 2*b else b^2) < x+2*n) ∨
      (n,x) ∈ [(866,75),(2944,105),(2944,135),(2944,147),(4987,135),(5171,135)]) :
    ∃ m : ℕ,
      IsLeast {k : ℕ | n < k ∧ (k - n).Prime ∧ (k + n).Prime} m ∧
      IsLeast {k : ℕ | n < k ∧
        Nat.totient (k - n) + ArithmeticFunction.sigma 1 (k + n) = 2 * k} m ∧
      IsLeast {k : ℕ | n < k ∧
        Nat.totient (k + n) + ArithmeticFunction.sigma 1 (k - n) = 2 * k} m ∧
      IsLeast {k : ℕ | n < k ∧
        Nat.totient (k - n) + ArithmeticFunction.sigma 1 (k + n) =
          Nat.totient (k + n) + ArithmeticFunction.sigma 1 (k - n)} m := by
  have ex : ∃ k : ℕ, n < k ∧ (k-n).Prime ∧ (k+n).Prime := by
    have := hq.pos
    refine ⟨q+n, by omega, by simpa, ?_⟩
    rwa [show q+n+n=q+2*n by omega]
  let m := Nat.find ex
  obtain ⟨hm,h1,h2⟩ := Nat.find_spec ex
  change n < m at hm
  change (m-n).Prime at h1
  change (m+n).Prime at h2
  have least (t : ℕ) (h : n < t) (hx : (t-n).Prime) (hy : (t+n).Prime) : m ≤ t :=
    Nat.find_min' ex ⟨h,hx,hy⟩
  have hmq : m ≤ q+n := by
    have := hq.pos
    exact least _ (by omega) (by simpa) (by rwa [show q+n+n=q+2*n by omega])
  have bound (t : ℕ) (ht : n < t)
      (he : (t-n).totient + sigma 1 (t+n) = 2*t ∨
        (t+n).totient + sigma 1 (t-n) = 2*t ∨
        (t-n).totient + sigma 1 (t+n) = (t+n).totient + sigma 1 (t-n)) :
      m ≤ t := by
    by_contra! hlt
    rw [show 2*t=t-n+(t+n) by omega] at he
    have col := collision_bound (by omega : 0 < t-n) (by omega : 0 < t+n) he
    have hp : (t+n).Prime := by
      have e : t-n+2*n=t+n := by omega
      rcases hs (t-n) (by omega) (by omega) with h | h
      · by_contra hnp
        have k := square_or_linear (by omega : 1 < t+n) (by omega : 2 ∣ t-n → 2 ∣ t+n) col hnp
        rw [e] at h
        exact (not_lt_of_ge k) h
      · rw [← e] at col ⊢
        exact exceptional h col
    exact hlt.not_ge (least _ ht (pair_of_prime_right (by omega) hp he) hp)
  obtain ⟨h3,h4⟩ := prime_vals h1
  obtain ⟨h5,h6⟩ := prime_vals h2
  refine ⟨m, ⟨⟨hm,h1,h2⟩,fun t h => least t h.1 h.2.1 h.2.2⟩, ?_, ?_, ?_⟩
  · exact ⟨⟨hm,by omega⟩,fun t h => bound t h.1 (.inl h.2)⟩
  · exact ⟨⟨hm,by omega⟩,fun t h => bound t h.1 (.inr (.inl h.2))⟩
  · exact ⟨⟨hm,by omega⟩,fun t h => bound t h.1 (.inr (.inr h.2))⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087711_c2.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5171
  · obtain ⟨q,hq,hr,hs⟩ := h1 n hn h
    exact short_pair hn hq hr hs
  · obtain ⟨q,hq,hr,hs⟩ := h2 n (by omega)
    exact short_pair hn hq hr (fun x hx ht => Or.inl (hs x hx ht))

end OMA.R_oeis_a087711_c2_R1
