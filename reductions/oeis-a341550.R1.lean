import OMAStatements.S_oeis_a341550

-- Reduction oeis-a341550.R1 of A341550: Primes of the form prime(i)*prime(i+1)+2*prime(i+2).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a341550_R1

open Nat Finset

-- Keep F = pq + 2r when every prime factor exceeds its sixth root.
-- Write R for the number retained. Let T count incidences with a prime d
-- below r - sqrt(r), and J count ordered pairs of distinct prime divisors
-- below p^(4/5). We prove 5R + J ≤ 5T + 5Z, where Z counts prime outputs.
-- The two estimates concern different moduli. A semiprime contributes at
-- most one to T, and every positive contribution to J comes from a composite.

-- Bound the excess 8T - 9R above by a constant over all prefixes.
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let f := fun i : ℕ => p i * p (i+1) + 2 * p (i+2)
  ∃ C : ℕ, ∀ n : ℕ,
    let s := (Finset.Icc 1 n).filter fun i => f i < (f i).minFac ^ 6
    let t := fun i => ((Finset.range (p (i+2))).filter fun d =>
      d.Prime ∧ p (i+2) < (p (i+2) - d)^2 ∧ d ∣ f i).card
    8 * (∑ i ∈ s, t i) ≤ 9 * s.card + C

-- Show that 8J - 5R is unbounded above along some prefixes.
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let f := fun i : ℕ => p i * p (i+1) + 2 * p (i+2)
  ∀ B : ℕ, ∃ n : ℕ,
    let s := (Finset.Icc 1 n).filter fun i => f i < (f i).minFac ^ 6
    let a := fun i => (Finset.range (p i)).filter fun d => d.Prime ∧ d^5 < (p i)^4
    let j := fun i => ((a i).offDiag.filter fun z => z.1 * z.2 ∣ f i).card
    5 * s.card + B < 8 * (∑ i ∈ s, j i)

lemma growth (p : ℕ → ℕ) (pm : StrictMono p) :
    StrictMono fun i : ℕ => p i * p (i+1) + 2 * p (i+2) := by
  intro i j h
  exact Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul (pm h).le (pm (Nat.add_lt_add_right h 1)).le)
    (Nat.mul_lt_mul_of_pos_left (pm (Nat.add_lt_add_right h 2)) (by decide))

lemma below_square {p q r : ℕ} (hp : 0 < p) (h₁ : p < q) (h₂ : q < r) : p*q+2*r < r*r := by
  have h₃ : p + 2 ≤ r := by omega
  nlinarith [Nat.mul_le_mul_right r h₃, Nat.mul_lt_mul_of_pos_left h₂ hp]

lemma exclude_input {d e r : ℕ} (hd : Nat.Prime d) (hr : Nat.Prime r)
    (h₂ : 2 < d) (hdr : d < r) : ¬ d ∣ d*e + 2*r := by
  intro h
  have h' := (Nat.dvd_add_iff_right (dvd_mul_right d e)).mpr h
  rcases hd.dvd_mul.mp h' with h2 | h3
  · exact (not_le.mpr h₂) (Nat.le_of_dvd (by decide) h2)
  · exact hdr.ne ((prime_dvd_prime_iff_eq hd hr).mp h3)

-- Subtract multiples of d. The positive residual expression is at least d if
-- d divides F, which excludes an interval of divisors just below r.
lemma near_edge {p q r d : ℕ} (hd : d < p) (hpq : p < q) (hqr : q + 2 ≤ r)
    (hv : d ∣ p*q+2*r) : r < (r-d)^2 := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hd.le
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (hd.trans hpq).le
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show d+3 ≤ r by omega)
  have he : p*q+2*r = d*(d+a+b+2)+ (a*b+2*(c+3)) := by
    rw [ha, hb, hc]
    ring
  rw [he] at hv
  have hv' := (Nat.dvd_add_iff_right (dvd_mul_right d (d+a+b+2))).mpr hv
  have hle := Nat.le_of_dvd (show 0 < a*b+2*(c+3) by omega) hv'
  have hbound := Nat.mul_le_mul (show a ≤ c by omega) (show b ≤ c+1 by omega)
  rw [show r-d = c+3 by omega]
  nlinarith [show 0 < c by omega]

lemma odd_prime_gap {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq₂ : 2 < q) (hqr : q < r) :
    q + 2 ≤ r := by
  have ho := hq.eq_two_or_odd.resolve_left hq₂.ne'
  have ho' := hr.eq_two_or_odd.resolve_left (by omega)
  omega

-- The first prime after p is q and the next is r. Since F < r^2,
-- a least prime factor of a composite cannot skip over both of them.
lemma small_factor {i : ℕ} (hi : 0 < i) :
    let P := Nat.nth Nat.Prime
    let F := fun j : ℕ => P j * P (j+1) + 2 * P (j+2)
    ¬ (F i).Prime → (F i).minFac < P i := by
  intro P F hc
  have pm : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pp (j : ℕ) : (P j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have h₀ : 2 < P i := Nat.nth_prime_zero_eq_two ▸ pm hi
  have h₁ : P i < P (i+1) := pm (by omega)
  have h₂ : P (i+1) < P (i+2) := pm (by omega)
  have hf : P (i+2) < F i := by unfold F; omega
  have hm := Nat.minFac_prime (show F i ≠ 1 by omega)
  have hdiv := Nat.minFac_dvd (F i)
  have hr : (F i).minFac < P (i+2) := by
    have hs : F i < P (i+2)*P (i+2) := below_square (pp i).pos h₁ h₂
    have hle := Nat.minFac_sq_le_self (show 0 < F i by omega) hc
    rw [pow_two] at hle
    by_contra! h
    exact hs.not_ge ((Nat.mul_le_mul h h).trans hle)
  have hq : (F i).minFac < P (i+1) := by
    refine lt_of_le_of_ne (le_nth_of_lt_nth_succ (p := Nat.Prime) (k := i+1) hr hm) ?_
    intro heq
    rw [heq] at hdiv
    unfold F at hdiv
    rw [mul_comm (P i)] at hdiv
    exact exclude_input (pp (i+1)) (pp (i+2)) (by omega) h₂ hdiv
  refine lt_of_le_of_ne (le_nth_of_lt_nth_succ (p := Nat.Prime) (k := i) hq hm) ?_
  intro heq
  rw [heq] at hdiv
  exact exclude_input (pp i) (pp (i+2)) h₀ (h₁.trans h₂) hdiv

lemma at_most_five {n : ℕ} (hn : 1 < n) (hy : n < n.minFac ^ 6) :
    n.primeFactors.card ≤ 5 := by
  have hp : 0 < n := by omega
  have hm := Nat.minFac_prime hn.ne'
  have hlow : ∀ d ∈ n.primeFactors, n.minFac ≤ d := by
    intro d hd
    obtain ⟨hdp, hdv, _⟩ := Nat.mem_primeFactors.mp hd
    exact Nat.minFac_le_of_dvd hdp.two_le hdv
  have hb : n.minFac ^ n.primeFactors.card ≤ ∏ d ∈ n.primeFactors, d := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' hlow
  have hu := Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd n)
  by_contra! h
  exact hy.not_ge ((Nat.pow_le_pow_right hm.pos h).trans (hb.trans hu))

lemma shorter {p d : ℕ} (hp : 0 < p) (hd : d^5 < p^4) : d < p := by
  by_contra! h
  exact hd.not_ge ((Nat.pow_le_pow_right hp (by decide : 4 ≤ 5)).trans
    (Nat.pow_le_pow_left h 5))

lemma pair_count {n p : ℕ} (hn : 1 < n) (hp : 0 < p) :
    let a := (Finset.range p).filter fun d => d.Prime ∧ d^5 < p^4
    let u := n.primeFactors.filter fun d => d^5 < p^4
    (a.offDiag.filter fun z => z.1 * z.2 ∣ n).card = u.card * (u.card - 1) := by
  intro a u
  have he : (a.offDiag.filter fun z => z.1 * z.2 ∣ n) = u.offDiag := by
    ext z
    simp only [a, u, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨_, hd, hds⟩, ⟨_, he, hes⟩, hne⟩, hm⟩
      exact ⟨⟨⟨hd, dvd_of_mul_right_dvd hm, by omega⟩, hds⟩,
        ⟨⟨he, dvd_of_mul_left_dvd hm, by omega⟩, hes⟩, hne⟩
    · rintro ⟨⟨⟨hd, hdv, _⟩, hds⟩, ⟨⟨he, hev, _⟩, hes⟩, hne⟩
      exact ⟨⟨⟨shorter hp hds, hd, hds⟩, ⟨shorter hp hes, he, hes⟩, hne⟩,
        ((Nat.coprime_primes hd he).mpr hne).mul_dvd_of_dvd_of_dvd hdv hev⟩
  rw [he, Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]

-- A composite accounts for at least one incidence. The remaining
-- incidences pay for its ordered pairs, with at most five choices per term.
lemma moment_bound {t u : ℕ} (h : u ≤ t) (h₅ : t ≤ 5) (ht : 1 ≤ t) :
    5 + u*(u-1) ≤ 5*t := by
  have h₁ : u - 1 ≤ t - 1 := by omega
  have h₂ := Nat.mul_le_mul (h.trans h₅) h₁
  omega

lemma local_sieve {n p : ℕ} (hn : 1 < n) (hp : 0 < p) (hy : n < n.minFac ^ 6)
    (hs : ¬n.Prime → n.minFac < p) :
    let t := (n.primeFactors.filter fun d => d < p).card
    let u := (n.primeFactors.filter fun d => d^5 < p^4).card
    5 + u*(u-1) ≤ 5*t + 5*(if n.Prime then 1 else 0) := by
  intro t u
  have h₅ : t ≤ 5 := (Finset.card_filter_le _ _).trans (at_most_five hn hy)
  have hu : u ≤ t := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hm, ?_⟩
    exact shorter hp hd
  by_cases ht : 1 ≤ t
  · exact (moment_bound hu h₅ ht).trans (Nat.le_add_right _ _)
  have hz : u = 0 := by omega
  have hpr : n.Prime := by
    by_contra hc
    have hm : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn.ne', Nat.minFac_dvd _, by omega⟩
    exact ht (Finset.card_pos.mpr ⟨n.minFac, Finset.mem_filter.mpr ⟨hm, hs hc⟩⟩)
  simp [hz, hpr]

lemma global_sieve (f p : ℕ → ℕ) (s : Finset ℕ)
    (hn : ∀ i ∈ s, 1 < f i) (hp : ∀ i ∈ s, 0 < p i)
    (hy : ∀ i ∈ s, f i < (f i).minFac ^ 6)
    (hs : ∀ i ∈ s, ¬(f i).Prime → (f i).minFac < p i) :
    let t := fun i => ((f i).primeFactors.filter fun d => d < p i).card
    let u := fun i => ((f i).primeFactors.filter fun d => d^5 < (p i)^4).card
    5*s.card + (∑ i ∈ s, u i * (u i - 1)) ≤
      5*(∑ i ∈ s, t i) + 5*(s.filter fun i => (f i).Prime).card := by
  intro t u
  have h := Finset.sum_le_sum (s := s)
    (fun i hi => local_sieve (hn i hi) (hp i hi) (hy i hi) (hs i hi))
  simpa only [sum_add_distrib, ← Finset.mul_sum, sum_boole, sum_const, smul_eq_mul,
    Nat.cast_id, mul_comm s.card] using h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341550.main := by
  intro h₁ h₂
  let p := Nat.nth Nat.Prime
  let f := fun i : ℕ => p i * p (i+1) + 2 * p (i+2)
  have hp (i : ℕ) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hf (i : ℕ) : 1 < f i := by
    have := (hp (i+2)).pos
    unfold f
    omega
  have hmono : StrictMono f := growth p (Nat.nth_strictMono Nat.infinite_setOfPred_prime)
  obtain ⟨C, hC⟩ := h₁
  apply Set.infinite_iff_exists_gt.mpr
  intro M
  obtain ⟨n, hn⟩ := h₂ (40 * (M+1) + 5*C)
  let s := (Finset.Icc 1 n).filter fun i => f i < (f i).minFac ^ 6
  let t := fun i => ((f i).primeFactors.filter fun d => d < p i).card
  let u := fun i => ((f i).primeFactors.filter fun d => d^5 < (p i)^4).card
  let a := s.filter fun i => (f i).Prime
  have hbound : 8 * (∑ i ∈ s, ((Finset.range (p (i+2))).filter fun d =>
      d.Prime ∧ p (i+2) < (p (i+2) - d)^2 ∧ d ∣ f i).card) ≤ 9 * s.card + C := hC n
  have ht : 8 * (∑ i ∈ s, t i) ≤ 9 * s.card + C := by
    refine le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)) hbound
    intro i _
    have pm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hpq : p i < p (i+1) := pm (by omega)
    have hqr : p (i+1) < p (i+2) := pm (by omega)
    have hg := odd_prime_gap (hp (i+1)) (hp (i+2)) ((hp i).two_le.trans_lt hpq) hqr
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdp, hdv, _⟩ := Nat.mem_primeFactors.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt.trans (hpq.trans hqr)),
      hdp, near_edge hlt hpq hg hdv, hdv⟩
  have hu : 5 * s.card + (40 * (M+1) + 5*C) < 8 * (∑ i ∈ s, u i * (u i - 1)) := by
    let b := fun i => (Finset.range (p i)).filter fun d => d.Prime ∧ d^5 < (p i)^4
    let j := fun i => ((b i).offDiag.filter fun z => z.1 * z.2 ∣ f i).card
    have he : (∑ i ∈ s, u i * (u i - 1)) = ∑ i ∈ s, j i :=
      Finset.sum_congr rfl fun i _ => (pair_count (hf i) (hp i).pos).symm
    rw [he]
    exact hn
  have hsum : 5*s.card + (∑ i ∈ s, u i * (u i - 1)) ≤
      5*(∑ i ∈ s, t i) + 5*a.card :=
    global_sieve f p s (fun i _ => hf i) (fun i _ => (hp i).pos)
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h => small_factor (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1)
  -- Combining the estimates gives 40 times the prime count above 40(M+1).
  have ha : M+1 < a.card := by omega
  by_contra! h
  have hsub : a.image f ⊆ Finset.range (M+1) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hmem : (f i).Prime := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h (f i) ⟨hmem, i, rfl⟩))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective a hmono.injective, Finset.card_range] at hle
  exact ha.not_ge hle

end OMA.R_oeis_a341550_R1
