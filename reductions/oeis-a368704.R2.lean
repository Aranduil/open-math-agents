import OMAStatements.S_oeis_a368704

-- Credit: @er3s56
-- Source: https://oeis.org/A368704
namespace OMA.R_oeis_a368704_R2
open OMA.S_oeis_a368704

-- Enlarge the summation set, then distribute the multiplicities in a product.
private theorem extend_sum {m : ℕ} (hm : 0 < m) (S : Finset ℕ) (hs : m.primeFactors ⊆ S) :
    arithDer m = ∑ p ∈ S, m / p * m.factorization p := by
  have h : arithDer m = ∑ p ∈ m.primeFactors, m / p * m.factorization p := by
    by_cases hc : m ≤ 1
    · have he : m = 1 := by omega
      simp [he, arithDer]
    · rw [arithDer, if_neg hc]
  rw [h]
  apply Finset.sum_subset hs
  intro p _ hout
  by_cases hp : p.Prime
  · have hd : ¬ p ∣ m := fun hd => hout (Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.mul_zero]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.mul_zero]

private theorem scale_term (m n p : ℕ) :
    m * n / p * n.factorization p = m * (n / p * n.factorization p) := by
  by_cases hd : p ∣ n
  · rw [Nat.mul_div_assoc m hd, Nat.mul_assoc]
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

private theorem leibniz {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    arithDer (m * n) = arithDer m * n + m * arithDer n := by
  let S := m.primeFactors ∪ n.primeFactors
  rw [extend_sum (Nat.mul_pos hm hn) S (Nat.primeFactors_mul hm.ne' hn.ne').subset,
    extend_sum hm S Finset.subset_union_left, extend_sum hn S Finset.subset_union_right,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply, Nat.mul_add, scale_term m n p,
    Nat.mul_comm m n, scale_term n m p, Nat.mul_comm n (_ * _)]

private theorem on_prime {p : ℕ} (hp : p.Prime) : arithDer p = 1 := by
  rw [arithDer, if_neg hp.one_lt.not_ge, hp.primeFactors, Finset.sum_singleton,
    hp.factorization_self, Nat.div_self hp.pos, Nat.mul_one]

private theorem on_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    arithDer (p * q) = p + q := by
  rw [leibniz hp.pos hq.pos, on_prime hp, on_prime hq, one_mul, mul_one, add_comm]

private theorem der_pos {k : ℕ} (hk : 1 < k) : 0 < arithDer k := by
  obtain ⟨p, hp, r, hr⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hrp : 0 < r := Nat.pos_of_dvd_of_pos (show r ∣ k from ⟨p, hr.trans (Nat.mul_comm _ _)⟩)
    (by omega)
  rw [hr, leibniz hp.pos hrp, on_prime hp, one_mul]
  omega

private theorem peel {k : ℕ} (hk : 1 < k) (hc : ¬ k.Prime) :
    ∃ p r : ℕ, p.Prime ∧ 1 < r ∧ k = p * r := by
  obtain ⟨p, hp, r, hr⟩ := Nat.exists_prime_and_dvd hk.ne'
  refine ⟨p, r, hp, ?_, hr⟩
  by_contra! h
  interval_cases r
  · simp at hr
    omega
  · rw [mul_one] at hr
    exact hc (hr.symm ▸ hp)

-- For any product of four nonunits x, the four terms of its derivative
-- dominate the four triple products. Their geometric mean is x^(3/4).
private theorem four_amgm (a b c d : ℕ) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have two : ∀ x y : ℕ, 4 * (x * y) ≤ (x + y) ^ 2 := by
    intro x y
    rcases le_total x y with h | h
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  calc
    _ = 16 * ((4 * (a * b)) * (4 * (c * d))) := by ring
    _ ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (two a b) (two c d))
    _ = (4 * ((a + b) * (c + d))) ^ 2 := by ring
    _ ≤ ((a + b + (c + d)) ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (two (a + b) (c + d)) 2
    _ = _ := by ring

private theorem four_bound {r s t u : ℕ} (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hu : 1 < u) :
    256 * (r * (s * (t * u))) ^ 3 ≤ arithDer (r * (s * (t * u))) ^ 4 := by
  have hu0 : 0 < u := by omega
  have htu := Nat.mul_pos ht.pos hu0
  have hsum : s * t * u + r * t * u + r * s * u + r * s * t ≤
      arithDer (r * (s * (t * u))) := by
    rw [leibniz hr.pos (Nat.mul_pos hs.pos htu), leibniz hs.pos htu, leibniz ht.pos hu0,
      on_prime hr, on_prime hs, on_prime ht]
    calc
      _ = 1 * (s * (t * u)) + r * (1 * (t * u) + s * (1 * u + t * 1)) := by ring
      _ ≤ _ := by gcongr; exact der_pos hu
  calc
    _ = 256 * ((s * t * u) * (r * t * u) * (r * s * u) * (r * s * t)) := by ring
    _ ≤ _ := (four_amgm _ _ _ _).trans (Nat.pow_le_pow_left hsum 4)

private theorem pair_mono {a b p q : ℕ} (h : a + b ≤ p + q) (ha : a ≤ p) (hp : p ≤ q) :
    a * b ≤ p * q := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hb : b ≤ x + q := by omega
  exact (Nat.mul_le_mul_left a hb).trans (by nlinarith [Nat.mul_le_mul_right x hp])

private theorem even_small {k p q : ℕ} (hk : 1 < k) (he : Even k)
    (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) (h : arithDer k = p + q) :
    k ≤ p * q := by
  obtain ⟨r, hr⟩ := even_iff_two_dvd.mp he
  have hr1 : 1 < r := by
    by_contra! h'
    interval_cases r
    · omega
    · rw [hr, mul_one, on_prime Nat.prime_two] at h
      have := hq.two_le
      omega
  rw [hr, leibniz (by decide) (by omega), on_prime Nat.prime_two, one_mul] at h
  rw [hr]
  have := der_pos hr1
  exact pair_mono (by omega) hp.two_le hle

-- With an even derivative, the odd three-prime case is impossible.
private theorem odd_cases {k : ℕ} (hk : 1 < k) (hn : Odd k)
    (h : Even (arithDer k)) :
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ k = r * s) ∨
      256 * k ^ 3 ≤ arithDer k ^ 4 := by
  have hnp : ¬ k.Prime := by
    intro hp
    rw [on_prime hp] at h
    exact (Nat.not_even_iff_odd.mpr (by decide : Odd (1 : ℕ))) h
  obtain ⟨r, u, hr, hu, rfl⟩ := peel hk hnp
  by_cases hpu : u.Prime
  · exact Or.inl ⟨r, u, hr, hpu, rfl⟩
  right
  obtain ⟨s, v, hs, hv, rfl⟩ := peel hu hpu
  by_cases hpv : v.Prime
  · rw [Nat.odd_mul, Nat.odd_mul] at hn
    rw [leibniz hr.pos (Nat.mul_pos hs.pos hpv.pos), on_prime hr, one_mul,
      on_pair hs hpv] at h
    have he : Even (r * (s + v)) := Even.mul_left (hn.2.1.add_odd hn.2.2) _
    exact ((Nat.not_even_iff_odd.mpr ((hn.2.1.mul hn.2.2).add_even he)) h).elim
  obtain ⟨t, w, ht, hw, rfl⟩ := peel hv hpv
  exact four_bound hr hs ht hw

-- The criterion applies to any even target with a sufficiently balanced pair.
private theorem maximal_preimage {P p q : ℕ} (hP : Even P)
    (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) (he : p + q = P)
    (hmax : ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r + s = P → r ≤ p)
    (hbound : P ^ 4 ≤ 256 * (p * q) ^ 3) :
    IsGreatest {k : ℕ | arithDer k = P} (p * q) := by
  refine ⟨(on_pair hp hq).trans he, ?_⟩
  intro k hk
  change arithDer k = P at hk
  have hk1 : 1 < k := by
    by_contra! h
    rw [arithDer, if_pos h] at hk
    have := hp.two_le
    omega
  by_cases heven : Even k
  · exact even_small hk1 heven hp hq hle (hk.trans he.symm)
  rcases odd_cases hk1 (Nat.not_even_iff_odd.mp heven) (hk.symm ▸ hP) with
      ⟨r, s, hr, hs, rfl⟩ | h4
  · have hrs := (on_pair hr hs).symm.trans hk
    rcases le_total r s with hrs' | hsr
    · exact pair_mono (hrs.trans he.symm).le (hmax _ _ hr hs hrs' hrs) hle
    · have he' := (Nat.add_comm s r).trans hrs
      rw [Nat.mul_comm]
      exact pair_mono (he'.trans he.symm).le (hmax _ _ hs hr hsr he') hle
  · rw [hk] at h4
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
      (Nat.le_of_mul_le_mul_left (h4.trans hbound) (by decide))

private theorem maximize {P : ℕ}
    (hex : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = P) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = P ∧
      ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r + s = P → r ≤ p := by
  let S := (Finset.range (P + 1)).filter
    (fun p => p.Prime ∧ (P - p).Prime ∧ p ≤ P - p)
  have mem : ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → p + q = P → p ∈ S := by
    intro p q hp hq hle he
    apply Finset.mem_filter.mpr
    rw [show P - p = q by omega]
    exact ⟨Finset.mem_range.mpr (by omega), hp, hq, hle⟩
  obtain ⟨u, v, hu, hv, huv, he⟩ := hex
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S id ⟨u, mem _ _ hu hv huv he⟩
  obtain ⟨hp', hq, hle⟩ := (Finset.mem_filter.mp hp).2
  exact ⟨p, P - p, hp', hq, hle, by omega,
    fun r s hr hs hrs heq => hmax r (mem _ s hr hs hrs heq)⟩

private theorem primorial_even {n : ℕ} (hn : 0 < n) : Even (primorial' n) := by
  apply even_iff_two_dvd.mpr
  have h := Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime i) (Finset.mem_range.mpr hn)
  rw [Nat.nth_prime_zero_eq_two] at h
  exact h

private theorem pair_conclusion {n p q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) (he : p + q = primorial' n)
    (hmax : ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r + s = primorial' n → r ≤ p)
    (hbound : primorial' n ^ 4 ≤ 256 * (p * q) ^ 3) :
    (∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r + s = primorial' n → q - p ≤ s - r) ∧
    a n = p * q := by
  refine ⟨?_, (maximal_preimage (primorial_even hn) hp hq hle he hmax hbound).csSup_eq⟩
  intro r s hr hs hrs heq
  have := hmax r s hr hs hrs heq
  omega

-- Exact modular powering by squaring; the kernel checks all the concrete residues.
private theorem lucas_list (n a t : ℕ) (qs : List ℕ)
    (hprod : qs.prod = n - 1)
    (hpr : ∀ q ∈ qs, Nat.Prime q)
    (hcheck :
      let step : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x =>
        (x.1 * x.1 % n, x.2.1 / 2,
         if x.2.1 % 2 = 0 then x.2.2 else x.2.2 * x.1 % n)
      let out := fun e : ℕ => (step^[t] (a, e, 1)).2
      out (n - 1) = (0, 1) ∧ qs.all (fun q =>
        let y := out ((n - 1) / q)
        y.1 == 0 && y.2 % n != 1 % n) = true) :
    n.Prime := by
  let step : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x =>
    (x.1 * x.1 % n, x.2.1 / 2,
     if x.2.1 % 2 = 0 then x.2.2 else x.2.2 * x.1 % n)
  let out := fun e : ℕ => (step^[t] (a, e, 1)).2
  have inv (i b e c : ℕ) :
      let x := step^[i] (b, e, c)
      (↑x.2.2 : ZMod n) * (↑x.1 : ZMod n) ^ x.2.1 =
      (↑c : ZMod n) * (↑b : ZMod n) ^ e := by
    induction i generalizing b e c with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      dsimp only [step]
      rw [ih]
      rw [ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
      split
      next h => rw [show 2 * (e / 2) = e by omega]
      next h =>
        rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
  have value (e : ℕ) (h : (out e).1 = 0) : (↑a : ZMod n) ^ e = ↑(out e).2 := by
    have he := inv t a e 1
    dsimp only at he
    change (step^[t] (a, e, 1)).2.1 = 0 at h
    rw [h, pow_zero, mul_one, Nat.cast_one, one_mul] at he
    exact he.symm
  obtain ⟨h1, hs⟩ := hcheck
  change out (n - 1) = (0, 1) at h1
  refine lucas_primality n ↑a ?_ ?_
  · rw [value _ (by rw [h1]), h1]
    exact Nat.cast_one
  intro q hq hd
  have mem : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → q ∣ l.prod → q ∈ l := by
    intro l
    induction l with
    | nil => simpa using hq.not_dvd_one
    | cons b l ih =>
      intro hp hd'
      rw [List.prod_cons, hq.dvd_mul] at hd'
      rcases hd' with h | h
      · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hp b (by simp))).mp h))
      · exact List.mem_cons.mpr (.inr (ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) h))
  rw [← hprod] at hd
  have he := List.all_eq_true.mp hs q (mem qs hpr hd)
  change ((out ((n - 1) / q)).1 == 0 && (out ((n - 1) / q)).2 % n != 1 % n) = true at he
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at he
  rw [value _ he.1, ← Nat.cast_one (R := ZMod n)]
  exact fun h => he.2 ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h)

private theorem cert1129 : Nat.Prime 1129 := by
  apply lucas_list 1129 11 11 [2, 2, 2, 3, 47] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert1181 : Nat.Prime 1181 := by
  apply lucas_list 1181 7 11 [2, 2, 5, 59] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert15013 : Nat.Prime 15013 := by
  apply lucas_list 15013 2 14 [2, 2, 3, 3, 3, 139] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert1877 : Nat.Prime 1877 := by
  apply lucas_list 1877 2 11 [2, 2, 7, 67] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert15017 : Nat.Prime 15017 := by
  apply lucas_list 15017 3 14 [2, 2, 2, 1877] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert1877
      | decide +kernel
  · decide +kernel

private theorem cert1021 : Nat.Prime 1021 := by
  apply lucas_list 1021 10 10 [2, 2, 3, 5, 17] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert255251 : Nat.Prime 255251 := by
  apply lucas_list 255251 2 18 [2, 5, 5, 5, 1021] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert1021
      | decide +kernel
  · decide +kernel

private theorem cert255259 : Nat.Prime 255259 := by
  apply lucas_list 255259 2 18 [2, 3, 3, 3, 29, 163] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert269429 : Nat.Prime 269429 := by
  apply lucas_list 269429 2 19 [2, 2, 193, 349] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert4849723 : Nat.Prime 4849723 := by
  apply lucas_list 4849723 2 23 [2, 3, 3, 269429] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert269429
      | decide +kernel
  · decide +kernel

private theorem cert2477 : Nat.Prime 2477 := by
  apply lucas_list 2477 2 12 [2, 2, 619] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert4849967 : Nat.Prime 4849967 := by
  apply lucas_list 4849967 5 23 [2, 11, 89, 2477] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert2477
      | decide +kernel
  · decide +kernel

private theorem cert18591071 : Nat.Prime 18591071 := by
  apply lucas_list 18591071 13 25 [2, 5, 79, 101, 233] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert111546427 : Nat.Prime 111546427 := by
  apply lucas_list 111546427 2 27 [2, 3, 18591071] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> first
      | exact cert18591071
      | decide +kernel
  · decide +kernel

private theorem cert3491 : Nat.Prime 3491 := by
  apply lucas_list 3491 2 12 [2, 5, 349] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert6983 : Nat.Prime 6983 := by
  apply lucas_list 6983 5 13 [2, 3491] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl) <;> first
      | exact cert3491
      | decide +kernel
  · decide +kernel

private theorem cert111546443 : Nat.Prime 111546443 := by
  apply lucas_list 111546443 2 27 [2, 7, 7, 163, 6983] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert6983
      | decide +kernel
  · decide +kernel

private theorem cert1871 : Nat.Prime 1871 := by
  apply lucas_list 1871 14 11 [2, 5, 11, 17] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert441557 : Nat.Prime 441557 := by
  apply lucas_list 441557 2 19 [2, 2, 59, 1871] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert1871
      | decide +kernel
  · decide +kernel

private theorem cert3234846583 : Nat.Prime 3234846583 := by
  apply lucas_list 3234846583 3 32 [2, 3, 3, 11, 37, 441557] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert441557
      | decide +kernel
  · decide +kernel

private theorem cert6941731 : Nat.Prime 6941731 := by
  apply lucas_list 6941731 2 23 [2, 3, 5, 29, 79, 101] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert3234846647 : Nat.Prime 3234846647 := by
  apply lucas_list 3234846647 5 32 [2, 233, 6941731] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> first
      | exact cert6941731
      | decide +kernel
  · decide +kernel

private theorem cert3371 : Nat.Prime 3371 := by
  apply lucas_list 3371 2 12 [2, 5, 337] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert1747 : Nat.Prime 1747 := by
  apply lucas_list 1747 2 11 [2, 3, 3, 97] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert4957987 : Nat.Prime 4957987 := by
  apply lucas_list 4957987 3 23 [2, 3, 11, 43, 1747] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert1747
      | decide +kernel
  · decide +kernel

private theorem cert100280245063 : Nat.Prime 100280245063 := by
  apply lucas_list 100280245063 3 37 [2, 3, 3371, 4957987] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert3371
      | exact cert4957987
      | decide +kernel
  · decide +kernel

private theorem cert696497 : Nat.Prime 696497 := by
  apply lucas_list 696497 3 20 [2, 2, 2, 2, 101, 431] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert100280245067 : Nat.Prime 100280245067 := by
  apply lucas_list 100280245067 2 37 [2, 193, 373, 696497] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert696497
      | decide +kernel
  · decide +kernel

private theorem cert4472857 : Nat.Prime 4472857 := by
  apply lucas_list 4472857 10 23 [2, 2, 2, 3, 3, 23, 37, 73] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert3710369067211 : Nat.Prime 3710369067211 := by
  apply lucas_list 3710369067211 2 42 [2, 3, 3, 5, 13, 709, 4472857] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert4472857
      | decide +kernel
  · decide +kernel

private theorem cert2753 : Nat.Prime 2753 := by
  apply lucas_list 2753 3 12 [2, 2, 2, 2, 2, 2, 43] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert55061 : Nat.Prime 55061 := by
  apply lucas_list 55061 2 16 [2, 2, 5, 2753] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert2753
      | decide +kernel
  · decide +kernel

private theorem cert1097 : Nat.Prime 1097 := by
  apply lucas_list 1097 3 11 [2, 2, 2, 137] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert5119 : Nat.Prime 5119 := by
  apply lucas_list 5119 3 13 [2, 3, 853] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert33693259 : Nat.Prime 33693259 := by
  apply lucas_list 33693259 3 26 [2, 3, 1097, 5119] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert1097
      | exact cert5119
      | decide +kernel
  · decide +kernel

private theorem cert3710369067599 : Nat.Prime 3710369067599 := by
  apply lucas_list 3710369067599 17 42 [2, 55061, 33693259] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> first
      | exact cert55061
      | exact cert33693259
      | decide +kernel
  · decide +kernel

private theorem cert7243 : Nat.Prime 7243 := by
  apply lucas_list 7243 2 13 [2, 3, 17, 71] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert64172981 : Nat.Prime 64172981 := by
  apply lucas_list 64172981 3 26 [2, 2, 5, 443, 7243] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert7243
      | decide +kernel
  · decide +kernel

private theorem cert152125131763589 : Nat.Prime 152125131763589 := by
  apply lucas_list 152125131763589 2 48 [2, 2, 17, 71, 491, 64172981] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert64172981
      | decide +kernel
  · decide +kernel

private theorem cert1434911 : Nat.Prime 1434911 := by
  apply lucas_list 1434911 11 21 [2, 5, 43, 47, 71] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert2178194899 : Nat.Prime 2178194899 := by
  apply lucas_list 2178194899 2 32 [2, 3, 11, 23, 1434911] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert1434911
      | decide +kernel
  · decide +kernel

private theorem cert8712779597 : Nat.Prime 8712779597 := by
  apply lucas_list 8712779597 2 34 [2, 2, 2178194899] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> first
      | exact cert2178194899
      | decide +kernel
  · decide +kernel

private theorem cert152125131763621 : Nat.Prime 152125131763621 := by
  apply lucas_list 152125131763621 10 48 [2, 2, 3, 3, 5, 97, 8712779597] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert8712779597
      | decide +kernel
  · decide +kernel

private theorem cert2969 : Nat.Prime 2969 := by
  apply lucas_list 2969 3 12 [2, 2, 2, 7, 53] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert9423607 : Nat.Prime 9423607 := by
  apply lucas_list 9423607 7 24 [2, 3, 23, 23, 2969] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert2969
      | decide +kernel
  · decide +kernel

private theorem cert5869 : Nat.Prime 5869 := by
  apply lucas_list 5869 2 13 [2, 2, 3, 3, 163] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert70429 : Nat.Prime 70429 := by
  apply lucas_list 70429 10 17 [2, 2, 3, 5869] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert5869
      | decide +kernel
  · decide +kernel

private theorem cert10846067 : Nat.Prime 10846067 := by
  apply lucas_list 10846067 2 24 [2, 7, 11, 70429] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert70429
      | decide +kernel
  · decide +kernel

private theorem cert204418145807339 : Nat.Prime 204418145807339 := by
  apply lucas_list 204418145807339 2 48 [2, 9423607, 10846067] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> first
      | exact cert9423607
      | exact cert10846067
      | decide +kernel
  · decide +kernel

private theorem cert6541380665834849 : Nat.Prime 6541380665834849 := by
  apply lucas_list 6541380665834849 3 53 [2, 2, 2, 2, 2, 204418145807339] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert204418145807339
      | decide +kernel
  · decide +kernel

private theorem cert303013 : Nat.Prime 303013 := by
  apply lucas_list 303013 2 19 [2, 2, 3, 3, 19, 443] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert5009 : Nat.Prime 5009 := by
  apply lucas_list 5009 3 13 [2, 2, 2, 2, 313] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert32708771 : Nat.Prime 32708771 := by
  apply lucas_list 32708771 2 25 [2, 5, 653, 5009] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert5009
      | decide +kernel
  · decide +kernel

private theorem cert6541380665835181 : Nat.Prime 6541380665835181 := by
  apply lucas_list 6541380665835181 10 53 [2, 2, 3, 5, 11, 303013, 32708771] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert303013
      | exact cert32708771
      | decide +kernel
  · decide +kernel

private theorem cert19249 : Nat.Prime 19249 := by
  apply lucas_list 19249 7 15 [2, 2, 2, 2, 3, 401] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert14898727 : Nat.Prime 14898727 := by
  apply lucas_list 14898727 3 24 [2, 3, 3, 43, 19249] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert19249
      | decide +kernel
  · decide +kernel

private theorem cert58624001 : Nat.Prime 58624001 := by
  apply lucas_list 58624001 6 26 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 229] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert10317824177 : Nat.Prime 10317824177 := by
  apply lucas_list 10317824177 3 34 [2, 2, 2, 2, 11, 58624001] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert58624001
      | decide +kernel
  · decide +kernel

private theorem cert307444891294245359 : Nat.Prime 307444891294245359 := by
  apply lucas_list 307444891294245359 7 59 [2, 14898727, 10317824177] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> first
      | exact cert14898727
      | exact cert10317824177
      | decide +kernel
  · decide +kernel

private theorem cert987997 : Nat.Prime 987997 := by
  apply lucas_list 987997 2 20 [2, 2, 3, 281, 293] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert2683 : Nat.Prime 2683 := by
  apply lucas_list 2683 2 12 [2, 3, 3, 149] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert30065699 : Nat.Prime 30065699 := by
  apply lucas_list 30065699 2 25 [2, 13, 431, 2683] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert2683
      | decide +kernel
  · decide +kernel

private theorem cert307444891294246051 : Nat.Prime 307444891294246051 := by
  apply lucas_list 307444891294246051 15 59 [2, 3, 3, 5, 5, 23, 987997, 30065699] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert987997
      | exact cert30065699
      | decide +kernel
  · decide +kernel

private theorem cert591163 : Nat.Prime 591163 := by
  apply lucas_list 591163 2 20 [2, 3, 11, 13, 13, 53] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert3331 : Nat.Prime 3331 := by
  apply lucas_list 3331 3 12 [2, 3, 3, 5, 37] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert253157 : Nat.Prime 253157 := by
  apply lucas_list 253157 2 18 [2, 2, 19, 3331] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert3331
      | decide +kernel
  · decide +kernel

private theorem cert18733619 : Nat.Prime 18733619 := by
  apply lucas_list 18733619 2 25 [2, 37, 253157] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl) <;> first
      | exact cert253157
      | decide +kernel
  · decide +kernel

private theorem cert3259649707 : Nat.Prime 3259649707 := by
  apply lucas_list 3259649707 3 32 [2, 3, 29, 18733619] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert18733619
      | decide +kernel
  · decide +kernel

private theorem cert8147289619297510949 : Nat.Prime 8147289619297510949 := by
  apply lucas_list 8147289619297510949 2 63 [2, 2, 7, 151, 591163, 3259649707] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert591163
      | exact cert3259649707
      | decide +kernel
  · decide +kernel

private theorem cert16294579238595021899 : Nat.Prime 16294579238595021899 := by
  apply lucas_list 16294579238595021899 2 64 [2, 8147289619297510949] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl) <;> first
      | exact cert8147289619297510949
      | decide +kernel
  · decide +kernel

private theorem cert25771 : Nat.Prime 25771 := by
  apply lucas_list 25771 2 15 [2, 3, 5, 859] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> decide +kernel
  · decide +kernel

private theorem cert263363590439 : Nat.Prime 263363590439 := by
  apply lucas_list 263363590439 17 38 [2, 13, 19, 137, 151, 25771] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert25771
      | decide +kernel
  · decide +kernel

private theorem cert486695915131273 : Nat.Prime 486695915131273 := by
  apply lucas_list 486695915131273 5 49 [2, 2, 2, 3, 7, 11, 263363590439] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert263363590439
      | decide +kernel
  · decide +kernel

private theorem cert5840350981575277 : Nat.Prime 5840350981575277 := by
  apply lucas_list 5840350981575277 2 53 [2, 2, 3, 486695915131273] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl) <;> first
      | exact cert486695915131273
      | decide +kernel
  · decide +kernel

private theorem cert16294579238595022831 : Nat.Prime 16294579238595022831 := by
  apply lucas_list 16294579238595022831 12 64 [2, 3, 3, 5, 31, 5840350981575277] (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl|rfl|rfl|rfl|rfl|rfl) <;> first
      | exact cert5840350981575277
      | decide +kernel
  · decide +kernel

private theorem primorial_step (m r p : ℕ) (h : primorial' m = r)
    (hp : Nat.Prime p) (hi : Nat.count Nat.Prime p = m) :
    primorial' (m + 1) = r * p := by
  have he : Nat.nth Nat.Prime m = p := hi ▸ Nat.nth_count hp
  unfold primorial' at *
  rw [Finset.prod_range_succ, h, he]

private theorem base0 : primorial' 0 = 1 := by simp [primorial']

private theorem base1 : primorial' 1 = 2 :=
  primorial_step 0 1 2 base0 (by decide +kernel) (by decide +kernel)

private theorem base2 : primorial' 2 = 6 :=
  primorial_step 1 2 3 base1 (by decide +kernel) (by decide +kernel)

private theorem base3 : primorial' 3 = 30 :=
  primorial_step 2 6 5 base2 (by decide +kernel) (by decide +kernel)

private theorem base4 : primorial' 4 = 210 :=
  primorial_step 3 30 7 base3 (by decide +kernel) (by decide +kernel)

private theorem base5 : primorial' 5 = 2310 :=
  primorial_step 4 210 11 base4 (by decide +kernel) (by decide +kernel)

private theorem base6 : primorial' 6 = 30030 :=
  primorial_step 5 2310 13 base5 (by decide +kernel) (by decide +kernel)

private theorem base7 : primorial' 7 = 510510 :=
  primorial_step 6 30030 17 base6 (by decide +kernel) (by decide +kernel)

private theorem base8 : primorial' 8 = 9699690 :=
  primorial_step 7 510510 19 base7 (by decide +kernel) (by decide +kernel)

private theorem base9 : primorial' 9 = 223092870 :=
  primorial_step 8 9699690 23 base8 (by decide +kernel) (by decide +kernel)

private theorem base10 : primorial' 10 = 6469693230 :=
  primorial_step 9 223092870 29 base9 (by decide +kernel) (by decide +kernel)

private theorem base11 : primorial' 11 = 200560490130 :=
  primorial_step 10 6469693230 31 base10 (by decide +kernel) (by decide +kernel)

private theorem base12 : primorial' 12 = 7420738134810 :=
  primorial_step 11 200560490130 37 base11 (by decide +kernel) (by decide +kernel)

private theorem base13 : primorial' 13 = 304250263527210 :=
  primorial_step 12 7420738134810 41 base12 (by decide +kernel) (by decide +kernel)

private theorem base14 : primorial' 14 = 13082761331670030 :=
  primorial_step 13 304250263527210 43 base13 (by decide +kernel) (by decide +kernel)

private theorem base15 : primorial' 15 = 614889782588491410 :=
  primorial_step 14 13082761331670030 47 base14 (by decide +kernel) (by decide +kernel)

private theorem base16 : primorial' 16 = 32589158477190044730 :=
  primorial_step 15 614889782588491410 53 base15 (by decide +kernel) (by decide +kernel)

-- Each entry in ds gives a proper divisor on one side of a closer candidate.
private theorem no_closer (P p : ℕ) (ds : List ℕ) (hlen : ds.length = P / 2 - p)
    (h : (ds.zipIdx (p + 1)).all (fun z =>
        decide (1 < z.1 ∧ (z.1 < z.2 ∧ z.2 % z.1 = 0 ∨
          z.1 < P - z.2 ∧ (P - z.2) % z.1 = 0))) = true) :
    ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r + s = P → r ≤ p := by
  intro r s hr hs hrs he
  by_contra! hlt
  have hi : r - (p + 1) < (ds.zipIdx (p + 1)).length := by
    rw [List.length_zipIdx, hlen]
    omega
  have hd := List.all_eq_true.mp h _ (List.getElem_mem hi)
  rw [List.getElem_zipIdx hi, show p + 1 + (r - (p + 1)) = r by omega] at hd
  simp only [decide_eq_true_eq, show P - r = s by omega] at hd
  obtain ⟨ha, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩ := hd
  · have := hr.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hc)
    omega
  · have := hs.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hc)
    omega

private theorem certified_data (n P p q v : ℕ) (ds : List ℕ)
    (hn : 0 < n) (hP : primorial' n = P) (hp : p.Prime) (hq : q.Prime)
    (ht : p ≤ q ∧ p + q = P ∧ p * q = v ∧ P ^ 4 ≤ 256 * (p * q) ^ 3)
    (hlen : ds.length = P / 2 - p)
    (hd : (ds.zipIdx (p + 1)).all (fun z =>
        decide (1 < z.1 ∧ (z.1 < z.2 ∧ z.2 % z.1 = 0 ∨
          z.1 < P - z.2 ∧ (P - z.2) % z.1 = 0))) = true) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ r + s = primorial' n ∧
      (∀ u w : ℕ, u.Prime → w.Prime → u ≤ w → u + w = primorial' n → s - r ≤ w - u) ∧
      a n = r * s ∧ a n = v := by
  obtain ⟨hle, he, hval, hb⟩ := ht
  subst P
  obtain ⟨hc, ha⟩ := pair_conclusion hn hp hq hle he (no_closer _ _ ds hlen hd) hb
  exact ⟨p, q, hp, hq, hle, he, hc, ha, ha.trans hval⟩

-- Exact values in the published data range, with n = 2 at position zero.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked_values (n : ℕ) (hn : 1 < n) (hu : n ≤ 16) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = primorial' n ∧
      (∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r + s = primorial' n → q - p ≤ s - r) ∧
      a n = p * q ∧ a n =
        ([9, 221, 11021, 1333349, 225450221, 65155115009, 23520996509141, 12442607161209161,
          10464232622576957201, 10056127550296456854221, 13766838616355849433396389,
          23142055714094182897602595769, 42789661015360144177667200022669,
          94522361182930558488466844910827309, 265513312562851938794103367354849976069][n - 2]?).getD 0 := by
  interval_cases n
  · exact certified_data 2 6 3 3
      9
      []
      (by decide) base2 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 3 30 13 17
      221
      [2, 3]
      (by decide) base3 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 4 210 103 107
      11021
      [2, 3]
      (by decide) base4 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 5 2310 1129 1181
      1333349
      [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 19, 2, 13, 2, 3]
      (by decide) base5 cert1129 cert1181
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 6 30030 15013 15017
      225450221
      [2, 3]
      (by decide) base6 cert15013 cert15017
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 7 510510 255251 255259
      65155115009
      [2, 47, 2, 3]
      (by decide) base7 cert255251 cert255259
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 8 9699690 4849723 4849967
      23520996509141
      [2, 3, 2, 1319, 2, 907, 2, 3, 2, 7, 2, 5, 2, 3, 2, 163, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2,
       131, 2, 137, 2, 3, 2, 11, 2, 29, 2, 3, 2, 857, 2, 5, 2, 3, 2, 19, 2, 283, 2, 3, 2, 5, 2,
       17, 2, 3, 2, 499, 2, 317, 2, 3, 2, 97, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 557, 2, 11, 2,
       3, 2, 5, 2, 19, 2, 3, 2, 17, 2, 89, 2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 199,
       2, 7, 2, 3, 2, 5, 2, 1097, 2, 3, 2, 43, 2, 113, 2, 3]
      (by decide) base8 cert4849723 cert4849967
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 9 223092870 111546427 111546443
      12442607161209161
      [2, 3, 2, 283, 2, 9221, 2, 3]
      (by decide) base9 cert111546427 cert111546443
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 10 6469693230 3234846583 3234846647
      10464232622576957201
      [2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 89, 2, 7, 2, 3, 2, 5, 2, 457, 2, 3, 2,
       263, 2, 43, 2, 3]
      (by decide) base10 cert3234846583 cert3234846647
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 11 200560490130 100280245063 100280245067
      10056127550296456854221
      [2, 3]
      (by decide) base11 cert100280245063 cert100280245067
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 12 7420738134810 3710369067211 3710369067599
      13766838616355849433396389
      [2, 3, 2, 5, 2, 1123, 2, 3, 2, 23, 2, 7, 2, 3, 2, 277, 2, 11, 2, 3, 2, 7559, 2, 5, 2, 3,
       2, 185371, 2, 225809, 2, 3, 2, 5, 2, 71, 2, 3, 2, 7, 2, 19, 2, 3, 2, 37, 2, 103, 2, 3, 2,
       86783, 2, 5, 2, 3, 2, 17, 2, 31981, 2, 3, 2, 5, 2, 503, 2, 3, 2, 31, 2, 179, 2, 3, 2,
       182519, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 101, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 241, 2,
       23, 2, 3, 2, 11, 2, 163, 2, 3, 2, 47, 2, 5, 2, 3, 2, 19, 2, 37, 2, 3, 2, 5, 2, 17, 2, 3,
       2, 137, 2, 31, 2, 3, 2, 29, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2,
       19, 2, 3, 2, 17, 2, 61, 2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 71, 2, 7, 2, 3, 2,
       5, 2, 3739, 2, 3, 2, 391961, 2, 97, 2, 3]
      (by decide) base12 cert3710369067211 cert3710369067599
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 13 304250263527210 152125131763589 152125131763621
      23142055714094182897602595769
      [2, 7, 2, 3, 2, 5, 2, 829, 2, 3, 2, 3137, 2, 241, 2, 3]
      (by decide) base13 cert152125131763589 cert152125131763621
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 14 13082761331670030 6541380665834849 6541380665835181
      42789661015360144177667200022669
      [2, 41, 2, 3, 2, 5, 2, 139, 2, 3, 2, 7, 2, 19, 2, 3, 2, 37, 2, 60373, 2, 3, 2, 529687, 2,
       5, 2, 3, 2, 17, 2, 761, 2, 3, 2, 5, 2, 307, 2, 3, 2, 31, 2, 39301, 2, 3, 2, 25119221, 2,
       29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 83, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 863, 2, 23, 2, 3, 2,
       11, 2, 43, 2, 3, 2, 41, 2, 5, 2, 3, 2, 19, 2, 37, 2, 3, 2, 5, 2, 17, 2, 3, 2, 53, 2, 31,
       2, 3, 2, 29, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 17,
       2, 2797, 2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3251, 2, 7, 2, 3, 2, 5, 2,
       265819, 2, 3, 2, 73, 2, 431, 2, 3]
      (by decide) base14 cert6541380665834849 cert6541380665835181
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 15 614889782588491410 307444891294245359 307444891294246051
      94522361182930558488466844910827309
      [2, 43, 2, 3, 2, 5, 2, 13, 2, 3, 2, 73, 2, 105460969, 2, 3, 2, 41, 2, 39023, 2, 3, 2, 7,
       2, 5, 2, 3, 2, 5443, 2, 473857, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 55399, 2, 3, 2, 977, 2,
       37, 2, 3, 2, 5711, 2, 5, 2, 3, 2, 11, 2, 79, 2, 3, 2, 5, 2, 53, 2, 3, 2, 167, 2, 17, 2,
       3, 2, 569, 2, 7, 2, 3, 2, 103, 2, 5, 2, 3, 2, 529709, 2, 389, 2, 3, 2, 5, 2, 31, 2, 3, 2,
       109, 2, 11, 2, 3, 2, 7, 2, 4243, 2, 3, 2, 29, 2, 5, 2, 3, 2, 4691, 2, 7, 2, 3, 2, 5, 2,
       367, 2, 3, 2, 89, 2, 1297, 2, 3, 2, 13, 2, 71, 2, 3, 2, 2749, 2, 5, 2, 3, 2, 7, 2,
       103349, 2, 3, 2, 5, 2, 47, 2, 3, 2, 23, 2, 7, 2, 3, 2, 107449, 2, 11, 2, 3, 2, 43, 2, 5,
       2, 3, 2, 9437, 2, 41, 2, 3, 2, 5, 2, 1789, 2, 3, 2, 7, 2, 19, 2, 3, 2, 37, 2, 53, 2, 3,
       2, 125659, 2, 5, 2, 3, 2, 17, 2, 7547, 2, 3, 2, 5, 2, 701, 2, 3, 2, 31, 2, 133405739, 2,
       3, 2, 61, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 281, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 47, 2,
       23, 2, 3, 2, 11, 2, 43, 2, 3, 2, 41, 2, 5, 2, 3, 2, 19, 2, 37, 2, 3, 2, 5, 2, 17, 2, 3,
       2, 71, 2, 31, 2, 3, 2, 29, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2,
       19, 2, 3, 2, 17, 2, 79, 2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 839, 2, 7, 2, 3,
       2, 5, 2, 60649, 2, 3, 2, 61, 2, 83, 2, 3]
      (by decide) base15 cert307444891294245359 cert307444891294246051
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certified_data 16 32589158477190044730 16294579238595021899 16294579238595022831
      265513312562851938794103367354849976069
      [2, 29, 2, 3, 2, 5, 2, 40343, 2, 3, 2, 8629, 2, 13327, 2, 3, 2, 7, 2, 687848269, 2, 3, 2,
       13, 2, 5, 2, 3, 2, 2197933, 2, 7, 2, 3, 2, 5, 2, 223, 2, 3, 2, 53, 2, 7349, 2, 3, 2, 11,
       2, 13, 2, 3, 2, 1901, 2, 5, 2, 3, 2, 7, 2, 883, 2, 3, 2, 5, 2, 61, 2, 3, 2, 4111, 2, 7,
       2, 3, 2, 131, 2, 7727, 2, 3, 2, 2467547317, 2, 5, 2, 3, 2, 47, 2, 11, 2, 3, 2, 5, 2, 23,
       2, 3, 2, 7, 2, 457, 2, 3, 2, 983, 2, 11383, 2, 3, 2, 11, 2, 5, 2, 3, 2, 293, 2, 43, 2, 3,
       2, 5, 2, 13, 2, 3, 2, 43973, 2, 59, 2, 3, 2, 41, 2, 33023, 2, 3, 2, 7, 2, 5, 2, 3, 2,
       743, 2, 233, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 1747, 2, 3, 2, 1635908479, 2, 37, 2, 3, 2,
       831998383, 2, 5, 2, 3, 2, 11, 2, 859, 2, 3, 2, 5, 2, 284201, 2, 3, 2, 79, 2, 17, 2, 3, 2,
       71, 2, 7, 2, 3, 2, 2143, 2, 5, 2, 3, 2, 73, 2, 3499, 2, 3, 2, 5, 2, 31, 2, 3, 2, 137, 2,
       11, 2, 3, 2, 7, 2, 389, 2, 3, 2, 29, 2, 5, 2, 3, 2, 83, 2, 7, 2, 3, 2, 5, 2, 2099, 2, 3,
       2, 59, 2, 53, 2, 3, 2, 13, 2, 108499, 2, 3, 2, 127, 2, 5, 2, 3, 2, 7, 2, 487, 2, 3, 2, 5,
       2, 47, 2, 3, 2, 23, 2, 7, 2, 3, 2, 659, 2, 11, 2, 3, 2, 43, 2, 5, 2, 3, 2, 181, 2, 41, 2,
       3, 2, 5, 2, 2557127, 2, 3, 2, 7, 2, 19, 2, 3, 2, 37, 2, 2357, 2, 3, 2, 157, 2, 5, 2, 3,
       2, 17, 2, 2351, 2, 3, 2, 5, 2, 89, 2, 3, 2, 31, 2, 103, 2, 3, 2, 227, 2, 29, 2, 3, 2, 7,
       2, 5, 2, 3, 2, 53, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 47, 2, 23, 2, 3, 2, 11, 2, 43, 2, 3,
       2, 41, 2, 5, 2, 3, 2, 19, 2, 37, 2, 3, 2, 5, 2, 17, 2, 3, 2, 2671, 2, 31, 2, 3, 2, 29, 2,
       7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 17, 2, 61, 2, 3, 2,
       7, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 151, 2, 7, 2, 3, 2, 5, 2, 790185787, 2, 3, 2, 5581,
       2, 281, 2, 3]
      (by decide) base16 cert16294579238595021899 cert16294579238595022831
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Two purely additive questions remain. Neither refers to the derivative.
def H1 : Prop :=
  ∀ n : ℕ, 16 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = primorial' n

def H2 : Prop :=
  ∀ n p q : ℕ, 16 < n → p.Prime → q.Prime → p ≤ q → p + q = primorial' n →
    256 * (p * q) ^ 3 < primorial' n ^ 4 →
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ r + s = primorial' n ∧ p < r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368704.main := by
  intro h₁ h₂ n hn
  by_cases hsmall : n ≤ 16
  · obtain ⟨p, q, hp, hq, hle, he, hc, ha, _⟩ := checked_values n hn hsmall
    exact ⟨p, q, hp, hq, hle, he, hc, ha⟩
  have hn' := Nat.lt_of_not_ge hsmall
  obtain ⟨p, q, hp, hq, hle, he, hmax⟩ := maximize (h₁ n hn')
  have hb : primorial' n ^ 4 ≤ 256 * (p * q) ^ 3 := by
    by_contra! h
    obtain ⟨r, s, hr, hs, hrs, heq, hgt⟩ := h₂ n p q hn' hp hq hle he h
    exact (Nat.not_lt_of_ge (hmax r s hr hs hrs heq)) hgt
  exact ⟨p, q, hp, hq, hle, he, pair_conclusion (by omega) hp hq hle he hmax hb⟩

end OMA.R_oeis_a368704_R2
