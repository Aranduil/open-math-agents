import OMAStatements.S_oeis_a387049

-- Reduction oeis-a387049.R1 of A387049: Numbers k such that both k + sopfr(k) and k^2 + sopfr(k)^2 are prime, where sopfr = A001414.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a387049_R1

open OMA.S_oeis_a387049

/- Use the family from Robert Israel's OEIS A387049 comment. Sift all
   integers n in a dyadic block, including composite n. Keep a triple
   n, 3n+2, 5n²+4n+4 when every entry x has least prime factor above
   x^(2/5). Each entry then has one or two prime factors with multiplicity.
   The excess d over three factors counts the composite entries.

   The three estimates concern the population, the number of composite
   entries and pairs of composite entries. Both moment sums vanish on
   prime triples. The overlap term gives a positive lower bound for
   prime triples since 3·27 + 2·5 - 3·30 = 1. -/

/-- A lower bound for a sifted set, along arbitrarily large dyadic blocks. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ m : ℕ, b < m ∧
    let R := (Finset.Ico (2^m) (2^(m+1))).filter fun n : ℕ =>
      n^2 < n.minFac^5 ∧ (3*n+2)^2 < (3*n+2).minFac^5 ∧
      (5*n^2+4*n+4)^2 < (5*n^2+4*n+4).minFac^5
    27 * 2^m ≤ (m+2)^3 * R.card

/-- An upper bound for the first moment of the excess factor count. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ m : ℕ, b < m →
    let R := (Finset.Ico (2^m) (2^(m+1))).filter fun n : ℕ =>
      n^2 < n.minFac^5 ∧ (3*n+2)^2 < (3*n+2).minFac^5 ∧
      (5*n^2+4*n+4)^2 < (5*n^2+4*n+4).minFac^5
    let d := fun n : ℕ => (n*(3*n+2)*(5*n^2+4*n+4)).primeFactorsList.length - 3
    (m+2)^3 * (∑ n ∈ R, d n) ≤ 30 * 2^m

/-- A lower bound for the number of pairs of excess factors. -/
def H3 : Prop :=
  ∃ b : ℕ, ∀ m : ℕ, b < m →
    let R := (Finset.Ico (2^m) (2^(m+1))).filter fun n : ℕ =>
      n^2 < n.minFac^5 ∧ (3*n+2)^2 < (3*n+2).minFac^5 ∧
      (5*n^2+4*n+4)^2 < (5*n^2+4*n+4).minFac^5
    let d := fun n : ℕ => (n*(3*n+2)*(5*n^2+4*n+4)).primeFactorsList.length - 3
    5 * 2^m ≤ (m+2)^3 * (∑ n ∈ R, (d n).choose 2)

lemma sopfr_as_sum (n : ℕ) :
    sopfr n = n.factorization.sum (fun p e => e * p) := by
  simp [sopfr, Finsupp.sum, Nat.support_factorization]

lemma sopfr_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    sopfr (m * n) = sopfr m + sopfr n := by
  simp only [sopfr_as_sum, Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma sopfr_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  simp [sopfr, hp.primeFactors, hp.factorization]

lemma forms {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) :
    a*p + sopfr (a*p) = (a+1)*p + sopfr a ∧
    (a*p)^2 + sopfr (a*p)^2 = (a^2+1)*p^2 + 2*sopfr a*p + sopfr a^2 := by
  rw [sopfr_mul ha hp.ne_zero, sopfr_prime hp]
  constructor <;> ring

lemma pair_of_forms {p : ℕ} (hp : p.Prime) :
    2*p + sopfr (2*p) = 3*p+2 ∧
    (2*p)^2 + sopfr (2*p)^2 = 5*p^2+4*p+4 := by
  simpa [sopfr_prime Nat.prime_two] using forms (a := 2) (by decide) hp

/-- With a fixed cutoff, the required simultaneous sifting is unconditional.
At input 2 the forms are powers of 2, so a single progression modulo the
product of the odd primes up to B handles all of them. -/
lemma avoid (B N : ℕ) :
    ∃ p > N, Nat.Prime p ∧ B < (3*p+2).minFac ∧ B < (5*p^2+4*p+4).minFac := by
  let S := (Finset.range (B+1)).filter (fun r => r.Prime ∧ r ≠ 2)
  let M := ∏ r ∈ S, r
  have hm : M ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun r hr => (Finset.mem_filter.mp hr).2.1.ne_zero
  have hc : Nat.Coprime 2 M := by
    refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
    obtain ⟨_, h, h2⟩ := Finset.mem_filter.mp hr
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun d =>
      h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp d).symm)
  obtain ⟨p, hn, hp, he⟩ := Nat.forall_exists_prime_gt_and_modEq (N+2) hm hc
  refine ⟨p, by omega, hp, ?_⟩
  have hodd : p ≡ 1 [MOD 2] := hp.eq_two_or_odd.resolve_left (by omega)
  have hl := (he.mul_left 3).add_right 2
  have hq := (((he.pow 2).mul_left 5).add (he.mul_left 4)).add_right 4
  have hleft := (hodd.mul_left 3).add_right 2
  have hright := (((hodd.pow 2).mul_left 5).add (hodd.mul_left 4)).add_right 4
  have aux (n e t : ℕ) (hn1 : n ≠ 1) (ht : ¬2 ∣ t)
      (ho : n ≡ t [MOD 2]) (h : n ≡ 2^e [MOD M]) : B < n.minFac := by
    by_contra! hle
    have hr := Nat.minFac_prime hn1
    have h2 : n.minFac ≠ 2 := fun h2 =>
      ht ((ho.dvd_iff (dvd_refl 2)).mp ((Nat.minFac_eq_two_iff n).mp h2))
    have hmem : n.minFac ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hr, h2⟩
    have hd : n.minFac ∣ M := Finset.dvd_prod_of_mem id hmem
    exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      (hr.dvd_of_dvd_pow ((h.dvd_iff hd).mp (Nat.minFac_dvd n))))
  exact ⟨aux _ 3 _ (by omega) (by decide) hleft hl,
         aux _ 5 _ (by omega) (by decide) hright hq⟩

/-- Unconditional infinitude with any prescribed fixed lower bound
on the least prime factors of the two outputs. -/
lemma fixed_cutoff (B : ℕ) :
    {k : ℕ | B < (k + sopfr k).minFac ∧ B < (k^2 + sopfr k^2).minFac}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hn, hp, h₁, h₂⟩ := avoid B N
  refine ⟨2*p, ?_, by omega⟩
  obtain ⟨hl, hq⟩ := pair_of_forms hp
  simp only [Set.mem_ofPred_eq, hl, hq]
  exact ⟨h₁,h₂⟩

lemma power_le_prod (d : ℕ) (l : List ℕ) (h : ∀ a ∈ l, d ≤ a) :
    d ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma one_or_two {x : ℕ} (hx : 1 < x) (hr : x^2 < x.minFac^5) :
    (x.primeFactorsList.length = 1 ∧ x.Prime) ∨ x.primeFactorsList.length = 2 := by
  have prod := Nat.prod_primeFactorsList (by omega : x ≠ 0)
  have cap : x.primeFactorsList.length < 3 := by
    by_contra! h
    have hd := (Nat.minFac_prime (by omega : x ≠ 1)).pos
    have bound : x.minFac^3 ≤ x := calc
      _ ≤ x.minFac ^ x.primeFactorsList.length := Nat.pow_le_pow_right hd h
      _ ≤ x.primeFactorsList.prod := power_le_prod _ _ fun a ha =>
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ha).two_le
          (Nat.dvd_of_mem_primeFactorsList ha)
      _ = x := prod
    apply Nat.not_le.mpr hr
    calc
      _ ≤ x.minFac ^ (3*2) := Nat.pow_le_pow_right hd (by decide)
      _ = (x.minFac^3)^2 := pow_mul _ _ _
      _ ≤ x^2 := Nat.pow_le_pow_left bound _
  rcases h : x.primeFactorsList with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [h] at prod
    omega
  · have ha := Nat.prime_of_mem_primeFactorsList (show a ∈ x.primeFactorsList by simp [h])
    simp [h] at prod
    exact Or.inl ⟨rfl, prod ▸ ha⟩
  · simp only [h, List.length_cons] at cap
    right
    simp only [List.length_cons]
    omega

lemma factor_length {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (u*v).primeFactorsList.length = u.primeFactorsList.length + v.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul hu hv).length_eq

lemma defect {n : ℕ} (hn : 1 < n)
    (h : n^2 < n.minFac^5 ∧ (3*n+2)^2 < (3*n+2).minFac^5 ∧
      (5*n^2+4*n+4)^2 < (5*n^2+4*n+4).minFac^5) :
    ((n.Prime ∧ (3*n+2).Prime ∧ (5*n^2+4*n+4).Prime) ∧
      (n*(3*n+2)*(5*n^2+4*n+4)).primeFactorsList.length - 3 = 0) ∨
    (n*(3*n+2)*(5*n^2+4*n+4)).primeFactorsList.length - 3 ∈ Set.Icc 1 3 := by
  have h₀ := one_or_two hn h.1
  have h₁ := one_or_two (by omega) h.2.1
  have h₂ := one_or_two (by omega) h.2.2
  rw [factor_length (by positivity) (by positivity), factor_length (by omega) (by omega),
      Set.mem_Icc]
  rcases h₀ with ⟨e₀, p₀⟩ | e₀ <;> rcases h₁ with ⟨e₁, p₁⟩ | e₁ <;>
    rcases h₂ with ⟨e₂, p₂⟩ | e₂
  · exact Or.inl ⟨⟨p₀, p₁, p₂⟩, by omega⟩
  all_goals right; omega

/-- Count each composite entry once and credit overlaps.
The pointwise lower weight 3 - 3d + 2·choose(d,2) has values
3, 0, -1, 0 at d = 0, 1, 2, 3 respectively. -/
lemma incidence_bound (s : Finset ℕ) (d : ℕ → ℕ) (P : ℕ → Prop)
    [DecidablePred P] (h : ∀ n ∈ s, (P n ∧ d n = 0) ∨ d n ∈ Set.Icc 1 3) :
    3*s.card + 2*(∑ n ∈ s, (d n).choose 2) ≤
    3*(∑ n ∈ s, d n) + 3*(s.filter P).card := by
  have step (n : ℕ) (hn : n ∈ s) :
      3 + 2*(d n).choose 2 ≤ 3*d n + 3*(if P n then 1 else 0) := by
    rcases h n hn with ⟨hp, h0⟩ | hbad
    · rw [if_pos hp, h0]; decide
    · have hd := hbad.1
      have hu := hbad.2
      have hh : 3 + 2*(d n).choose 2 ≤ 3*d n := by
        interval_cases d n <;> decide
      exact hh.trans (Nat.le_add_right _ _)
  have sum := Finset.sum_le_sum step
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, mul_comm s.card,
      ← Finset.card_filter] at sum
  exact sum

lemma positive_mass {R S I T W N : ℕ}
    (hr : 27*N ≤ W*R) (hs : W*S ≤ 30*N) (hi : 5*N ≤ W*I)
    (hc : 3*R + 2*I ≤ 3*S + 3*T) : N ≤ 3*(W*T) := by
  have h := Nat.mul_le_mul_left W hc
  linarith only [hr, hs, hi, h]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387049.main := by
  intro lower upper pairs
  obtain ⟨b, hb⟩ := upper
  obtain ⟨c, hc⟩ := pairs
  refine Set.infinite_of_forall_exists_gt fun A => ?_
  obtain ⟨m, hm, hR⟩ := lower (A+b+c)
  have hS := hb m (by omega)
  have hI := hc m (by omega)
  let R := (Finset.Ico (2^m) (2^(m+1))).filter fun n : ℕ =>
      n^2 < n.minFac^5 ∧ (3*n+2)^2 < (3*n+2).minFac^5 ∧
      (5*n^2+4*n+4)^2 < (5*n^2+4*n+4).minFac^5
  let d := fun n : ℕ => (n*(3*n+2)*(5*n^2+4*n+4)).primeFactorsList.length - 3
  let P := fun n : ℕ => n.Prime ∧ (3*n+2).Prime ∧ (5*n^2+4*n+4).Prime
  have hpow : m < 2^m := Nat.lt_two_pow_self
  have hpoint : ∀ n ∈ R, (P n ∧ d n = 0) ∨ d n ∈ Set.Icc 1 3 := by
    intro n hn
    obtain ⟨hmem, hs⟩ := Finset.mem_filter.mp hn
    have hmin := (Finset.mem_Ico.mp hmem).1
    exact defect (by omega) hs
  have hcount : 2^m ≤ 3*((m+2)^3*(R.filter P).card) :=
    positive_mass hR hS hI (incidence_bound R d P hpoint)
  have hpos : 0 < (R.filter P).card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero, mul_zero] at hcount
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨hpr, hp, hl, hq⟩ := Finset.mem_filter.mp hp
  have hmin := (Finset.mem_Ico.mp (Finset.mem_filter.mp hpr).1).1
  refine ⟨2*p, ?_, by omega⟩
  change (2*p + sopfr (2*p)).Prime ∧ ((2*p)^2 + sopfr (2*p)^2).Prime
  rw [(pair_of_forms hp).1, (pair_of_forms hp).2]
  exact ⟨hl, hq⟩

end OMA.R_oeis_a387049_R1
