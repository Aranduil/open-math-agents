import OMAStatements.S_oeis_a032450

-- Credit: @er3s56
-- Source: https://oeis.org/A032450
-- Source: https://arxiv.org/abs/0803.0437 (T. Yamada, Theorem 1.6 and Lemma 3.3)
namespace OMA.R_oeis_a032450_R2
open OMA.S_oeis_a032450

/-!
For H1 one can use Yamada's sets S_r. For large q_r, the contribution
to the reciprocal sum from primes above his cutoff is small by (1.2),
and there are at most r exceptions below the cutoff. For bounded q_r
it suffices to use prime divisors l of e + 1 in the definition of S_r,l.
There are only finitely many l in this case, so Lemma 3.3 applies.
A reciprocal sum at most 1/3 suffices. H1 is left for formalization.

H2 is the remaining dynamical question at each fixed prime. We work
on the odd subsequence. The H2 bound at 2 already bounds its number of
distinct primes. The orbit argument uses no unproved estimates beyond H1 and H2.
-/

private theorem two_steps (n k : ℕ) :
    pouletSeq n (2 * (k + 1)) = (divisorSum (pouletSeq n (2 * k))).totient := by
  rw [Nat.mul_succ, show 2 * k + 2 = 2 * k + 1 + 1 by rfl, pouletSeq, pouletSeq]
  simp

private theorem divisorSum_eq (m : ℕ) : divisorSum m = ArithmeticFunction.sigma 1 m := by
  rw [divisorSum, ArithmeticFunction.sigma_one_apply]
  have h : ((Finset.Icc 1 m).filter (fun d => d ∣ m)) = m.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hp, hl⟩, hd⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, hm⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd⟩, hd⟩
  rw [h]

private theorem split_at (m t : ℕ) (hm : 0 < m) :
    (∏ p ∈ m.primeFactors with p ≤ t, p ^ m.factorization p) *
      (∏ p ∈ m.primeFactors with t < p, p ^ m.factorization p) = m := by
  have h := Finset.prod_filter_mul_prod_filter_not m.primeFactors
    (fun p => p ≤ t) (fun p => p ^ m.factorization p)
  simp only [not_le] at h
  exact h.trans (Nat.prod_primeFactors_pow_factorization hm.ne').symm

private theorem prime_in_part {m p : ℕ} (hp : p.Prime)
    {S : Finset ℕ} (hs : S ⊆ m.primeFactors)
    (hd : p ∣ ∏ q ∈ S, q ^ m.factorization q) : p ∈ S := by
  obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hq))).mp
    (hp.dvd_of_dvd_pow hdiv)
  exact he.symm ▸ hq

private theorem parts_coprime (m t : ℕ) :
    Nat.Coprime (∏ p ∈ m.primeFactors with p ≤ t, p ^ m.factorization p)
      (∏ p ∈ m.primeFactors with t < p, p ^ m.factorization p) := by
  apply Nat.coprime_of_dvd
  intro p hp hd he
  exact (Finset.mem_filter.mp (prime_in_part hp (Finset.filter_subset _ _) he)).2.not_ge
    (Finset.mem_filter.mp (prime_in_part hp (Finset.filter_subset _ _) hd)).2

-- Every prime appears at most once in the radical. Both m and the product
-- of q - 1 over its primes divide phi(m) times that radical.
private theorem phi_rad (m p d : ℕ) (hm : 0 < m) (hp : p.Prime) (hd : 0 < d)
    (hdiv : d ∣ m.totient * (∏ q ∈ m.primeFactors, q)) :
    d.factorization p ≤ m.totient.factorization p + 1 := by
  have hq : ∀ q ∈ m.primeFactors, 0 < q := fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have hrad : 0 < (∏ q ∈ m.primeFactors, q) := Finset.prod_pos hq
  have hb : (∏ q ∈ m.primeFactors, q).factorization p ≤ 1 := by
    rw [Nat.factorization_prod_apply (fun q h => (hq q h).ne')]
    calc
      _ ≤ ∑ q ∈ m.primeFactors, if q = p then 1 else 0 := by
        apply Finset.sum_le_sum
        intro q h
        split
        · next he => rw [he, hp.factorization_self]
        · next he =>
            exact (Nat.factorization_eq_zero_of_not_dvd
              ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors h)).not.mpr
                (Ne.symm he))).le
      _ ≤ 1 := by simp; split <;> decide
  have hphi := Nat.totient_pos.mpr hm
  have h := (Nat.factorization_le_iff_dvd hd.ne' (Nat.mul_pos hphi hrad).ne').mpr hdiv
  rw [Nat.factorization_mul hphi.ne' hrad.ne'] at h
  exact (h p).trans (Nat.add_le_add_left hb _)

private theorem phi_exp (m p : ℕ) (hm : 0 < m) (hp : p.Prime) :
    m.factorization p ≤ m.totient.factorization p + 1 := by
  apply phi_rad m p m hm hp hm
  rw [Nat.totient_mul_prod_primeFactors]
  exact dvd_mul_right _ _

private theorem phi_count (m : ℕ) (hm : 0 < m) :
    m.primeFactors.card ≤ m.totient.factorization 2 + 2 := by
  let S := m.primeFactors.erase 2
  have hdiv : 2 ^ S.card ∣ (∏ q ∈ m.primeFactors, (q - 1)) := by
    have h : (∏ _q ∈ S, (2 : ℕ)) ∣ (∏ q ∈ S, (q - 1)) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ ?_
      intro q hq
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      exact even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors hmem).even_sub_one hne)
    rw [Finset.prod_const] at h
    exact h.trans (Finset.prod_dvd_prod_of_subset S m.primeFactors (fun q => q - 1) (Finset.erase_subset _ _))
  have he : 2 ^ S.card ∣ m.totient * (∏ q ∈ m.primeFactors, q) := by
    rw [Nat.totient_mul_prod_primeFactors]
    exact dvd_mul_of_dvd_right hdiv m
  have hc := phi_rad m 2 (2 ^ S.card) hm Nat.prime_two (by positivity) he
  rw [Nat.factorization_pow_self Nat.prime_two] at hc
  have hs : m.primeFactors ⊆ insert 2 S := by
    intro p hp
    by_cases h : p = 2
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h, hp⟩))
  have hcard := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  omega

private theorem small_phi (m t : ℕ)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ t)
    (q : ℕ) (hq : q.Prime) (hd : q ∣ m.totient) : q ≤ t := by
  have hh := dvd_mul_of_dvd_left hd (∏ p ∈ m.primeFactors, p)
  rw [Nat.totient_mul_prod_primeFactors] at hh
  rcases hq.dvd_mul.mp hh with h | h
  · exact hs q hq h
  · obtain ⟨p, hp, hd'⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hpp.one_lt) hd').trans
      ((Nat.sub_le _ _).trans (hs p hpp hdvd))

private theorem large_dvd (m t : ℕ) (hm : 0 < m) :
    (∏ p ∈ m.primeFactors with t < p, p ^ m.factorization p) ∣ m :=
  ⟨_, (split_at m t hm).symm.trans (Nat.mul_comm _ _)⟩

-- Small factors of u cannot contribute any large prime to phi(u).
-- If the large part of u is nontrivial, at least a factor of two is lost.
private theorem high_phi (u s : ℕ) (hu : 0 < u) (hs : 2 ≤ s) :
    let y := ∏ p ∈ u.totient.primeFactors with s < p, p ^ u.totient.factorization p
    y ≤ 1 ∨ 2 * y ≤ ∏ p ∈ u.primeFactors with s < p, p ^ u.factorization p := by
  let L := ∏ p ∈ u.primeFactors with p ≤ s, p ^ u.factorization p
  let H := ∏ p ∈ u.primeFactors with s < p, p ^ u.factorization p
  let y := ∏ p ∈ u.totient.primeFactors with s < p, p ^ u.totient.factorization p
  have he : L * H = u := split_at u s hu
  have hh : 0 < H := Nat.pos_of_dvd_of_pos (large_dvd u s hu) hu
  have hy : ∀ q : ℕ, q.Prime → q ∣ y → s < q := fun _ hq hd =>
    (Finset.mem_filter.mp (prime_in_part hq (Finset.filter_subset _ _) hd)).2
  have hcop : Nat.Coprime y L.totient := by
    apply Nat.coprime_of_dvd
    intro q hq h1 h2
    refine (hy q hq h1).not_ge (small_phi L s ?_ q hq h2)
    intro p hp hd
    exact (Finset.mem_filter.mp (prime_in_part hp (Finset.filter_subset _ _) hd)).2
  have hdiv : y ∣ H.totient := by
    apply hcop.dvd_of_dvd_mul_left
    rw [← Nat.totient_mul (show L.Coprime H from parts_coprime u s), he]
    exact large_dvd _ _ (Nat.totient_pos.mpr hu)
  by_cases h : 2 < H
  · right
    have h2 : Nat.Coprime 2 y :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => (hy 2 Nat.prime_two hd).not_ge hs)
    have hd := h2.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (Nat.totient_even h)) hdiv
    exact (Nat.le_of_dvd (Nat.totient_pos.mpr hh) hd).trans (Nat.totient_le H)
  · left
    have hl' : H = 1 ∨ H = 2 := by omega
    have he' : H.totient = 1 := by
      rcases hl' with h' | h' <;> rw [h'] <;> decide
    exact Nat.le_of_dvd (by decide) (he' ▸ hdiv)

-- Passing beyond sigma of the low part leaves only contributions from
-- the rough part. Its divisor sum divides the full divisor sum.
private theorem contract (m T t s b : ℕ) (hm : 0 < m) (ht : T ≤ t)
    (rough : ∀ z : ℕ, 0 < z → (∀ p ∈ z.primeFactors, T < p) →
      (divisorSum z).primeFactors.card ≤ b → 2 * divisorSum z ≤ 3 * z)
    (hc : (divisorSum m).primeFactors.card ≤ b)
    (hx : ArithmeticFunction.sigma 1
      (∏ p ∈ m.primeFactors with p ≤ t, p ^ m.factorization p) ≤ s) :
    2 * (∏ p ∈ (divisorSum m).primeFactors with s < p,
      p ^ (divisorSum m).factorization p) ≤
      3 * (∏ p ∈ m.primeFactors with t < p, p ^ m.factorization p) := by
  let L := ∏ p ∈ m.primeFactors with p ≤ t, p ^ m.factorization p
  let H := ∏ p ∈ m.primeFactors with t < p, p ^ m.factorization p
  let u := divisorSum m
  let z := ∏ p ∈ u.primeFactors with s < p, p ^ u.factorization p
  have he : L * H = m := split_at m t hm
  have hl : 0 < L := Nat.pos_of_dvd_of_pos ⟨H, he.symm⟩ hm
  have hh : 0 < H := Nat.pos_of_dvd_of_pos (large_dvd m t hm) hm
  have hu : 0 < u := by
    rw [show u = ArithmeticFunction.sigma 1 m from divisorSum_eq m]
    exact ArithmeticFunction.sigma_pos 1 m hm.ne'
  have hcop : Nat.Coprime z (ArithmeticFunction.sigma 1 L) := by
    apply Nat.coprime_of_dvd
    intro p hp hd he'
    have hgt : s < p := (Finset.mem_filter.mp
      (prime_in_part hp (Finset.filter_subset _ _) hd)).2
    exact hgt.not_ge ((Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 L hl.ne') he').trans hx)
  have heq : u = ArithmeticFunction.sigma 1 L * ArithmeticFunction.sigma 1 H := by
    calc
      _ = ArithmeticFunction.sigma 1 (L * H) := by rw [he]; exact divisorSum_eq _
      _ = _ := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (parts_coprime m t)
  have hdiv : z ∣ ArithmeticFunction.sigma 1 H := by
    apply hcop.dvd_of_dvd_mul_left
    rw [← heq]
    exact large_dvd u s hu
  have hd : divisorSum H ∣ u := by
    rw [heq, divisorSum_eq]
    exact dvd_mul_left _ _
  have hc' : (divisorSum H).primeFactors.card ≤ b :=
    (Finset.card_le_card (Nat.primeFactors_mono hd hu.ne')).trans hc
  have hrough : ∀ p ∈ H.primeFactors, T < p := by
    intro p hp
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact ht.trans_lt (Finset.mem_filter.mp
      (prime_in_part hpp (Finset.filter_subset _ _) hdvd)).2
  have hz : z ≤ divisorSum H := by
    rw [divisorSum_eq]
    exact Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 H hh.ne') hdiv
  exact (Nat.mul_le_mul_left 2 hz).trans (rough H hh hrough hc')

private theorem low_bound (x : ℕ → ℕ)
    (hexp : ∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ k, (x k).factorization p ≤ b) (t : ℕ) :
    ∃ D : ℕ, ∀ k, (∏ p ∈ (x k).primeFactors with p ≤ t, p ^ (x k).factorization p) ≤ D := by
  have aux : ∀ p : ℕ, ∃ b : ℕ, p.Prime → ∀ k, (x k).factorization p ≤ b := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨b, hb⟩ := hexp p hp
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose b hb using aux
  refine ⟨∏ p ∈ Finset.Icc 1 t, p ^ b p, fun k => ?_⟩
  let S := (x k).primeFactors.filter (· ≤ t)
  have hsub : S ⊆ Finset.Icc 1 t := by
    intro p hp
    exact Finset.mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos,
        (Finset.mem_filter.mp hp).2⟩
  calc
    _ ≤ ∏ p ∈ S, p ^ b p := by
      apply Finset.prod_le_prod'
      intro p hp
      have h := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact Nat.pow_le_pow_right h.pos (hb p h k)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => Nat.one_le_pow _ _ (Finset.mem_Icc.mp hp).1)

-- Odd values y are followed by phi(y), then by sigma(phi(y)).
private theorem uniform_step (y : ℕ → ℕ) (b T : ℕ) (hpos : ∀ k, 0 < y k)
    (hstep : ∀ k, y (k + 1) = divisorSum (y k).totient)
    (hcnt : ∀ k, (y k).primeFactors.card ≤ b)
    (hexp : ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ k, (y k).totient.factorization p ≤ a)
    (rough : ∀ z : ℕ, 0 < z → (∀ p ∈ z.primeFactors, T < p) →
      (divisorSum z).primeFactors.card ≤ b → 2 * divisorSum z ≤ 3 * z)
    (t : ℕ) (ht : max T 2 ≤ t) :
    ∃ s : ℕ, t ≤ s ∧ ∀ k : ℕ,
      (∏ p ∈ (y (k + 1)).primeFactors with s < p, p ^ (y (k + 1)).factorization p) ≤ 1 ∨
      4 * (∏ p ∈ (y (k + 1)).primeFactors with s < p, p ^ (y (k + 1)).factorization p) ≤
        3 * (∏ p ∈ (y k).primeFactors with t < p, p ^ (y k).factorization p) := by
  obtain ⟨D, hD⟩ := low_bound (fun k => (y k).totient) hexp t
  let s := max t ((Finset.range (D + 1)).sup (fun a => ArithmeticFunction.sigma 1 a))
  refine ⟨s, le_max_left _ _, fun k => ?_⟩
  obtain ⟨ht', h2⟩ := max_le_iff.mp ht
  have hc := hcnt (k + 1)
  rw [hstep k] at hc ⊢
  have hx := contract (y k).totient T t s b (Nat.totient_pos.mpr (hpos k)) ht' rough hc
    (le_trans (Finset.le_sup (f := fun a => ArithmeticFunction.sigma 1 a)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hD k)))) (le_max_right _ _))
  rcases high_phi (y k) t (hpos k) h2 with h | h
  · left
    omega
  · right
    omega

-- Iterate the cutoff change. On an interval ending at a sufficiently large record,
-- every tail can be made smaller than any prescribed fraction of the record.
private theorem amplify (x : ℕ → ℕ) (tail : ℕ → ℕ → ℕ) (T : ℕ)
    (hle : ∀ k t, tail k t ≤ x k)
    (hstep : ∀ t, T ≤ t → ∃ s, t ≤ s ∧ ∀ k, tail (k + 1) s ≤ 1 ∨
      4 * tail (k + 1) s ≤ 3 * tail k t)
    (t : ℕ) (ht : T ≤ t) (j : ℕ) :
    ∃ s, t ≤ s ∧ ∀ r, (j + 3) * (x 0 + 1) ≤ x r → (∀ k, k ≤ r → x k ≤ x r) →
      ∀ k, k ≤ r → (j + 3) * tail k s ≤ 3 * x r := by
  induction j with
  | zero =>
    refine ⟨t, le_rfl, fun r _ hr k hk => ?_⟩
    exact Nat.mul_le_mul_left 3 ((hle k t).trans (hr k hk))
  | succ j ih =>
    obtain ⟨u, hu, ih⟩ := ih
    obtain ⟨s, hs, h⟩ := hstep u (ht.trans hu)
    refine ⟨s, hu.trans hs, fun r hb hr k hk => ?_⟩
    have hsmall : ∀ a, a ≤ x 0 + 1 → (j + 1 + 3) * a ≤ 3 * x r := by
      intro a ha
      exact (Nat.mul_le_mul_left _ ha).trans (hb.trans (by omega))
    cases k with
    | zero => exact hsmall _ ((hle 0 s).trans (Nat.le_succ _))
    | succ k =>
      rcases h k with h1 | h4
      · exact hsmall _ (h1.trans (by omega))
      · have hb' : (j + 3) * (x 0 + 1) ≤ x r :=
          (Nat.mul_le_mul_right _ (by omega : j + 3 ≤ j + 1 + 3)).trans hb
        have hi := ih r hb' hr k (by omega)
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
        calc
          _ = (j + 1 + 3) * (4 * tail (k + 1) s) := by ring
          _ ≤ (j + 1 + 3) * (3 * tail k u) := Nat.mul_le_mul_left _ h4
          _ = ((j + 1 + 3) * 3) * tail k u := by ring
          _ ≤ (4 * (j + 3)) * tail k u :=
            Nat.mul_le_mul_right _ (by omega)
          _ = 4 * ((j + 3) * tail k u) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hi

private theorem gain_prime (m t s : ℕ) (ht : t ≤ s)
    (h : (∏ p ∈ m.primeFactors with s < p, p ^ m.factorization p) <
      (∏ p ∈ m.primeFactors with t < p, p ^ m.factorization p)) :
    (m.primeFactors.filter (· ≤ t)).card < (m.primeFactors.filter (· ≤ s)).card := by
  apply Finset.card_lt_card
  constructor
  · intro p hp
    obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, hle.trans ht⟩
  · intro hsub
    have he : m.primeFactors.filter (s < ·) = m.primeFactors.filter (t < ·) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · exact fun h' => ⟨h'.1, ht.trans_lt h'.2⟩
      · rintro ⟨hp, hgt⟩
        refine ⟨hp, lt_of_not_ge (fun hle => ?_)⟩
        exact hgt.not_ge (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hp, hle⟩))).2
    exact h.ne (by rw [he])

-- If record values were unbounded, large records would contain arbitrarily
-- many distinct small primes. The cutoff is allowed to depend on that number.
private theorem orbit_bounded (x : ℕ → ℕ) (b T : ℕ) (hpos : ∀ k, 0 < x k)
    (hstep : ∀ t, T ≤ t → ∃ s, t ≤ s ∧ ∀ k,
      (∏ p ∈ (x (k + 1)).primeFactors with s < p, p ^ (x (k + 1)).factorization p) ≤ 1 ∨
      4 * (∏ p ∈ (x (k + 1)).primeFactors with s < p, p ^ (x (k + 1)).factorization p) ≤
        3 * (∏ p ∈ (x k).primeFactors with t < p, p ^ (x k).factorization p))
    (hcnt : ∀ k, (x k).primeFactors.card ≤ b)
    (hexp : ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ k, (x k).factorization p ≤ a) :
    ∃ K : ℕ, ∀ k, x k < K := by
  let tail := fun k t : ℕ => ∏ p ∈ (x k).primeFactors with t < p, p ^ (x k).factorization p
  have hle : ∀ k t, tail k t ≤ x k := fun k t =>
    Nat.le_of_dvd (hpos k) (large_dvd (x k) t (hpos k))
  have hlim := amplify x tail T hle hstep
  have many : ∀ j : ℕ, ∃ t K : ℕ, T ≤ t ∧ ∀ r, K ≤ x r →
      (∀ k, k ≤ r → x k ≤ x r) → j ≤ ((x r).primeFactors.filter (· ≤ t)).card := by
    intro j
    induction j with
    | zero => exact ⟨T, 0, le_rfl, fun _ _ _ => Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨t, K, ht, ih⟩ := ih
      obtain ⟨D, hD⟩ := low_bound x hexp t
      obtain ⟨s, hs, hsmall⟩ := hlim t ht (3 * D)
      refine ⟨s, max K ((3 * D + 3) * (x 0 + 1)), ht.trans hs, fun r hK hr => ?_⟩
      obtain ⟨h1, h2⟩ := max_le_iff.mp hK
      have hx : x r ≤ D * tail r t := by
        exact (split_at (x r) t (hpos r)).symm.le.trans (Nat.mul_le_mul_right _ (hD r))
      have hp : 0 < tail r t := Nat.pos_of_dvd_of_pos
        (large_dvd (x r) t (hpos r)) (hpos r)
      have hh : tail r s < tail r t := by
        by_contra! h
        have ha := (Nat.mul_le_mul_left (3 * D + 3) h).trans (hsmall r h2 hr r le_rfl)
        have hb := ha.trans (Nat.mul_le_mul_left 3 hx)
        rw [Nat.add_mul, Nat.mul_assoc] at hb
        omega
      exact Nat.succ_le_of_lt ((ih r h1 hr).trans_lt (gain_prime (x r) t s hs hh))
  obtain ⟨t, K, _, hk⟩ := many (b + 1)
  refine ⟨K, fun k => ?_⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.range (k + 1)) x
    ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  have hkr := hmax k (Finset.mem_range.mpr (Nat.lt_succ_self _))
  by_contra! h
  have hmany := hk r (h.trans hkr) (fun i hi =>
    hmax i (Finset.mem_range.mpr (hi.trans_lt (Finset.mem_range.mp hr))))
  exact Nat.not_succ_le_self b (hmany.trans ((Finset.card_filter_le _ _).trans (hcnt r)))

private theorem periodic_of_repeat (n i j : ℕ) (hlt : i < j)
    (he : pouletSeq n (2 * i) = pouletSeq n (2 * j)) :
    ∃ N P : ℕ, 0 < P ∧ ∀ k, N ≤ k → pouletSeq n k = pouletSeq n (k + P) := by
  have same : ∀ a, pouletSeq n (2 * i + a) = pouletSeq n (2 * j + a) := by
    intro a
    induction a with
    | zero => exact he
    | succ a ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, pouletSeq, pouletSeq, ih]
      simp [Nat.even_add]
  refine ⟨2 * i, 2 * (j - i), by omega, fun k hk => ?_⟩
  have h := same (k - 2 * i)
  rw [show 2 * i + (k - 2 * i) = k by omega,
    show 2 * j + (k - 2 * i) = k + 2 * (j - i) by omega] at h
  exact h

def H1 : Prop := ∀ b : ℕ, ∃ T : ℕ, ∀ m : ℕ, 0 < m →
  (∀ p ∈ m.primeFactors, T < p) → (divisorSum m).primeFactors.card ≤ b →
  2 * divisorSum m ≤ 3 * m

/-- For each fixed prime separately, its exponents at even times stay bounded. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ k : ℕ,
  (pouletSeq n (2 * k)).factorization p ≤ b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a032450.main := by
  intro h1 h2 n
  by_cases hn : n = 0
  · subst n
    apply periodic_of_repeat 0 0 1 (by decide)
    rw [show 2 * 1 = 2 * (0 + 1) by rfl, two_steps]
    simp [pouletSeq, divisorSum]
  have hn' := Nat.pos_of_ne_zero hn
  let x := fun k => pouletSeq n (2 * k)
  let y := fun k => divisorSum (x k)
  have hxy : ∀ k, x (k + 1) = (y k).totient := two_steps n
  have hstep : ∀ k, y (k + 1) = divisorSum (y k).totient := fun k =>
    congrArg divisorSum (hxy k)
  have hpos : ∀ k, 0 < y k := by
    intro k
    induction k with
    | zero =>
      change 0 < divisorSum n
      rw [divisorSum_eq]
      exact ArithmeticFunction.sigma_pos 1 _ hn
    | succ k ih =>
      rw [hstep, divisorSum_eq]
      exact ArithmeticFunction.sigma_pos 1 _ (Nat.totient_pos.mpr ih).ne'
  have hexp : ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ k, (y k).totient.factorization p ≤ a := by
    intro p hp
    obtain ⟨a, ha⟩ := h2 n hn' p hp
    exact ⟨a, fun k => by rw [← hxy]; exact ha (k + 1)⟩
  have hyexp : ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ k, (y k).factorization p ≤ a := by
    intro p hp
    obtain ⟨a, ha⟩ := hexp p hp
    exact ⟨a + 1, fun k =>
      (phi_exp (y k) p (hpos k) hp).trans (Nat.add_le_add_right (ha k) 1)⟩
  obtain ⟨b, hb⟩ := hexp 2 Nat.prime_two
  have hc : ∀ k, (y k).primeFactors.card ≤ b + 2 := fun k =>
    (phi_count (y k) (hpos k)).trans (Nat.add_le_add_right (hb k) 2)
  obtain ⟨T, hT⟩ := h1 (b + 2)
  have hs := uniform_step y (b + 2) T hpos hstep hc hexp hT
  obtain ⟨K, hK⟩ := orbit_bounded y (b + 2) (max T 2) hpos hs hc hyexp
  let f : ℕ → Fin K := fun k => ⟨y k, hK k⟩
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq : y i = y j := congrArg Fin.val he
  have hrepeat : x (i + 1) = x (j + 1) := by rw [hxy, hxy, heq]
  rcases hij.lt_or_gt with h | h
  · exact periodic_of_repeat n (i + 1) (j + 1) (by omega) hrepeat
  · exact periodic_of_repeat n (j + 1) (i + 1) (by omega) hrepeat.symm

end OMA.R_oeis_a032450_R2
