import OMAStatements.S_oeis_a226476_c2

-- Reduction oeis-a226476-c2.R1 of the infinitude question for OEIS A226476
-- Credit: @Palmer-LOL
-- Source: https://oeis.org/A226476 (Michel Lagneau)

namespace OMA.R_oeis_a226476_c2_R1

/-
Write m = a*p^e with p prime and not dividing a. The ordered list of divisors
of p*m merges the divisors of a with p times the divisors of m. We seek two
prefixes ending at t and s whose union after scaling is still a prefix.
The two strict inequalities in H1 express precisely this condition.

Let C and E be the corresponding sums before scaling. The hit test is
p ∣ C and m ∣ C/p + E. Thus from a fixed m, primes already dividing m can
be tried directly. Every other candidate p divides a prefix sum of m itself.
The search is finite for each m. Unbounded hits remain an open hypothesis.

For n = 24 take a = 8, p = 3, e = 0, t = 8, s = 2. Here C = 15 and E = 3.
For n = 42336 take a = 864, p = 7, e = 1, t = 864, s = 756.
-/
def H1 : Prop :=
  ∀ B : ℕ, ∃ a p e t s : ℕ, 0 < a ∧ B < a * p ^ e ∧ p.Prime ∧ ¬ p ∣ a ∧
    t ∈ a.divisors ∧ s ∈ (a * p ^ e).divisors ∧
    (∀ d ∈ a.divisors, t < d → p * s < d) ∧
    (∀ d ∈ (a * p ^ e).divisors, s < d → t < p * d) ∧
    p ∣ (∑ d ∈ a.divisors.filter (fun d => d ≤ t), d) ∧
    a * p ^ e ∣ (∑ d ∈ a.divisors.filter (fun d => d ≤ t), d) / p +
      ∑ d ∈ (a * p ^ e).divisors.filter (fun d => d ≤ s), d

-- The finite complementary-divisor identity, independent of the prime search.
def H2 : Prop :=
  ∀ n r : ℕ, r ∈ n.divisors →
    ∑ d ∈ n.divisors.filter (fun d => n / r ≤ d), (1 / (d : ℚ)) =
      ((∑ d ∈ n.divisors.filter (fun d => d ≤ r), d : ℕ) : ℚ) / (n : ℚ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6cf161877164c6430a7c6dcd2d269eff611912d9/reductions/OeisA17666.conjecture.R1.lean#L56-L75 (via LTS Wiki)
lemma practical_prime_layer {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (e : ℕ) :
    (c * p ^ (e + 1)).divisors =
      c.divisors ∪ ((c * p ^ e).divisors.image (p * ·)) := by
  have hn : c * p ^ (e + 1) ≠ 0 := Nat.mul_ne_zero hc.ne' (pow_ne_zero _ hp.ne_zero)
  have hn' : c * p ^ e ≠ 0 := Nat.mul_ne_zero hc.ne' (pow_ne_zero _ hp.ne_zero)
  have he : c * p ^ (e + 1) = p * (c * p ^ e) := by rw [pow_succ]; ac_rfl
  ext d
  simp only [Finset.mem_union, Nat.mem_divisors, hn, hn', hc.ne', ne_eq,
    not_false_eq_true, and_true, Finset.mem_image]
  constructor
  · intro h
    by_cases hpd : p ∣ d
    · obtain ⟨u, rfl⟩ := hpd
      rw [he] at h
      exact Or.inr ⟨u, Nat.dvd_of_mul_dvd_mul_left hp.pos h, rfl⟩
    · exact Or.inl (((hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right _).dvd_of_dvd_mul_right h)
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact dvd_mul_of_dvd_left h _
    · rw [he]
      exact Nat.mul_dvd_mul_left p hu

lemma merge_prefixes {a m p t s : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a)
    (hu : (p * m).divisors = a.divisors ∪ m.divisors.image (p * ·))
    (hl : ∀ d ∈ a.divisors, t < d → p * s < d)
    (hr : ∀ d ∈ m.divisors, s < d → t < p * d) :
    (∑ d ∈ (p * m).divisors.filter (fun d => d ≤ max t (p * s)), d) =
    (∑ d ∈ a.divisors.filter (fun d => d ≤ t), d) +
      p * ∑ d ∈ m.divisors.filter (fun d => d ≤ s), d := by
  let l := a.divisors.filter (fun d => d ≤ t)
  let r := m.divisors.filter (fun d => d ≤ s)
  have hf : (p * m).divisors.filter (fun d => d ≤ max t (p * s)) =
      l ∪ r.image (p * ·) := by
    rw [hu]
    ext d
    simp only [l, r, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hd | ⟨j, hj, rfl⟩, h⟩
      · refine Or.inl ⟨hd, le_of_not_gt fun htd => ?_⟩
        exact (not_lt_of_ge h) (max_lt htd (hl d hd htd))
      · refine Or.inr ⟨j, ⟨hj, le_of_not_gt fun hsj => ?_⟩, rfl⟩
        exact (not_lt_of_ge h) (max_lt (hr j hj hsj) (Nat.mul_lt_mul_of_pos_left hsj hp.pos))
    · rintro (⟨hd, hdt⟩ | ⟨j, ⟨hj, hjs⟩, rfl⟩)
      · exact ⟨Or.inl hd, hdt.trans (le_max_left _ _)⟩
      · exact ⟨Or.inr ⟨j, hj, rfl⟩, (Nat.mul_le_mul_left p hjs).trans (le_max_right _ _)⟩
  have hdisj : Disjoint l (r.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd'
    exact hpa (dvd_trans (dvd_mul_right p j)
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1)
  rw [hf, Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
  exact fun _ _ _ _ h => Nat.mul_left_cancel hp.pos h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226476_c2.main := by
  intro supply reciprocal
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨a, p, e, t, s, ha, hmB, hp, hpa, ht, hs, hl, hr, hC, z, hz⟩ := supply B
  let m := a * p ^ e
  have hm : 0 < m := (Nat.zero_le B).trans_lt hmB
  have hn : 0 < p * m := Nat.mul_pos hp.pos hm
  have hu : (p * m).divisors = a.divisors ∪ m.divisors.image (p * ·) := by
    rw [show p * m = a * p ^ (e + 1) by unfold m; rw [pow_succ]; ac_rfl]
    exact practical_prime_layer ha hp e
  have hcut : max t (p * s) ∈ (p * m).divisors := by
    rw [hu]
    rcases le_total t (p * s) with h | h
    · rw [max_eq_right h]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
    · rw [max_eq_left h]
      exact Finset.mem_union_left _ ht
  have heq : (∑ d ∈ (p * m).divisors.filter (fun d => d ≤ max t (p * s)), d) =
      p * m * z := by
    rw [merge_prefixes hp hpa hu hl hr, Nat.mul_assoc, ← hz, Nat.mul_add, Nat.mul_div_cancel' hC]
  apply (not_le_of_gt (hmB.trans_le (Nat.le_mul_of_pos_left m hp.pos)))
  apply hB
  refine ⟨hn, p * m / max t (p * s), ?_, z, ?_⟩
  · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hcut).1, hn.ne'⟩
  · rw [reciprocal _ _ hcut, heq, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

end OMA.R_oeis_a226476_c2_R1
