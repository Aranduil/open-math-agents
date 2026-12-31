import OMAStatements.S_oeis_a050327

/-!
The ninth primorial has 21,147 distinct squarefree factorizations. The smaller integer
116,396,280 = 2³ · 3² · 5 · 7 · 11 · 13 · 17 · 19 has 21,176.
If `p` is a prime not dividing `m`, deleting `p` from the factor containing it shows
f(p*m) = ∑ f(m/d) over the squarefree divisors d of m. Writing E for this sum, induction gives
E^k f (p*m) = E^(k+1) f m + k * E^k f m. Six uses of it, for the primes 5,...,19, turn both
values into the same combination of the numbers E^k f 138 and E^k f 72, which the kernel evaluates.
-/

namespace OMA.A050327
open Finset Nat OMA.S_oeis_a050327

/-- `e k` iterates the sum over squarefree divisors `k` times, starting from `f`. -/
def e : ℕ → ℕ → ℕ
  | 0, m => f m
  | k+1, m => ∑ T ∈ m.primeFactors.powerset, e k (m / ∏ p ∈ T, p)

def F (m : ℕ) := (m.divisors.filter λ d ↦ 1 < d ∧ Squarefree d).powerset.filter
  λ S ↦ ∏ d ∈ S, d = m

lemma mem_fac {m : ℕ} {S : Finset ℕ} :
    S ∈ F m ↔ (∀ d ∈ S, 1 < d ∧ Squarefree d) ∧ ∏ d ∈ S, d = m := by
  simp only [F, mem_filter, mem_powerset, subset_iff, mem_divisors]
  exact ⟨λ h ↦ ⟨λ d hd ↦ (h.1 hd).2, h.2⟩,
    λ h ↦ ⟨λ d hd ↦ ⟨⟨h.2 ▸ dvd_prod_of_mem _ hd, h.2 ▸ prod_ne_zero_iff.2 λ q t ↦ (h.1 q t).2.ne_zero⟩, h.1 d hd⟩, h.2⟩⟩

lemma facts {m : ℕ} {T : Finset ℕ} (h : T ∈ m.primeFactors.powerset) :
    (∀ q ∈ T, q.Prime) ∧ ∏ q ∈ T, q ∣ m ∧ Squarefree (∏ q ∈ T, q) := by
  have hT := mem_powerset.1 h
  have hp (q) (hq : q ∈ T) := prime_of_mem_primeFactors (hT hq)
  exact ⟨hp, (prod_dvd_prod_of_subset _ _ _ hT).trans m.prod_primeFactors_dvd,
    squarefree_prod_of_pairwise_isCoprime (λ a ha b hb h ↦ Nat.coprime_iff_isRelPrime.1
      ((coprime_primes (hp a ha) (hp b hb)).2 h)) λ a ha ↦ (hp a ha).squarefree⟩

/-- Removing `p` from the unique factor containing it leaves a squarefree divisor of `m`
and a factorization of the complementary divisor. -/
lemma f_mul {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) : f (p*m) = e 1 m := by
  have h0 : m ≠ 0 := by aesop
  symm
  change ∑ T ∈ m.primeFactors.powerset, #(F (m / ∏ p ∈ T, p)) = #(F (p*m))
  rw [← card_sigma]
  have key (x) (hx : x ∈ m.primeFactors.powerset.sigma λ T ↦ F (m / ∏ p ∈ T, p)) :=
    have a := facts (mem_sigma.1 hx).1
    have b := mem_fac.1 (mem_sigma.1 hx).2
    have w (d) (hd : d ∈ x.2) (h : p ∣ d) :=
      hm (h.trans ((b.2 ▸ dvd_prod_of_mem _ hd).trans (Nat.div_dvd_of_dvd a.2.1)))
    And.intro a (And.intro b w)
  refine card_bij (λ x _ ↦ insert (p * ∏ q ∈ x.1, q) x.2) ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨a,b,c⟩,⟨u,v⟩,w⟩ := key x hx
    refine mem_fac.2 ⟨?_, ?_⟩
    · intro d hd
      rcases mem_insert.1 hd with rfl | hd
      · exact ⟨hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ (c.ne_zero.bot_lt)),
          (Nat.squarefree_mul ((hp.coprime_iff_not_dvd).2 λ h ↦ hm (h.trans b))).2 ⟨hp.squarefree, c⟩⟩
      · exact u d hd
    · rw [prod_insert (λ h ↦ w _ h (dvd_mul_right _ _)), v, mul_assoc, Nat.mul_div_cancel' b]
  · intro x hx y hy (h : insert _ _ = insert _ _)
    obtain ⟨⟨a,b,c⟩,⟨u,v⟩,w⟩ := key x hx
    obtain ⟨⟨a',_,_⟩,_,w'⟩ := key y hy
    have hh := h ▸ mem_insert_self (p * ∏ q ∈ x.1, q) x.2
    have q := (mem_insert.1 hh).resolve_right λ h ↦ w' _ h (dvd_mul_right _ _)
    have q' := congrArg primeFactors (mul_left_cancel₀ hp.ne_zero q)
    rw [primeFactors_prod a, primeFactors_prod a'] at q'
    have := congrArg (·.erase (p * ∏ q ∈ x.1, q)) h
    rw [erase_insert (λ h ↦ w _ h (dvd_mul_right _ _)), q, erase_insert (λ h ↦ w' _ h (dvd_mul_right _ _))] at this
    exact Sigma.ext q' (heq_of_eq this)
  · intro S hS
    obtain ⟨u,v⟩ := mem_fac.1 hS
    obtain ⟨d,hd,c,rfl⟩ := hp.prime.exists_mem_finset_dvd (v ▸ dvd_mul_right p m)
    have hc := (u _ hd).2.of_mul_right
    rw [← mul_prod_erase _ _ hd, mul_assoc] at v
    have v' := mul_left_cancel₀ hp.ne_zero v
    have e := prod_primeFactors_of_squarefree hc
    refine ⟨⟨c.primeFactors, S.erase (p*c)⟩, mem_sigma.2 ⟨mem_powerset.2 (primeFactors_mono ⟨_, v'.symm⟩ h0), ?_⟩, ?_⟩
    · have hq : ∏ d ∈ S.erase (p*c), d = m / c := by
        rw [← v', Nat.mul_div_cancel_left _ (hc.ne_zero.bot_lt)]
      dsimp only
      rw [e]
      exact mem_fac.2
        ⟨λ d hd ↦ u _ (mem_of_mem_erase hd), hq⟩
    · dsimp only; rw [e, insert_erase hd]

lemma step {p : ℕ} (hp : p.Prime) : ∀ k {m}, ¬ p ∣ m →
    e k (p*m) = e (k+1) m + k * e k m
  | 0, m, hm => by simpa [e] using f_mul hp hm
  | k+1, m, hm => by
    have h0 : m ≠ 0 := by aesop
    have hn : p ∉ m.primeFactors := λ h ↦ hm (dvd_of_mem_primeFactors h)
    rw [e, primeFactors_mul hp.ne_zero h0, hp.primeFactors, singleton_union,
      sum_powerset_insert hn, ← sum_add_distrib, e, e, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl λ T hT ↦ ?_
    have hd := (facts hT).2.1
    rw [prod_insert (λ h ↦ hn (mem_powerset.1 hT h)), Nat.mul_div_mul_left _ _ hp.pos,
      Nat.mul_div_assoc _ hd, step hp k λ h ↦ hm (h.trans (Nat.div_dvd_of_dvd hd))]
    ring

lemma T {M : ℕ} (h : M.Coprime 1616615) : f (5*(7*(11*(13*(17*(19*M)))))) =
    e 6 M + 15 * e 5 M + 65 * e 4 M + 90 * e 3 M + 31 * e 2 M + e 1 M := by
  have g (p) (hp : p ∣ 1616615) (hq : p ≠ 1) : ¬ p ∣ M := λ q ↦ hq (eq_one_of_dvd_coprimes h q hp)
  change e 0 _ = _
  simp (disch := norm_num [Nat.Prime.dvd_mul] <;> apply g <;> decide) only [step]
  ring

def L (i : ℕ) := [2,3,5,7,11,13,17,19,23].getD i 0

lemma nth_L (i : ℕ) (hi : i < 9) : Nat.nth Nat.Prime i = L i :=
  have ⟨a, b⟩ := (by decide : ∀ i < 9, (L i).Prime ∧ Nat.count Nat.Prime (L i) = i) i hi
  (congrArg _ b).symm.trans (nth_count a)

lemma witness : IsA025487 116396280 := by
  refine ⟨by decide, λ i ↦ ?_⟩
  by_cases h : i < 8
  · rw [nth_L i (by omega), nth_L (i+1) (by omega)]
    exact (by decide +kernel : ∀ i < 8, (116396280).factorization (L (i+1)) ≤
      (116396280).factorization (L i)) i h
  · rw [factorization_eq_zero_of_not_dvd λ hd ↦ ?_]
    · exact Nat.zero_le _
    have := (prime_nth_prime (i+1)).dvd_factorial.1 (hd.trans (by decide : _ ∣ factorial 19))
    have := (nth_strictMono infinite_setOfPred_prime).monotone (by omega : 8 ≤ i+1)
    rw [nth_L 8 (by decide)] at this
    exact absurd (this.trans ‹_ ≤ 19›) (by decide)

end OMA.A050327

open OMA.A050327 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a050327.main) := by
  intro h
  have hp : OMA.S_oeis_a050327.primorial' 9 = 223092870 :=
    (Finset.prod_congr rfl λ i hi ↦ nth_L i (Finset.mem_range.1 hi)).trans (by decide)
  have := h 9 (by decide) _ witness (by rw [hp]; decide)
  have a := T (M := 72) (by decide)
  have b := T (M := 138) (by decide)
  norm_num only at a b
  rw [hp, a, b] at this
  revert this
  decide +kernel
