import OMAReductions.R_OeisA239957_conjecture_R1_H2_R1

-- Reduction OeisA239957.conjecture.R1.H2.R1.H2.R1 of step OeisA239957.conjecture.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
A short interval sieve for primitive roots of the form k² + 1

The finite calculation handles all odd primes through 2551. For larger
primes, descent and reciprocity convert a small prime in H1 into a
nonsquare in the interval. Write C(d) for the number of k in that
interval with (k² + 1)^((p−1)/(2d)) equal to minus one modulo p.

For odd squarefree d dividing p−1, C(d) counts precisely the nonsquares
that fail the order test at every prime dividing d. H2 controls the sum
of these counts at prime indices. If its upper bound could cover the
whole nonsquare set, H3 controls the adverse deviations at composite
indices. Inclusion-exclusion then leaves at least one survivor.
-/

namespace OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1

open Finset

private lemma residue_bounds {p k : ℕ} (hp : p.Prime)
    (hk : k ∈ Icc 1 (p - 2).sqrt) :
    k ^ 2 + 1 < p ∧ (k : ZMod p) ^ 2 + 1 ≠ 0 := by
  have hp2 := hp.two_le
  have ht := Nat.le_sqrt.mp (mem_Icc.mp hk).2
  have hl : k ^ 2 + 1 < p := by rw [sq]; omega
  refine ⟨hl, fun h => ?_⟩
  have hz : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := by push_cast; exact h
  exact hl.not_ge (Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp hz))

private lemma full_order {p : ℕ} (hp : p.Prime) {g : ZMod p} (hne : g ≠ 0)
    (hhalf : g ^ ((p-1) / 2) ≠ 1)
    (hodd : ∀ q ∈ (p-1).primeFactors.erase 2, g ^ ((p-1) / q) ≠ 1) :
    orderOf g = p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn := Nat.sub_pos_of_lt hp.one_lt
  apply orderOf_eq_of_pow_and_pow_div_prime hn (ZMod.pow_card_sub_one_eq_one hne)
  intro q hq hd
  by_cases h : q = 2
  · subst q
    exact hhalf
  · exact hodd q (mem_erase.mpr ⟨h, Nat.mem_primeFactors.mpr ⟨hq, hd, hn.ne'⟩⟩)

/-- Reduce a root of minus one to the shorter half of the interval. -/
private lemma short_root {m : ℕ} (hm : 1 < m) (a : ℕ) (ha : m ∣ a^2+1) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ m ∧ m ∣ k^2+1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 ha
  push_cast at hz
  have ht : a % m < m := Nat.mod_lt _ (by omega)
  have hroot : m ∣ (a % m)^2 + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    rwa [ZMod.natCast_mod]
  by_cases h : 2 * (a % m) ≤ m
  · refine ⟨a % m, ?_, h, hroot⟩
    by_contra! hzero
    rw [show a % m = 0 by omega] at hroot
    norm_num at hroot
    omega
  · refine ⟨m - a % m, by omega, by omega, ?_⟩
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub ht.le, ZMod.natCast_self,
      zero_sub, neg_sq, ZMod.natCast_mod, Nat.cast_one]
    exact hz

/-- If the short interval contains only squares, this propagates to every
small modulus admitting a square root of minus one, including composite moduli. -/
private lemma descend_square {p : ℕ} (hp : p.Prime)
    (hs : ∀ k ∈ Icc 1 (p-2).sqrt, IsSquare ((k : ZMod p)^2 + 1))
    (m : ℕ) (hm : 0 < m) (hb : m ≤ 2 * (p-2).sqrt + 1)
    (hr : ∃ a : ℕ, m ∣ a^2+1) : IsSquare (m : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hone : m = 1
    · rw [hone, Nat.cast_one]
      exact IsSquare.one
    obtain ⟨a, ha⟩ := hr
    obtain ⟨k, hk, hkm, hd⟩ := short_root (by omega : 1 < m) a ha
    have hin : k ∈ Icc 1 (p-2).sqrt := mem_Icc.mpr ⟨hk, by omega⟩
    obtain ⟨c, hc⟩ := hd
    have hcpos : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ Nat.succ_pos (k^2) : 0 < m*c)
    have hclt : c < m := by
      by_contra! hge
      nlinarith [Nat.mul_le_mul hkm (show 2*k ≤ c by omega)]
    have hcs := ih c hclt hcpos (by omega) ⟨k, m, by rw [hc, mul_comm]⟩
    have eq : (k : ZMod p)^2+1 = (m : ZMod p)*c := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → ZMod p) hc
    have hne : (c : ZMod p) ≠ 0 := by
      intro hz
      exact (residue_bounds hp hin).2 (by rw [eq, hz, mul_zero])
    have hsq := (hs k hin).div hcs
    rwa [eq, mul_div_cancel_right₀ _ hne] at hsq

private lemma have_seed {p : ℕ} (hp : p.Prime) (hbig : 2551 < p)
    (hseed : p % 8 = 1 ∨ p % 8 = 7 →
      ∃ r : ℕ, r.Prime ∧ r % 4 = 1 ∧ r ≤ 2 * (p-2).sqrt + 1 ∧ ¬ IsSquare (p : ZMod r)) :
    0 < ((Icc 1 (p-2).sqrt).filter fun k : ℕ =>
      ((k : ZMod p)^2+1)^((p-1)/2) ≠ 1).card := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : p ≠ 2 := by omega
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two hne)
  by_contra hn
  have hs : ∀ k ∈ Icc 1 (p-2).sqrt, IsSquare ((k : ZMod p)^2 + 1) := by
    intro k hk
    apply (ZMod.euler_criterion p (residue_bounds hp hk).2).mpr
    rw [show p/2 = (p-1)/2 by omega]
    by_contra h
    exact hn (card_pos.mpr ⟨k, mem_filter.mpr ⟨hk, h⟩⟩)
  have htwo : IsSquare (2 : ZMod p) := by
    have h := hs 1 (mem_Icc.mpr ⟨le_rfl, Nat.le_sqrt.mpr (by omega)⟩)
    norm_num at h
    exact h
  obtain ⟨r, hr, h4, hb, hns⟩ := hseed ((ZMod.exists_sq_eq_two_iff hne).mp htwo)
  let : Fact r.Prime := ⟨hr⟩
  apply hns
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 hne).mpr
  apply descend_square hp hs r hr.pos hb
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := r)).mpr (by omega)
  refine ⟨a.val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← ha, neg_add_cancel]

private lemma odd_indices {n : ℕ} {t : Finset ℕ} (ht : t ⊆ n.primeFactors.erase 2) :
    Odd (∏ q ∈ t, q) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert q t hq ih =>
    have h := mem_erase.mp (ht (mem_insert_self q t))
    rw [prod_insert hq]
    exact ((Nat.mem_primeFactors.mp h.2).1.odd_of_ne_two h.1).mul
      (ih (Subset.trans (subset_insert _ _) ht))

private lemma joint_pow {n : ℕ} {t : Finset ℕ} (ht : t ⊆ n.primeFactors)
    {G : Type} [Monoid G] {g : G} (hg : g^n = 1) :
    g^(n / ∏ q ∈ t, q) = 1 ↔ ∀ q ∈ t, g^(n/q) = 1 := by
  have hd : (∏ q ∈ t, q) ∣ n :=
    (prod_dvd_prod_of_subset _ _ (fun q => q) ht).trans (Nat.prod_primeFactors_dvd n)
  simp only [← orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h q hq
    exact h.trans (Nat.div_dvd_div_left hd (dvd_prod_of_mem (fun q => q) hq))
  · intro h
    have ho := orderOf_dvd_of_pow_eq_one hg
    rw [Nat.dvd_div_iff_mul_dvd hd, mul_comm, ← Nat.dvd_div_iff_mul_dvd ho]
    apply Finset.prod_primes_dvd
    · exact fun q hq => Nat.prime_iff.mp (Nat.mem_primeFactors.mp (ht hq)).1
    · intro q hq
      rw [Nat.dvd_div_iff_mul_dvd ho, mul_comm]
      exact Nat.mul_dvd_of_dvd_div (Nat.mem_primeFactors.mp (ht hq)).2.1 (h q hq)

/-- On nonsquares, several simultaneous obstructions collapse to a single
power congruence of odd squarefree index. -/
private lemma coset_iff {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {t : Finset ℕ} (ht : t ⊆ (p-1).primeFactors.erase 2)
    {g : ZMod p} (hg : g ≠ 0) :
    g ^ ((p-1) / (2 * ∏ q ∈ t, q)) = -1 ↔
      g ^ ((p-1)/2) ≠ 1 ∧ ∀ q ∈ t, g ^ ((p-1)/q) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  have hall := ZMod.pow_card_sub_one_eq_one hg
  have ht' : t ⊆ (p-1).primeFactors := ht.trans (erase_subset _ _)
  rw [← joint_pow ht' hall]
  let d := ∏ q ∈ t, q
  have hd : 2 * d ∣ p-1 := by
    have h2 : 2 ∈ (p-1).primeFactors := by
      have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2.ne')
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩
    have hnot : 2 ∉ t := fun h => notMem_erase _ _ (ht h)
    change 2 * (∏ q ∈ t, q) ∣ p-1
    rw [← prod_insert (f := fun q : ℕ => q) hnot]
    exact (prod_dvd_prod_of_subset _ _ (fun q => q) (insert_subset h2 ht')).trans
      (Nat.prod_primeFactors_dvd _)
  let e := (p-1) / (2*d)
  have hd' : d ∣ (p-1)/2 := Nat.dvd_div_of_mul_dvd hd
  have he2 : e * d = (p-1)/2 := by
    unfold e
    rw [← Nat.div_div_eq_div_mul, Nat.div_mul_cancel hd']
  have hed : e * 2 = (p-1)/d := by
    unfold e
    rw [mul_comm 2 d, ← Nat.div_div_eq_div_mul,
      Nat.div_mul_cancel (Nat.dvd_div_of_mul_dvd (by rwa [mul_comm] : d*2 ∣ p-1))]
  change g^e = -1 ↔ g^((p-1)/2) ≠ 1 ∧ g^((p-1)/d) = 1
  rw [← he2, ← hed, pow_mul, pow_mul]
  constructor
  · intro h
    rw [h, (odd_indices ht).neg_one_pow, neg_sq, one_pow]
    exact ⟨ZMod.neg_one_ne_one, rfl⟩
  · rintro ⟨hne, hsq⟩
    exact (sq_eq_one_iff.mp hsq).resolve_left (fun h => hne (by rw [h, one_pow]))

private lemma sieve_identity (X Q : Finset ℕ) (B : ℕ → ℕ → Prop)
    [∀ q k, Decidable (B q k)] :
    ((X.filter fun k => ∀ q ∈ Q, ¬ B q k).card : ℚ) =
      ∑ t ∈ Q.powerset, (-1 : ℚ)^t.card *
        ((X.filter fun k => ∀ q ∈ t, B q k).card : ℚ) := by
  have indic (t : Finset ℕ) (k : ℕ) (P : ℕ → ℕ → Prop)
      [∀ q k, Decidable (P q k)] :
      (if ∀ q ∈ t, P q k then (1 : ℚ) else 0) =
        ∏ q ∈ t, (if P q k then (1 : ℚ) else 0) := by
    by_cases h : ∀ q ∈ t, P q k
    · rw [if_pos h]
      exact (prod_eq_one (fun q hq => if_pos (h q hq))).symm
    · rw [if_neg h]
      push Not at h
      obtain ⟨q, hq, hn⟩ := h
      exact (prod_eq_zero hq (if_neg hn)).symm
  simp only [← sum_boole, mul_sum]
  rw [sum_comm (s := Q.powerset)]
  refine sum_congr rfl fun k _ => ?_
  rw [indic Q k (fun q k => ¬ B q k)]
  have hsub (q : ℕ) : (if ¬ B q k then (1 : ℚ) else 0) =
      1 - (if B q k then 1 else 0) := by by_cases h : B q k <;> simp [h]
  simp_rw [hsub]
  rw [prod_sub (fun _ => (1 : ℚ)) (fun q => if B q k then 1 else 0) Q]
  refine sum_congr rfl fun t _ => ?_
  rw [indic t k B, prod_const_one, mul_one]

/-- Multiplicity is an upper bound on the union, often enough even without
controlling intersections. -/
private lemma first_moment (X Q : Finset ℕ) (B : ℕ → ℕ → Prop)
    [∀ q k, Decidable (B q k)] (h : ∀ k ∈ X, ∃ q ∈ Q, B q k) :
    (X.card : ℚ) ≤ ∑ q ∈ Q, ((X.filter (B q)).card : ℚ) := by
  have sub : X ⊆ Q.biUnion (fun q => X.filter (B q)) := by
    intro k hk
    obtain ⟨q,hq,hb⟩ := h k hk
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hk,hb⟩⟩
  exact_mod_cast (card_le_card sub).trans card_biUnion_le

private lemma expansion (Q : Finset ℕ) (N : ℚ) :
    N * (∏ q ∈ Q, (1 - 1/(q : ℚ))) =
      ∑ t ∈ Q.powerset, (-1 : ℚ)^t.card * (N / (∏ q ∈ t, q : ℕ)) := by
  rw [prod_sub (fun _ => (1 : ℚ)) (fun q : ℕ => 1/(q : ℚ)) Q, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_const_one, mul_one, prod_div_distrib, prod_const_one, Nat.cast_prod]
  ring

private lemma split_sum (Q : Finset ℕ) (f : Finset ℕ → ℚ) (h0 : f ∅ = 0) :
    ∑ t ∈ Q.powerset, f t = (∑ q ∈ Q, f {q}) +
      ∑ t ∈ Q.powerset with 2 ≤ t.card, f t := by
  rw [← sum_filter_add_sum_filter_not Q.powerset (fun t => t.card = 1) f,
    ← powersetCard_eq_filter, powersetCard_one, sum_map]
  congr 1
  simp only [sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t = ∅
  · simp [ht, h0]
  · have := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
    exact if_congr (by omega) rfl rfl

/-- After centering at the nonsquare count divided by the index, the terms
of degree one consume at most 3/5 of the main term, and the adverse
higher terms at most 3/8. -/
private lemma positive_sieve (Q : Finset ℕ) (C : ℕ → ℚ)
    (hpos : 0 < C 1 * ∏ q ∈ Q, (1 - 1/(q : ℚ)))
    (hfirst : (∑ q ∈ Q, C q) ≤ C 1 * ((∑ q ∈ Q, 1/(q : ℚ)) +
      3/5 * ∏ q ∈ Q, (1 - 1/(q : ℚ))))
    (hhigher : (∑ t ∈ Q.powerset with 2 ≤ t.card,
      max 0 ((-1 : ℚ)^t.card *
        (C 1 / (∏ q ∈ t, q : ℕ) - C (∏ q ∈ t, q)))) ≤
      3/8 * (C 1 * ∏ q ∈ Q, (1 - 1/(q : ℚ)))) :
    0 < ∑ t ∈ Q.powerset, (-1 : ℚ)^t.card * C (∏ q ∈ t, q) := by
  let E (t : Finset ℕ) : ℚ :=
    (-1 : ℚ)^t.card * (C 1 / (∏ q ∈ t, q : ℕ) - C (∏ q ∈ t, q))
  have he : C 1 * (∏ q ∈ Q, (1 - 1/(q : ℚ))) -
      (∑ t ∈ Q.powerset, (-1 : ℚ)^t.card * C (∏ q ∈ t, q)) =
        ∑ t ∈ Q.powerset, E t := by
    rw [expansion, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => (mul_sub _ _ _).symm
  rw [split_sum Q E (by simp [E])] at he
  have he1 : (∑ q ∈ Q, E {q}) = (∑ q ∈ Q, C q) - C 1 * (∑ q ∈ Q, 1/(q : ℚ)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp [E, div_eq_mul_inv]
  have he2 : (∑ t ∈ Q.powerset with 2 ≤ t.card, E t) ≤
      3/8 * (C 1 * ∏ q ∈ Q, (1 - 1/(q : ℚ))) :=
    le_trans (sum_le_sum fun t _ => le_max_right 0 (E t)) hhigher
  rw [he1] at he
  linarith only [he, he2, hfirst, hpos]

private lemma sieve_survivor (X Q : Finset ℕ) (B : ℕ → ℕ → Prop)
    [∀ q k, Decidable (B q k)] (C : ℕ → ℚ)
    (hc : ∀ t ⊆ Q, ((X.filter fun k => ∀ q ∈ t, B q k).card : ℚ) =
      C (∏ q ∈ t, q))
    (hx : 0 < X.card) (hq : ∀ q ∈ Q, 1 < q)
    (hfirst : (∑ q ∈ Q, C q) ≤ C 1 * ((∑ q ∈ Q, 1/(q : ℚ)) +
      3/5 * ∏ q ∈ Q, (1 - 1/(q : ℚ))))
    (hhigher : 1 ≤ (∑ q ∈ Q, 1/(q : ℚ)) + 3/5 * (∏ q ∈ Q, (1 - 1/(q : ℚ))) →
      (∑ t ∈ Q.powerset with 2 ≤ t.card,
        max 0 ((-1 : ℚ)^t.card * (C 1 / (∏ q ∈ t, q : ℕ) - C (∏ q ∈ t, q)))) ≤
        3/8 * (C 1 * ∏ q ∈ Q, (1 - 1/(q : ℚ)))) :
    ∃ k ∈ X, ∀ q ∈ Q, ¬ B q k := by
  have hc1 : (X.card : ℚ) = C 1 := by simpa using hc ∅ (empty_subset Q)
  have hn : 0 < C 1 := by rw [← hc1]; exact_mod_cast hx
  by_contra! h
  have hm := first_moment X Q B h
  have he : (∑ q ∈ Q, ((X.filter (B q)).card : ℚ)) = ∑ q ∈ Q, C q := by
    refine sum_congr rfl fun q hmem => ?_
    simpa using hc {q} (singleton_subset_iff.mpr hmem)
  rw [hc1, he] at hm
  have hdense : 1 ≤ (∑ q ∈ Q, 1/(q : ℚ)) + 3/5 * (∏ q ∈ Q, (1 - 1/(q : ℚ))) := by
    apply (mul_le_mul_iff_right₀ hn).mp
    rw [mul_one]
    exact hm.trans hfirst
  have hpos : 0 < C 1 * (∏ q ∈ Q, (1 - 1/(q : ℚ))) := by
    refine mul_pos hn (prod_pos fun q hmem => sub_pos.mpr ?_)
    have hq1 : 1 < (q : ℚ) := by exact_mod_cast hq q hmem
    exact (div_lt_one (by linarith : 0 < (q : ℚ))).mpr hq1
  have hcpos : 0 < ((X.filter fun k => ∀ q ∈ Q, ¬ B q k).card : ℚ) := by
    rw [sieve_identity X Q B]
    have hh := positive_sieve Q C hpos hfirst (hhigher hdense)
    refine lt_of_lt_of_eq hh (sum_congr rfl fun t ht => ?_)
    rw [hc t (mem_powerset.mp ht)]
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < (X.filter fun k => ∀ q ∈ Q, ¬ B q k).card by
    exact_mod_cast hcpos)
  obtain ⟨hkX, hag⟩ := mem_filter.mp hk
  obtain ⟨q, hqQ, hbk⟩ := h k hkX
  exact hag q hqQ hbk

/-- A proper divisor or a short witness is checked at every
integer. For each factorization of p−1 one of the factors is at most 50,
so it suffices to test small divisors and their complements. -/
private lemma small_of_certificate {p : ℕ} (hp : p.Prime) (hl : 3 ≤ p) (hu : p ≤ 2551)
    (cert : (List.range' 3 2549).all (fun p =>
      (List.range' 2 49).any (fun d => decide (d < p) && p % d == 0) ||
      (List.range' 1 16).any (fun k =>
        decide (k^2 + 1 < p) && (List.range' 1 50).all (fun d =>
          decide (p-1 ≤ d) || (p-1) % d != 0 ||
          ((k^2+1)^d % p != 1 && (d == 1 || (k^2+1)^((p-1)/d) % p != 1))))) = true) :
    ∃ k : ℕ, k^2 + 1 < p ∧ orderOf ((k : ZMod p)^2 + 1) = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hmem : p ∈ List.range' 3 2549 := List.mem_range'.mpr ⟨p-3, by omega, by omega⟩
  have he := List.all_eq_true.mp cert p hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.all_eq_true, beq_iff_eq, bne_iff_ne] at he
  rcases he with ⟨d, hd, hdlt, hdvd⟩ | ⟨k, _, hkp, ht⟩
  · obtain ⟨i, _, hi⟩ := List.mem_range'.mp hd
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd)
    omega
  refine ⟨k,hkp,?_⟩
  have hne : (k : ZMod p)^2 + 1 ≠ 0 := by
    intro h
    have hzero : ((k^2+1 : ℕ) : ZMod p) = 0 := by push_cast; exact h
    exact hkp.not_ge (Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp hzero))
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hne)
  intro q hq hdiv hbad
  have hm : (k^2+1)^((p-1)/q) % p = 1 := by
    have eq : (((k^2+1)^((p-1)/q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact hbad
    exact Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq)
      (show (1 : ℕ) % p = 1 from Nat.mod_eq_of_lt hp.one_lt)
  have tests (d : ℕ) (hd1 : 1 ≤ d) (hdu : d ≤ 50) (hdlt : d < p-1) (hd : d ∣ p-1) :
      (k^2+1)^d % p ≠ 1 ∧ (d = 1 ∨ (k^2+1)^((p-1)/d) % p ≠ 1) := by
    have h := ht d (List.mem_range'.mpr ⟨d-1, by omega, by omega⟩)
    exact h.resolve_left (not_or.mpr ⟨hdlt.not_ge, not_not.mpr (Nat.dvd_iff_mod_eq_zero.mp hd)⟩)
  have hq2 := hq.two_le
  have hpos : 0 < (p-1)/q := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hq.pos
  have hlt : (p-1)/q < p-1 := Nat.div_lt_self (by omega) hq.one_lt
  by_cases hb : (p-1)/q ≤ 50
  · exact (tests _ hpos hb hlt (Nat.div_dvd_of_dvd hdiv)).1 hm
  have heq := Nat.mul_div_cancel' hdiv
  have hqs : q ≤ 50 := by
    by_contra! h
    have hlarge := Nat.mul_le_mul (show 51 ≤ q by omega) (show 51 ≤ (p-1)/q by omega)
    omega
  have hqlt : q < p-1 := by omega
  exact ((tests _ hq.pos hqs hqlt hdiv).2.resolve_left hq.ne_one) hm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma small_primes {p : ℕ} (hp : p.Prime) (hl : 3 ≤ p) (hu : p ≤ 2551) :
    ∃ k : ℕ, k^2 + 1 < p ∧ orderOf ((k : ZMod p)^2 + 1) = p-1 := by
  apply small_of_certificate hp hl hu
  decide +kernel

/-- For the primes where two is a square, detect a small prime congruent
to one modulo four at which p is a nonsquare. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2551 < p →
    (∀ a : ℕ, p ≠ 2^a+1) →
    (∀ r q : ℕ, q.Prime → Odd q → p ≠ 2^(r+1)*q+1) →
    p % 8 = 1 ∨ p % 8 = 7 →
    ∃ r : ℕ, r.Prime ∧ r % 4 = 1 ∧ r ≤ 2 * (p-2).sqrt + 1 ∧ ¬ IsSquare (p : ZMod r)

/-- Upper bound on the sum of the prime-index counts in the short interval. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2551 < p →
    (∀ a : ℕ, p ≠ 2^a+1) →
    (∀ r q : ℕ, q.Prime → Odd q → p ≠ 2^(r+1)*q+1) →
    let Q := (p-1).primeFactors.erase 2
    let C (d : ℕ) : ℚ := ((Icc 1 (p-2).sqrt).filter fun k : ℕ =>
      ((k : ZMod p)^2+1)^((p-1)/(2*d)) = -1).card
    (∑ q ∈ Q, C q) ≤ C 1 * ((∑ q ∈ Q, 1/(q : ℚ)) +
      3/5 * ∏ q ∈ Q, (1 - 1/(q : ℚ)))

/-- Where the first moment bound can reach the nonsquare count, bound the adverse
deviations for composite squarefree indices. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 2551 < p →
    (∀ a : ℕ, p ≠ 2^a+1) →
    (∀ r q : ℕ, q.Prime → Odd q → p ≠ 2^(r+1)*q+1) →
    let Q := (p-1).primeFactors.erase 2
    let C (d : ℕ) : ℚ := ((Icc 1 (p-2).sqrt).filter fun k : ℕ =>
      ((k : ZMod p)^2+1)^((p-1)/(2*d)) = -1).card
    1 ≤ (∑ q ∈ Q, 1/(q : ℚ)) + 3/5 * (∏ q ∈ Q, (1 - 1/(q : ℚ))) →
    (∑ t ∈ Q.powerset with 2 ≤ t.card,
      max 0 ((-1 : ℚ)^t.card * (C 1 / (∏ q ∈ t, q : ℕ) - C (∏ q ∈ t, q)))) ≤
      3/8 * (C 1 * ∏ q ∈ Q, (1 - 1/(q : ℚ)))

theorem main : H1 → H2 → H3 → OMA.R_OeisA239957_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3 p hp ha hb
  have hp2 : p ≠ 2 := ha 0
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have witness : ∃ k : ℕ, k^2 + 1 < p ∧ orderOf ((k : ZMod p)^2 + 1) = p-1 := by
    by_cases hsmall : p ≤ 2551
    · exact small_primes hp hp3 hsmall
    have hbig : 2551 < p := by omega
    let Q := (p-1).primeFactors.erase 2
    let g (k : ℕ) := (k : ZMod p)^2 + 1
    let X := (Icc 1 (p-2).sqrt).filter fun k : ℕ => (g k)^((p-1)/2) ≠ 1
    let B (q k : ℕ) := (g k)^((p-1)/q) = 1
    let C (d : ℕ) : ℚ := ((Icc 1 (p-2).sqrt).filter fun k : ℕ =>
      (g k)^((p-1)/(2*d)) = -1).card
    have hc : ∀ t ⊆ Q, ((X.filter fun k => ∀ q ∈ t, B q k).card : ℚ) =
        C (∏ q ∈ t, q) := by
      intro t ht
      have he : (X.filter fun k => ∀ q ∈ t, B q k) =
          ((Icc 1 (p-2).sqrt).filter fun k : ℕ => (g k)^((p-1)/(2*∏ q ∈ t, q)) = -1) := by
        ext k
        simp only [X, B, mem_filter, and_assoc]
        exact and_congr_right fun hk => (coset_iff hp (by omega) ht (residue_bounds hp hk).2).symm
      rw [he]
    have hq : ∀ q ∈ Q, 1 < q := fun q h =>
      (Nat.mem_primeFactors.mp (mem_erase.mp h).2).1.one_lt
    have hx : 0 < X.card := have_seed hp hbig (h1 p hp hbig ha hb)
    obtain ⟨k,hk,hpass⟩ := sieve_survivor X Q B C hc hx hq
      (h2 p hp hbig ha hb) (h3 p hp hbig ha hb)
    obtain ⟨hin, hhalf⟩ := mem_filter.mp hk
    obtain ⟨hlt, hne⟩ := residue_bounds hp hin
    exact ⟨k, hlt, full_order hp hne hhalf hpass⟩
  obtain ⟨k, hk, ho⟩ := witness
  refine ⟨(k : ℤ), ?_, ?_⟩
  · exact_mod_cast hk
  · simpa only [Int.cast_natCast] using ho

end OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1
