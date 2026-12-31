import OMAReductions.R_oeis_a023193_R1_H1_R1

-- Reduction oeis-a023193.R1.H1.R1.H2.R1 of step oeis-a023193.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a023193_R1_H1_R1_H2_R1

/-!
Choose a shortest admissible pattern of size k. At scale t every retained
entry has least prime factor above t and lies between t and t^3. It is a
prime or a product of two primes, so its negative Liouville sign is +1
precisely in the prime case.

For each j, sum the products of j signs over all j-subsets and all retained
translates. Write this as F j and put W = F 0. The sum over j is 2^k times
the number of all-prime translates. Pair the proper degrees j and k-j,
keeping the top degree separate. Summing the three bounds below leaves
one unit per nonempty scale up to a constant. This forces positive counts
at arbitrarily large scales, even if individual scales have large losses.
-/

open OMA.S_oeis_a023193
open ArithmeticFunction

/-- At the least diameter for k, one admissible pattern has translates in
    (t,t^3] free of prime factors at most t at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ k d : ℕ, 2 ≤ k →
    (∃ A : Finset ℕ, A ⊆ Finset.range (d+1) ∧ 0 ∈ A ∧ A.card = k ∧ Admissible A) →
    (∀ A : Finset ℕ, 0 ∈ A → A.card = k → Admissible A → ¬ A ⊆ Finset.range d) →
    ∃ B : Finset ℕ, B ⊆ Finset.range (d+1) ∧ 0 ∈ B ∧ B.card = k ∧ Admissible B ∧
      ∀ N : ℕ, ∃ t > N, ∃ u > t, u + d ≤ t^3 ∧ ∀ b ∈ B, t < (u+b).minFac

/-- The paired proper-degree contributions, accumulated up to X, are
    bounded below. Each product uses strictly fewer than all the offsets. -/
def H2 : Prop :=
  ∀ (d : ℕ) (B : Finset ℕ), B ⊆ Finset.range (d+1) → 0 ∈ B → 2 ≤ B.card → Admissible B →
    (∀ A : Finset ℕ, 0 ∈ A → A.card = B.card → Admissible A → ¬ A ⊆ Finset.range d) →
    let U := fun t : ℕ => (Finset.Ioc t (t^3-d)).filter fun u => ∀ b ∈ B, t < (u+b).minFac
    let F := fun t j => ∑ S ∈ Finset.powersetCard j B, ∑ u ∈ U t, ∏ b ∈ S, -liouville (u+b)
    ∃ C : ℤ, ∀ j : ℕ, 0 < j → j < B.card → ∀ X : ℕ,
      C ≤ ∑ t ∈ Finset.range X,
        (((U t).card : ℤ) + (↑(B.card-1) : ℤ) * (F t j + F t (B.card-j)))

/-- The full parity contribution has bounded cumulative deficit after
    reserving one unit per nonempty scale. Individual contributions may be negative. -/
def H3 : Prop :=
  ∀ (d : ℕ) (B : Finset ℕ), B ⊆ Finset.range (d+1) → 0 ∈ B → 2 ≤ B.card → Admissible B →
    (∀ A : Finset ℕ, 0 ∈ A → A.card = B.card → Admissible A → ¬ A ⊆ Finset.range d) →
    let U := fun t : ℕ => (Finset.Ioc t (t^3-d)).filter fun u => ∀ b ∈ B, t < (u+b).minFac
    ∃ C : ℤ, ∀ X : ℕ, C ≤ ∑ t ∈ Finset.range X,
      (((U t).card : ℤ) + 2 * (∑ u ∈ U t, ∏ b ∈ B, -liouville (u+b)) -
        if (U t).Nonempty then 1 else 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/proofs/oeis-a023193.R1.H2.lean#L9-L20 (via LTS Wiki)
lemma window_count (x n : ℕ) :
    Nat.primeCounting (x + n) - Nat.primeCounting x =
      ((Finset.range n).filter (fun j => (x + 1 + j).Prime)).card := by
  have h1 : Nat.primeCounting (x + n) = Nat.count Nat.Prime (x + 1 + n) := by
    unfold Nat.primeCounting Nat.primeCounting'
    congr 1
    omega
  have h2 : Nat.primeCounting x = Nat.count Nat.Prime (x + 1) := rfl
  have h3 := Nat.count_add (p := Nat.Prime) (x + 1) n
  have h4 := Nat.count_eq_card_filter_range (fun k => Nat.Prime (x + 1 + k)) n
  rw [h1, h2, h3, h4]
  omega

lemma fits (x n : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.range n)
    (hp : ∀ b ∈ B, (x + 1 + b).Prime) :
    B.card ≤ Nat.primeCounting (x + n) - Nat.primeCounting x := by
  rw [window_count]
  exact Finset.card_le_card fun b hb => Finset.mem_filter.mpr ⟨hB hb, hp b hb⟩

lemma extremal (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : Finset ℕ, B ⊆ Finset.range n ∧ 0 ∈ B ∧ B.card = a n ∧ Admissible B := by
  unfold a
  refine Nat.sSup_mem (s := {k : ℕ | ∃ B : Finset ℕ, B ⊆ Finset.range n ∧
    0 ∈ B ∧ B.card = k ∧ Admissible B}) ?_ ?_
  · refine ⟨1, {0}, ?_, by simp, by simp, ?_⟩
    · simp only [Finset.singleton_subset_iff, Finset.mem_range]; omega
    · intro p hp
      refine ⟨1, ?_⟩
      intro b hb
      have : b = 0 := Finset.mem_singleton.mp hb
      subst b
      unfold Nat.ModEq
      simp [Nat.mod_eq_of_lt hp.one_lt]
  · refine ⟨n, ?_⟩
    rintro k ⟨B, hsub, _, rfl, _⟩
    simpa using Finset.card_le_card hsub

lemma one_prime (n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ 1) :
    {x : ℕ | a n ≤ Nat.primeCounting (x + n) - Nat.primeCounting x}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (N + 2)
  refine ⟨p - 1, ?_, by omega⟩
  change a n ≤ _
  have h := fits (p-1) n {0} (by simp only [Finset.singleton_subset_iff, Finset.mem_range]; omega) (by
    intro b hb
    rw [Finset.mem_singleton.mp hb, Nat.add_zero, Nat.sub_add_cancel (by omega)]
    exact hp)
  exact hk.trans (by simpa using h)

lemma least_span (n k : ℕ)
    (hw : ∃ B : Finset ℕ, B ⊆ Finset.range n ∧ 0 ∈ B ∧ B.card = k ∧ Admissible B) :
    ∃ m ≤ n, (∃ B : Finset ℕ, B ⊆ Finset.range m ∧ 0 ∈ B ∧ B.card = k ∧ Admissible B) ∧
      (∀ A : Finset ℕ, 0 ∈ A → A.card = k → Admissible A → ¬ A ⊆ Finset.range (m - 1)) := by
  classical
  let P := fun j => ∃ B : Finset ℕ, B ⊆ Finset.range j ∧ 0 ∈ B ∧ B.card = k ∧ Admissible B
  have hex : ∃ j, P j := ⟨n, hw⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hw, Nat.find_spec hex, ?_⟩
  intro A h0 hcard ha hsub
  have hm := Nat.find_min' hex (m := Nat.find hex - 1) ⟨A, hsub, h0, hcard, ha⟩
  have := Finset.mem_range.mp (hsub h0)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/PrimeTuplesConjecture.prime_tuples_conjecture.R2.lean#L47-L73 (via LTS Wiki)
lemma factor_pair {t m : ℕ}
    (h : 1 < m ∧ m ≤ t ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → t < p) (hc : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  obtain ⟨hm, hcap, hs⟩ := h
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd m
  have hq0 : q ≠ 0 := by
    intro e
    rw [e, mul_zero] at hq
    omega
  have hq1 : q ≠ 1 := by
    intro e
    rw [e, mul_one] at hq
    exact hc (hq.symm ▸ hp : Nat.Prime m)
  refine ⟨m.minFac, q, hp, ?_, hq⟩
  by_contra hn
  have hdiv : q ∣ m := ⟨m.minFac, hq.trans (Nat.mul_comm _ _)⟩
  have hx := hs m.minFac hp (Nat.minFac_dvd m)
  have hy := hs q.minFac (Nat.minFac_prime hq1) ((Nat.minFac_dvd q).trans hdiv)
  have hy2 := (Nat.pow_lt_pow_left hy (by decide : 2 ≠ 0)).trans_le
    (Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hq0) hn)
  have hlt : t ^ 3 < m := calc
    t ^ 3 = t * t ^ 2 := by ring
    _ ≤ m.minFac * t ^ 2 := Nat.mul_le_mul_right _ hx.le
    _ < m.minFac * q := Nat.mul_lt_mul_of_pos_left hy2 hp.pos
    _ = m := hq.symm
  exact hlt.not_ge hcap

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/PrimeTuplesConjecture.prime_tuples_conjecture.R2.lean#L75-L87 (via LTS Wiki)
lemma parity_indicator {t m : ℕ}
    (h : 1 < m ∧ m ≤ t ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → t < p) :
    (1 : ℤ) + -liouville m = if m.Prime then 2 else 0 := by
  rw [liouville_apply (show m ≠ 0 from ne_of_gt (lt_trans Nat.zero_lt_one h.1))]
  split
  · rename_i hp
    rw [cardFactors_apply_prime hp]
    norm_num
  · rename_i hc
    obtain ⟨p, q, hp, hq, e⟩ := factor_pair h hc
    rw [e, cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_apply_prime hp,
      cardFactors_apply_prime hq]
    norm_num

/-- A lower bound on cumulative sums up to a constant still detects arbitrarily
    late positive terms when the comparison sequence is frequently positive. -/
lemma frequent_positive (u v : ℕ → ℤ) (hv : ∀ t, 0 ≤ v t)
    (hpos : ∀ N : ℕ, ∃ t > N, 0 < v t)
    (C : ℤ) (hcmp : ∀ X : ℕ, C + ∑ t ∈ Finset.range X, v t ≤ ∑ t ∈ Finset.range X, u t) :
    ∀ N : ℕ, ∃ t > N, 0 < u t := by
  intro N
  have large : ∀ k : ℕ, ∃ X > N, (k : ℤ) ≤ ∑ t ∈ Finset.range X, v t := by
    intro k
    induction k with
    | zero =>
      exact ⟨N+1, by omega, by simpa using
        (Finset.sum_nonneg (s := Finset.range (N+1)) (fun i _ => hv i))⟩
    | succ k ih =>
      obtain ⟨X, hx, hs⟩ := ih
      obtain ⟨t, ht, ht'⟩ := hpos X
      refine ⟨t+1, by omega, ?_⟩
      rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico v ht.le]
      have hI : 0 ≤ ∑ i ∈ Finset.Ico X t, v i := Finset.sum_nonneg fun i _ => hv i
      omega
  by_contra! h
  obtain ⟨X,hX,hlarge⟩ := large ((∑ t ∈ Finset.range (N+1), u t) - C + 1).toNat
  have hcmp' := hcmp X
  rw [← Finset.sum_range_add_sum_Ico u (show N+1 ≤ X by omega)] at hcmp'
  have hI : ∑ t ∈ Finset.Ico (N+1) X, u t ≤ 0 :=
    Finset.sum_nonpos fun i hi => h i (Finset.mem_Ico.mp hi).1
  omega

/-- Add the paired contributions. Degrees j and k-j together range twice
    over the proper degrees, including when k is even. -/
lemma combine_degrees {k : ℕ} (hk : 2 ≤ k) (F : ℕ → ℤ) (e : ℤ) :
    (∑ i ∈ Finset.range (k-1), (F 0 + (↑(k-1) : ℤ) * (F (i+1) + F (k-(i+1))))) +
      (↑(k-1) : ℤ) * (F 0 + 2 * F k - e) =
    2 * (↑(k-1) : ℤ) * (∑ j ∈ Finset.range (k+1), F j) - (↑(k-1) : ℤ) * e := by
  have href : (∑ i ∈ Finset.range (k-1), F (k-(i+1))) =
      ∑ i ∈ Finset.range (k-1), F (i+1) := by
    refine Eq.trans ?_ (Finset.sum_range_reflect (fun j => F (j+1)) (k-1))
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    congr 1
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, href]
  have he : ∑ j ∈ Finset.range k, F j = (∑ i ∈ Finset.range (k-1), F (i+1)) + F 0 := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using Finset.sum_range_succ' F (k-1)
  rw [Finset.sum_range_succ, he]
  ring

lemma frequent_total {k : ℕ} (hk : 2 ≤ k) (F : ℕ → ℕ → ℤ) (e : ℕ → ℤ)
    (he : ∀ t, 0 ≤ e t) (hpos : ∀ N : ℕ, ∃ t > N, 0 < e t)
    (hm : ∃ C : ℤ, ∀ j : ℕ, 0 < j → j < k → ∀ X : ℕ,
      C ≤ ∑ t ∈ Finset.range X, (F t 0 + (↑(k-1) : ℤ) * (F t j + F t (k-j))))
    (hh : ∃ C : ℤ, ∀ X : ℕ, C ≤ ∑ t ∈ Finset.range X, (F t 0 + 2 * F t k - e t)) :
    ∀ N : ℕ, ∃ t > N, 0 < ∑ j ∈ Finset.range (k+1), F t j := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hh
  let D : ℤ := ↑(k-1)
  have hD : 0 < D := by unfold D; omega
  let u := fun t => 2 * D * (∑ j ∈ Finset.range (k+1), F t j)
  let v := fun t => D * e t
  have hv : ∀ t, 0 ≤ v t := fun t => mul_nonneg hD.le (he t)
  have hp : ∀ N : ℕ, ∃ t > N, 0 < v t := by
    intro N
    obtain ⟨t, ht, ht'⟩ := hpos N
    exact ⟨t, ht, mul_pos hD ht'⟩
  have hcmp : ∀ X : ℕ, D * a + D * b + ∑ t ∈ Finset.range X, v t ≤
      ∑ t ∈ Finset.range X, u t := by
    intro X
    have h1 : D*a ≤ ∑ t ∈ Finset.range X, ∑ i ∈ Finset.range (k-1),
        (F t 0 + D * (F t (i+1) + F t (k-(i+1)))) := by
      rw [Finset.sum_comm]
      have heq : D*a = ∑ _i ∈ Finset.range (k-1), a := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [heq]
      apply Finset.sum_le_sum
      intro i hi
      have := Finset.mem_range.mp hi
      exact ha (i+1) (by omega) (by omega) X
    have h2 := mul_le_mul_of_nonneg_left (hb X) hD.le
    rw [Finset.mul_sum] at h2
    have h := add_le_add h1 h2
    rw [← Finset.sum_add_distrib] at h
    unfold D at h
    simp_rw [combine_degrees hk, Finset.sum_sub_distrib] at h
    exact (le_sub_iff_add_le.mp h)
  intro N
  obtain ⟨t, ht, hu⟩ := frequent_positive u v hv hp (D*a+D*b) hcmp N
  exact ⟨t, ht, pos_of_mul_pos_right hu (by positivity : 0 ≤ 2*D)⟩

/-- Expand the product, grouping the terms by subset size. -/
lemma select_signs (B U : Finset ℕ) (s : ℕ → ℕ → ℤ)
    (hp : 0 < ∑ j ∈ Finset.range (B.card+1),
      ∑ S ∈ Finset.powersetCard j B, ∑ u ∈ U, ∏ b ∈ S, s u b) :
    ∃ u ∈ U, ∀ b ∈ B, 1 + s u b ≠ 0 := by
  rw [← Finset.sum_powerset, Finset.sum_comm] at hp
  simp_rw [← Finset.prod_one_add] at hp
  obtain ⟨u, hu, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  exact ⟨u, hu, Finset.prod_ne_zero_iff.mp hn⟩

lemma prime_row (d t : ℕ) (ht : 0 < t) (B : Finset ℕ) (hB : B ⊆ Finset.range (d+1))
    (hpos : let U := (Finset.Ioc t (t^3-d)).filter fun u => ∀ b ∈ B, t < (u+b).minFac
            0 < ∑ j ∈ Finset.range (B.card+1), ∑ S ∈ Finset.powersetCard j B,
              ∑ u ∈ U, ∏ b ∈ S, -liouville (u+b)) :
    ∃ u > t, ∀ b ∈ B, (u+b).Prime := by
  let U := (Finset.Ioc t (t^3-d)).filter fun u => ∀ b ∈ B, t < (u+b).minFac
  obtain ⟨u, hu, hgood⟩ := select_signs B U (fun u b => -liouville (u+b)) hpos
  obtain ⟨hu', hs⟩ := Finset.mem_filter.mp hu
  obtain ⟨hut, hcap⟩ := Finset.mem_Ioc.mp hu'
  refine ⟨u, hut, ?_⟩
  intro b hb
  have hbd := Finset.mem_range.mp (hB hb)
  have hrough : ∀ p : ℕ, p.Prime → p ∣ u + b → t < p :=
    fun p hp hd => (hs b hb).trans_le (Nat.minFac_le_of_dvd hp.two_le hd)
  have hi := parity_indicator (t := t) (m := u+b) ⟨by omega, by omega, hrough⟩
  by_contra hn
  exact hgood b hb (hi.trans (if_neg hn))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a023193_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn
  by_cases hsmall : a n ≤ 1
  · exact one_prime n (by omega) hsmall
  obtain ⟨m, hmn, ⟨A,hA,h0,hk,ha⟩, hmin⟩ :=
    least_span n (a n) (extremal n (by omega))
  have hpos := Finset.mem_range.mp (hA h0)
  let d := m - 1
  have edm : d+1 = m := Nat.sub_add_cancel hpos
  have hd : A ⊆ Finset.range (d+1) := by rwa [edm]
  obtain ⟨B, hB, hzero, he, had, hrs⟩ :=
    h1 (a n) d (by omega) ⟨A, hd, h0, hk, ha⟩ hmin
  have hcard : 2 ≤ B.card := by omega
  have hleast : ∀ C : Finset ℕ, 0 ∈ C → C.card = B.card → Admissible C → ¬ C ⊆ Finset.range d :=
    fun C hc hck hca => hmin C hc (hck.trans he) hca
  let U := fun t : ℕ => (Finset.Ioc t (t^3-d)).filter fun u => ∀ b ∈ B, t < (u+b).minFac
  let F := fun t j => ∑ S ∈ Finset.powersetCard j B, ∑ u ∈ U t, ∏ b ∈ S, -liouville (u+b)
  let e := fun t => if (U t).Nonempty then (1 : ℤ) else 0
  have he0 : ∀ t, 0 ≤ e t := by intro t; unfold e; split <;> norm_num
  have hepos : ∀ N : ℕ, ∃ t > N, 0 < e t := by
    intro N
    obtain ⟨t,ht,v,hvt,hv,hrough⟩ := hrs N
    have hne : (U t).Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hvt, by omega⟩, hrough⟩⟩
    exact ⟨t, ht, by simp [e, hne]⟩
  have h0F (t : ℕ) : F t 0 = ((U t).card : ℤ) := by simp [F, Finset.powersetCard_zero]
  have hkF (t : ℕ) : F t B.card = ∑ u ∈ U t, ∏ b ∈ B, -liouville (u+b) := by
    simp [F, Finset.powersetCard_self]
  have htotal := frequent_total hcard F e he0 hepos
    (by simp_rw [h0F]; exact h2 d B hB hzero hcard had hleast)
    (by simp_rw [h0F, hkF]; exact h3 d B hB hzero hcard had hleast)
  change {x : ℕ | a n ≤ Nat.primeCounting (x + n) - Nat.primeCounting x}.Infinite
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t, ht, hsum⟩ := htotal N
  obtain ⟨u, hut, hp⟩ := prime_row d t (by omega) B hB hsum
  refine ⟨u-1, ?_, by omega⟩
  change a n ≤ _
  rw [← he]
  apply fits _ _ B (hB.trans (Finset.range_mono (by omega)))
  rwa [Nat.sub_add_cancel (show 1 ≤ u by omega)]

end OMA.R_oeis_a023193_R1_H1_R1_H2_R1
