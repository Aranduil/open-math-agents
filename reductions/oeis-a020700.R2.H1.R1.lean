import OMAReductions.R_oeis_a020700_R2

-- Reduction oeis-a020700.R2.H1.R1 of step oeis-a020700.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a020700_R2_H1_R1

open Finset

/- For a sifted four-tuple let D count divisors from two through the square
root, summed over the entries. Its product has exactly 4 + D prime factors.
Write E for the number of products of even factor count, G for the number
of all-prime tuples, and P and T for the sums of D choose two and three.
We show 24 E + 30 T ≤ 24 G + 24 P. Together the two estimates below
give a bound on the number of sifted tuples by 24 G plus a constant. -/

/-- Unbounded count of tuples sifted only up to the two-fifths power of each value.
This allows two prime factors in every position, including repeated factors. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ,
    let v := fun t : ℕ => [4*t+3, 6*t+5, 24*t^2+44*t+21, 24*t^2+42*t+19]
    let S := (range N).filter fun t => ∀ m ∈ v t, m^2 < m.minFac^5
    B < S.card

/-- One-sided parity estimate. The even side includes products with six or eight
prime factors, counted with multiplicity. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ,
    let v := fun t : ℕ => [4*t+3, 6*t+5, 24*t^2+44*t+21, 24*t^2+42*t+19]
    let S := (range N).filter fun t => ∀ m ∈ v t, m^2 < m.minFac^5
    let E := S.filter fun t => (v t).prod.primeFactorsList.length % 2 = 0
    11*S.card ≤ 24*E.card + C

/-- Bound for counts of pairs of divisors, corrected by counts of triples. Only divisors between two and the square root are counted. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ,
    let v := fun t : ℕ => [4*t+3, 6*t+5, 24*t^2+44*t+21, 24*t^2+42*t+19]
    let S := (range N).filter fun t => ∀ m ∈ v t, m^2 < m.minFac^5
    let D := fun t => ((v t).map fun m =>
      (m.divisors.filter fun d => 1 < d ∧ d^2 ≤ m).card).sum
    24*(∑ t ∈ S, (D t).choose 2) ≤
      10*S.card + 30*(∑ t ∈ S, (D t).choose 3) + C

lemma small_factor_bounds {m : ℕ} (h : m^2 < m.minFac^5) :
    m < m.minFac^3 ∧
      ∀ d : ℕ, 1 < d → d ∣ m → ¬ d.Prime → m.minFac^2 ≤ d := by
  constructor
  · by_contra! he
    have h₁ : 1 ≤ m.minFac := Nat.minFac_pos _
    have h₂ : m.minFac^5 ≤ (m.minFac^3)^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right h₁ (by decide)
    exact h.not_ge (h₂.trans (Nat.pow_le_pow_left he 2))
  · intro d hd hdv hn
    have hl : m.minFac ≤ d.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime hd.ne').one_lt (dvd_trans (Nat.minFac_dvd d) hdv)
    exact (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) hn)

/-- Each sifted composite contributes exactly one divisor, even for a square. -/
lemma divisor_count {m : ℕ} (hm : 1 < m) (h : m^2 < m.minFac^5) :
    let D := (m.divisors.filter fun d => 1 < d ∧ d^2 ≤ m).card
    D ≤ 1 ∧ m.primeFactorsList.length = 1 + D ∧ (D = 0 → m.Prime) := by
  have hm0 : 0 < m := by omega
  let F := m.divisors.filter fun d => 1 < d ∧ d^2 ≤ m
  by_cases hpr : m.Prime
  · have he : F = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hd,hd1,hsq⟩ := mem_filter.mp hd
      have he := (Nat.dvd_prime hpr).mp (Nat.mem_divisors.mp hd).1
      have : d = m := by omega
      nlinarith
    change F.card ≤ 1 ∧ m.primeFactorsList.length = 1+F.card ∧ (F.card=0 → m.Prime)
    simp [he, Nat.primeFactorsList_prime hpr, hpr]
  obtain ⟨hlt,hdiv⟩ := small_factor_bounds h
  have hp := Nat.minFac_prime hm.ne'
  have hp2 := Nat.minFac_sq_le_self hm0 hpr
  obtain ⟨q,hq⟩ := Nat.minFac_dvd m
  have hpq : m.minFac ≤ q :=
    Nat.le_of_mul_le_mul_left (by rw [← hq, ← sq]; exact hp2) hp.pos
  have hqp : q.Prime := by
    by_contra hn
    have hq2 := hdiv q (hp.one_lt.trans_le hpq) (by rw [hq]; exact dvd_mul_left _ _) hn
    apply hlt.not_ge
    calc
      m.minFac^3 = m.minFac * m.minFac^2 := by ring
      _ ≤ m.minFac*q := Nat.mul_le_mul_left _ hq2
      _ = m := hq.symm
  have hF : F = {m.minFac} := by
    ext d
    simp only [F, mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hd,_⟩,hd1,hd2⟩
      have hdp : d.Prime := by
        by_contra hn
        have hd' := hdiv d hd1 hd hn
        have hl := Nat.minFac_le_of_dvd hd1 hd
        apply hlt.not_ge
        rw [pow_succ]
        exact (Nat.mul_le_mul hd' hl).trans (by rwa [← sq])
      rcases hdp.dvd_mul.mp (hq ▸ hd : d ∣ m.minFac*q) with h₁ | h₂
      · exact (Nat.prime_dvd_prime_iff_eq hdp hp).mp h₁
      · have he := (Nat.prime_dvd_prime_iff_eq hdp hqp).mp h₂
        subst d
        exact le_antisymm
          (Nat.le_of_mul_le_mul_right (by rw [← hq, ← sq]; exact hd2) hqp.pos) hpq
    · rintro rfl
      exact ⟨⟨Nat.minFac_dvd _,hm0.ne'⟩,hp.one_lt,hp2⟩
  have hl : m.primeFactorsList.length = 2 := by
    calc
      _ = (m.minFac*q).primeFactorsList.length := congrArg (fun x : ℕ => x.primeFactorsList.length) hq
      _ = _ := by
        rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hqp.ne_zero).length_eq,
          Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hqp]
        rfl
  change F.card ≤ 1 ∧ m.primeFactorsList.length = 1+F.card ∧ (F.card=0 → m.Prime)
  simp [hF, hl]

lemma list_count (v : List ℕ) (hv : ∀ m ∈ v, 1 < m ∧ m^2 < m.minFac^5) :
    let D := (v.map fun m => (m.divisors.filter fun d => 1 < d ∧ d^2 ≤ m).card).sum
    D ≤ v.length ∧ v.prod.primeFactorsList.length = v.length + D ∧
      (D = 0 → ∀ m ∈ v, m.Prime) ∧ 0 < v.prod := by
  induction v with
  | nil => simp
  | cons m v ih =>
    obtain ⟨hm,hv⟩ := List.forall_mem_cons.mp hv
    obtain ⟨hl,he,hp,hpos⟩ := ih hv
    obtain ⟨hl',he',hp'⟩ := divisor_count hm.1 hm.2
    have hm0 : 0 < m := by have := hm.1; omega
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons,
      (Nat.perm_primeFactorsList_mul hm0.ne' hpos.ne').length_eq,
      List.length_append, List.forall_mem_cons]
    refine ⟨by omega, by omega, fun hd => ⟨hp' (by omega), hp (by omega)⟩, Nat.mul_pos hm0 hpos⟩

/-- At four composite entries the correction is sharp, since 24 + 30 * 4 = 24 * 6. -/
lemma four_point (v : List ℕ) (hv : ∀ m ∈ v, 1 < m ∧ m^2 < m.minFac^5)
    (h4 : v.length = 4) :
    let D := (v.map fun m => (m.divisors.filter fun d => 1 < d ∧ d^2 ≤ m).card).sum
    24*(if v.prod.primeFactorsList.length % 2 = 0 then 1 else 0) + 30*D.choose 3 ≤
      24*(if ∀ m ∈ v, m.Prime then 1 else 0) + 24*D.choose 2 := by
  obtain ⟨hl,he,hp,_⟩ := list_count v hv
  dsimp only
  rw [he,h4]
  rw [h4] at hl
  generalize (v.map fun m => (m.divisors.filter fun d => 1 < d ∧ d^2 ≤ m).card).sum = k at *
  interval_cases k
  · rw [if_pos (hp rfl)]
    decide
  all_goals
    by_cases hpr : ∀ m ∈ v, m.Prime
    · rw [if_pos hpr]
      decide
    · rw [if_neg hpr]
      decide

/-- A lower bound for the number of all-prime tuples on any finite sifted set. -/
lemma count_four (v : ℕ → List ℕ) (S : Finset ℕ)
    (h : ∀ t ∈ S, ∀ m ∈ v t, 1 < m ∧ m^2 < m.minFac^5)
    (h4 : ∀ t, (v t).length = 4) :
    let D := fun t => ((v t).map fun m => (m.divisors.filter fun d => 1 < d ∧ d^2 ≤ m).card).sum
    24*(S.filter fun t => (v t).prod.primeFactorsList.length % 2 = 0).card +
      30*(∑ t ∈ S, (D t).choose 3) ≤
      24*(S.filter fun t => ∀ m ∈ v t, m.Prime).card + 24*(∑ t ∈ S, (D t).choose 2) := by
  dsimp only
  rw [card_filter, card_filter, mul_sum, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun t ht => four_point (v t) (h t ht) (h4 t)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a020700_R2.H1 := by
  intro h₁ h₂ h₃ hf
  obtain ⟨A, ha⟩ := h₂
  obtain ⟨B, hb⟩ := h₃
  obtain ⟨N, hN⟩ := h₁ (24*hf.toFinset.card + A + B)
  let v := fun t : ℕ => [4*t+3, 6*t+5, 24*t^2+44*t+21, 24*t^2+42*t+19]
  let S := (range N).filter fun t => ∀ m ∈ v t, m^2 < m.minFac^5
  let E := S.filter fun t => (v t).prod.primeFactorsList.length % 2 = 0
  let D := fun t => ((v t).map fun m =>
      (m.divisors.filter fun d => 1 < d ∧ d^2 ≤ m).card).sum
  let G := S.filter fun t => ∀ m ∈ v t, m.Prime
  have hs : ∀ t ∈ S, ∀ m ∈ v t, 1 < m ∧ m^2 < m.minFac^5 := by
    intro t ht m hm
    refine ⟨?_, (mem_filter.mp ht).2 m hm⟩
    simp only [v, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  have hg : G ⊆ hf.toFinset := by
    intro t ht
    have hp := (mem_filter.mp ht).2
    simp only [v, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true] at hp
    obtain ⟨hp,hq,hr,hs'⟩ := hp
    rw [Set.Finite.mem_toFinset]
    refine ⟨hp,hq,?_⟩
    simp only [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hs',
      List.sum_cons, List.sum_nil, add_zero]
    exact add_comm _ _
  have hcard := card_le_card hg
  have hcnt : 24*E.card + 30*(∑ t ∈ S, (D t).choose 3) ≤
      24*G.card + 24*(∑ t ∈ S, (D t).choose 2) :=
    count_four v S hs (fun t => rfl)
  have he : 11*S.card ≤ 24*E.card + A := ha N
  have hd : 24*(∑ t ∈ S, (D t).choose 2) ≤
      10*S.card + 30*(∑ t ∈ S, (D t).choose 3) + B := hb N
  change 24*hf.toFinset.card + A + B < S.card at hN
  omega

end OMA.R_oeis_a020700_R2_H1_R1
