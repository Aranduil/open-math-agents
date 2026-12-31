import OMAStatements.S_oeis_a000705

-- Credit: @zainhash.
/-!
Consecutive weak maximizers of the divisor-count score need a common price.
We split possible ties by whether each prime divides one of a,a+1,b,b+1,
where a>b are the two valuation levels. With both bases present, b>=33,
a-b>=2 and a is neither twice nor three times b. Each remaining nonintegral
ratio has a finite search box at fixed difference and, conditional on the
logarithm measure, also at fixed remainder. Regardless of prime incidence,
no tie is possible for p<=31 and a-b<=4. The integer ratios give
a single finite certificate problem restricted to p>31 once the rational specialization of a
published logarithm measure is formalized.

The small-multiplier certificate encloses log p using floor(log2(p^256)).
It checks only integer inequalities in the remaining finite ranges.
For the logarithm measure see Yu. V. Nesterenko and M. Waldschmidt,
Theorem 5(2), https://arxiv.org/abs/math/0002047 .
The incidence alternative does not assume multiplicative dependence.
The implications proved here leave the missing-base and nonintegral cases open.
-/

namespace OMA.R_oeis_a000705_R5
namespace A705
open OMA.S_oeis_a000705


theorem score_pos {x : ℕ} (hx : 0 < x) (ε : ℝ) : 0 < ((x.divisors.card : ℝ) / (x : ℝ)^ε) :=
  div_pos (by exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hx.ne'))
    (Real.rpow_pos_of_pos (by exact_mod_cast hx) ε)

-- Local divisor-count decomposition, as in the accepted proof by DPS0340.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a000705.R1.H1.lean
theorem card_step {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    (p*x).divisors.card * (x.factorization p + 1) =
    x.divisors.card * (x.factorization p + 2) := by
  let a := x.factorization p
  let u := x / p^a
  have hu : p^a * u = x := Nat.mul_div_cancel' (Nat.ordProj_dvd x p)
  have hc : p.Coprime u := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hx.ne')
  have hu' : p^(a+1) * u = p*x := by rw [pow_succ', mul_assoc, hu]
  have hd : x.divisors.card = (a+1)*u.divisors.card := by
    conv_lhs => rw [← hu, (hc.pow_left a).card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]
  have hd' : (p*x).divisors.card = (a+2)*u.divisors.card := by
    conv_lhs => rw [← hu', (hc.pow_left (a+1)).card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]
  change (p*x).divisors.card * (a+1) = x.divisors.card * (a+2)
  rw [hd,hd']; ring

theorem score_step {p x : ℕ} (hp : p.Prime) (hx : 0 < x) (ε : ℝ) :
    (((p*x).divisors.card : ℝ) / (((p*x) : ℕ) : ℝ)^ε) / ((x.divisors.card : ℝ) / (x : ℝ)^ε) =
    (((x.factorization p : ℝ) + 2) / ((x.factorization p : ℝ) + 1)) / (p : ℝ)^ε := by
  have h := card_step hp hx
  have hc : ((p*x).divisors.card : ℝ) * ((x.factorization p : ℝ) + 1) =
    (x.divisors.card : ℝ) * ((x.factorization p : ℝ) + 2) := by exact_mod_cast h
  have hd : (0 : ℝ) < x.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hx.ne')
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [Nat.cast_mul, Real.mul_rpow hp'.le hx'.le]
  field_simp [hd.ne', (Real.rpow_pos_of_pos hp' ε).ne', (Real.rpow_pos_of_pos hx' ε).ne']
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.lean (via LTS Wiki)
theorem log_score_le_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ε : ℝ) :
    Real.log (m.divisors.card : ℝ) - ε * Real.log (m : ℝ) ≤
      Real.log (n.divisors.card : ℝ) - ε * Real.log (n : ℝ) ↔
    (m.divisors.card : ℝ) / (m : ℝ) ^ ε ≤
      (n.divisors.card : ℝ) / (n : ℝ) ^ ε := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmd : 0 < (m.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : m ≠ 0)))
  have hnd : 0 < (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : n ≠ 0)))
  have hmp := Real.rpow_pos_of_pos hm0 ε
  have hnp := Real.rpow_pos_of_pos hn0 ε
  rw [← Real.log_le_log_iff (div_pos hmd hmp) (div_pos hnd hnp),
    Real.log_div (ne_of_gt hmd) (ne_of_gt hmp),
    Real.log_div (ne_of_gt hnd) (ne_of_gt hnp),
    Real.log_rpow hm0, Real.log_rpow hn0]


theorem valuation_le_floor {p x : ℕ} {ε : ℝ} (hp : p.Prime) (hx : 0 < x)
    (he : 0 < ε) (hxε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((x.divisors.card : ℝ) / (x : ℝ)^ε))) :
    x.factorization p ≤ ⌊1 / ((p : ℝ)^ε-1)⌋₊ := by
  by_cases hd : p ∣ x
  · obtain ⟨v,rfl⟩ := hd
    have hv : 0 < v := Nat.pos_of_mul_pos_left hx
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpε : 1 < (p : ℝ)^ε := Real.one_lt_rpow hpR he
    have h := (one_le_div (score_pos hv ε)).mpr (hxε v hv)
    rw [score_step hp hv, one_le_div (by positivity)] at h
    rw [le_div_iff₀ (by positivity)] at h
    have hvle : ((v.factorization p : ℝ)+1) ≤ 1 / ((p : ℝ)^ε-1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [Nat.factorization_mul hp.ne_zero hv.ne', Finsupp.add_apply, hp.factorization_self]
    apply Nat.le_floor
    push_cast
    linarith
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem rise {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : 0 < n)
    {ε : ℝ} (he : 0 < ε) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (h : m.factorization p < n.factorization p) :
    n.factorization p = m.factorization p + 1 ∧
    (p : ℝ)^ε = ((m.factorization p : ℝ)+2)/((m.factorization p : ℝ)+1) := by
  have hp1 : 1 < (p : ℝ)^ε := Real.one_lt_rpow (by exact_mod_cast hp.one_lt) he
  have hu := (div_le_one (score_pos hm ε)).mpr (hmε (p*m) (Nat.mul_pos hp.pos hm))
  rw [score_step hp hm, div_le_one (by positivity), div_le_iff₀ (by positivity)] at hu
  have hlo := (Nat.le_floor_iff (by positivity : 0 ≤ 1/((p : ℝ)^ε-1))).mp
    (valuation_le_floor hp hn he hnε)
  rw [le_div_iff₀ (by linarith)] at hlo
  have hstep : ((m.factorization p : ℝ)+1) ≤ (n.factorization p : ℝ) := by exact_mod_cast h
  have h1 : ((m.factorization p : ℝ)+1)*((p : ℝ)^ε-1) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hstep (sub_nonneg.mpr hp1.le)]
  have h2 : ((m.factorization p : ℝ)+1)*((p : ℝ)^ε-1) = 1 := by linarith
  have heq : (n.factorization p : ℝ) = (m.factorization p : ℝ)+1 := by
    by_contra! hne
    have hlt : (m.factorization p : ℝ)+1 < n.factorization p := lt_of_le_of_ne hstep (Ne.symm hne)
    nlinarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr hp1)]
  refine ⟨by exact_mod_cast heq, (eq_div_iff (by positivity)).mpr (by linarith)⟩

theorem prime_of_rise {p m n : ℕ} (h : m.factorization p < n.factorization p) : p.Prime := by
  by_contra hp
  simp [Nat.factorization_eq_zero_of_not_prime _ hp] at h

theorem ratio_of_unique_threshold {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m < n)
    {ε : ℝ} (he : 0 < ε) (hmε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((m.divisors.card : ℝ) / (m : ℝ)^ε))) (hnε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((n.divisors.card : ℝ) / (n : ℝ)^ε)))
    (huniq : ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
      0 < a → 0 < b → (p : ℝ)^ε = ((a:ℝ)+1)/a →
      (q : ℝ)^ε ≠ ((b:ℝ)+1)/b) : ∃ p : ℕ, p.Prime ∧ n = p*m := by
  obtain ⟨p, hlt⟩ := Nat.exists_factorization_lt_of_lt hm.ne' hmn
  have hp := prime_of_rise hlt
  obtain ⟨hinc, hpt⟩ := rise hp hm hn he hmε hnε hlt
  have hpt' : (p : ℝ)^ε = (((m.factorization p + 1 : ℕ):ℝ)+1)/((m.factorization p + 1 : ℕ):ℝ) := by
    push_cast; convert hpt using 2 <;> ring
  refine ⟨p, hp, Nat.factorization_inj hn.ne' (Nat.mul_ne_zero hp.ne_zero hm.ne') ?_⟩
  ext q
  rw [Nat.factorization_mul hp.ne_zero hm.ne', Finsupp.add_apply, hp.factorization]
  by_cases hqp : q = p
  · subst q; simp [hinc, Nat.add_comm]
  rw [Finsupp.single_eq_of_ne hqp, zero_add]
  have rule {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((u.divisors.card : ℝ) / (u : ℝ)^ε))) (hvε : (∀ z : ℕ, 1 ≤ z → ((z.divisors.card : ℝ) / (z : ℝ)^ε) ≤ ((v.divisors.card : ℝ) / (v : ℝ)^ε)))
      (h : u.factorization q < v.factorization q) : False := by
    have hq := prime_of_rise h
    apply huniq p q (m.factorization p+1) (u.factorization q+1) hp hq (Ne.symm hqp) (by omega) (by omega) hpt'
    push_cast; convert (rise hq hu hv he huε hvε h).2 using 2 <;> ring
  exact le_antisymm (le_of_not_gt (rule hm hn hmε hnε)) (le_of_not_gt (rule hn hm hnε hmε))

theorem prime_log_nonintegral {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hd : 0 < d) : (d:ℝ)/(Real.log q / Real.log p) ∉ Set.range ((↑) : ℤ → ℝ) := by
  rintro ⟨i,hi⟩
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hi0 : (0:ℝ) < i := hi ▸ div_pos (by exact_mod_cast hd) (div_pos hQ hP)
  have hi' : 0 ≤ i := by exact_mod_cast hi0.le
  lift i to ℕ using hi' with t
  push_cast at hi
  have hlogs : (t:ℝ) * Real.log q = (d:ℝ)*Real.log p := by
    field_simp at hi
    linarith
  have hr : (q:ℝ)^t = (p:ℝ)^d := by
    apply Real.log_injOn_pos (pow_pos (by exact_mod_cast hq.pos : 0 < (q:ℝ)) t) (pow_pos (by exact_mod_cast hp.pos : 0 < (p:ℝ)) d)
    simpa only [Real.log_pow] using hlogs
  have hn : q^t = p^d := by exact_mod_cast hr
  have hv : p ∣ q := hp.dvd_of_dvd_pow (hn ▸ dvd_pow_self p hd.ne')
  exact hpq (((Nat.dvd_prime hq).mp hv).resolve_left hp.ne_one)

end A705


/-- Adjacent supported points with increasing horizontal coordinates share a support line. -/
theorem adjacent_common_support (A B : ℕ → ℝ)
    (hB : ∀ i j : ℕ, 1 ≤ i → i < j → B i < B j)
    {m n : ℕ} (hmpos : 1 ≤ m) (hnpos : 1 ≤ n) (hmn : m < n)
    (hm : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      A k - α * B k ≤ A m - α * B m)
    (hn : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      A k - β * B k ≤ A n - β * B n)
    (hnext : ∀ j : ℕ, m < j → j < n →
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        A k - t * B k ≤ A j - t * B j)) :
    ∃ t : ℝ, 0 < t ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A m - t * B m) ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A n - t * B n) := by
  classical
  obtain ⟨α, hαpos, hα⟩ := hm
  obtain ⟨β, hβpos, hβ⟩ := hn
  have hD : 0 < B n - B m := sub_pos.mpr (hB m n hmpos hmn)
  let t := (A n - A m) / (B n - B m)
  have hβt : β ≤ t := by
    apply (le_div_iff₀ hD).mpr
    have := hβ m hmpos
    nlinarith
  have htα : t ≤ α := by
    apply (div_le_iff₀ hD).mpr
    have := hα n hnpos
    nlinarith
  have htpos : 0 < t := lt_of_lt_of_le hβpos hβt
  have heq : A m - t * B m = A n - t * B n := by
    have hx : t * (B n - B m) = A n - A m :=
      div_mul_cancel₀ _ (ne_of_gt hD)
    nlinarith
  have hleft (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      A k - t * B k ≤ A m - t * B m := by
    have hBk : B k ≤ B m := by
      rcases lt_or_eq_of_le hkm with hlt | rfl
      · exact le_of_lt (hB k m hk hlt)
      · exact le_rfl
    have := hα k hk
    nlinarith [mul_nonneg (sub_nonneg.mpr htα) (sub_nonneg.mpr hBk)]
  have hright (k : ℕ) (hnk : n ≤ k) :
      A k - t * B k ≤ A n - t * B n := by
    have hBk : B n ≤ B k := by
      rcases lt_or_eq_of_le hnk with hlt | rfl
      · exact le_of_lt (hB n k hnpos hlt)
      · exact le_rfl
    have := hβ k (hnpos.trans hnk)
    nlinarith [mul_nonneg (sub_nonneg.mpr hβt) (sub_nonneg.mpr hBk)]
  obtain ⟨j, hj, hmax⟩ := (Finset.Icc 1 n).exists_max_image
    (fun k => A k - t * B k) ⟨n, Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩⟩
  have hjpos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hnj := hmax n (Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩)
  have hjmax (k : ℕ) (hk : 1 ≤ k) :
      A k - t * B k ≤ A j - t * B j := by
    by_cases hkn : k ≤ n
    · exact hmax k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
    · exact (hright k (by omega)).trans hnj
  have hjm : A j - t * B j ≤ A m - t * B m := by
    by_cases h : j ≤ m
    · exact hleft j hjpos h
    · have hj_eq : j = n := by
        by_contra hne
        exact hnext j (by omega) (by omega) ⟨t, htpos, hjmax⟩
      simpa [hj_eq] using le_of_eq heq.symm
  refine ⟨t, htpos, ?_, ?_⟩
  · intro k hk
    exact (hjmax k hk).trans hjm
  · intro k hk
    exact ((hjmax k hk).trans hjm).trans (le_of_eq heq)


open A705
open OMA.S_oeis_a000705

/-- Consecutive SHC integers share a positive maximizing exponent. -/
theorem shc_common_exponent (m n : ℕ) (hm : IsSHC m) (hn : IsSHC n)
    (hmn : m < n) (hnext : ∀ k, m < k → k < n → ¬ IsSHC k) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
          (m.divisors.card : ℝ) / (m : ℝ) ^ ε) ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
          (n.divisors.card : ℝ) / (n : ℝ) ^ ε) := by
  have hB (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
      Real.log (i : ℝ) < Real.log (j : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hij)
  have hm' : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - α * Real.log (k : ℝ) ≤
        Real.log (m.divisors.card : ℝ) - α * Real.log (m : ℝ) := by
    obtain ⟨α, hα, hmax⟩ := hm.2
    exact ⟨α, hα, fun k hk => (log_score_le_iff hk hm.1 α).mpr (hmax k hk)⟩
  have hn' : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - β * Real.log (k : ℝ) ≤
        Real.log (n.divisors.card : ℝ) - β * Real.log (n : ℝ) := by
    obtain ⟨β, hβ, hmax⟩ := hn.2
    exact ⟨β, hβ, fun k hk => (log_score_le_iff hk hn.1 β).mpr (hmax k hk)⟩
  have hnext' (j : ℕ) (hmj : m < j) (hjn : j < n) :
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        Real.log (k.divisors.card : ℝ) - t * Real.log (k : ℝ) ≤
          Real.log (j.divisors.card : ℝ) - t * Real.log (j : ℝ)) := by
    rintro ⟨t, ht, hmax⟩
    apply hnext j hmj hjn
    have hj : 1 ≤ j := by omega
    exact ⟨hj, t, ht, fun k hk => (log_score_le_iff hk hj t).mp (hmax k hk)⟩
  obtain ⟨t, ht, hmt, hnt⟩ := adjacent_common_support
    (fun k => Real.log (k.divisors.card : ℝ)) (fun k => Real.log (k : ℝ))
    hB hm.1 hn.1 hmn hm' hn' hnext'
  exact ⟨t, ht, fun k hk => (log_score_le_iff hk hm.1 t).mp (hmt k hk),
    fun k hk => (log_score_le_iff hk hn.1 t).mp (hnt k hk)⟩

open Real Set

private theorem log_jump_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log (t + 1) - log t) ((x + 1)⁻¹ - x⁻¹) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have h₁ : HasDerivAt (fun t : ℝ => log (t + 1)) (x + 1)⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).add_const 1).log hx1
  have h₂ : HasDerivAt (fun t : ℝ => log t) x⁻¹ x := Real.hasDerivAt_log hx.ne'
  exact h₁.sub h₂

private theorem jump_lower {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < log (x + 1) - log x := by
  have hx1 : 0 < x + 1 := by linarith
  have ht : x / (x + 1) < 1 := (div_lt_one hx1).2 (by linarith)
  have h := log_lt_sub_one_of_pos (div_pos hx hx1) ht.ne
  rw [log_div hx.ne' hx1.ne'] at h
  have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  linarith

private theorem jump_upper {x : ℝ} (hx : 0 < x) :
    2 * (log (x + 1) - log x) < (2*x + 1) / (x*(x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have ht : 1 < (x + 1) / x := (one_lt_div hx).2 (by linarith)
  have h := Real.self_lt_sinh_iff.mpr (Real.log_pos ht)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by linarith : 0 < (x+1)/x)] at h
  rw [log_div hx1.ne' hx.ne'] at h
  have he : (x+1)/x - ((x+1)/x)⁻¹ = (2*x+1)/(x*(x+1)) := by
    field_simp
    ring
  linarith

theorem exponent_log_increasing :
    StrictMonoOn (fun x : ℝ => x*(log (x + 1) - log x)) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hasDerivAt_id x).mul (log_jump_deriv hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx0 : 0 < x := hx
    change 0 < deriv (id * (fun t : ℝ => log (t + 1) - log t)) x
    rw [((hasDerivAt_id x).mul (log_jump_deriv hx0)).deriv]
    have he : x * ((x+1)⁻¹ - x⁻¹) = -(1/(x+1)) := by
      field_simp [ne_of_gt hx0, show x+1 ≠ 0 by linarith]
      ring
    simp only [id_eq, one_mul] at *
    linarith [jump_lower hx0]

theorem centered_exponent_log_decreasing :
    StrictAntiOn (fun x : ℝ => (2*x+1)*(log (x + 1) - log x)) (Ioi 0) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => 2*t+1) 2 x := by
    simpa using (((hasDerivAt_id x).const_mul 2).add_const 1)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact ((hd x).mul (log_jump_deriv hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    have hx0 : 0 < x := hx
    change deriv ((fun t : ℝ => 2*t+1) * (fun t : ℝ => log (t + 1) - log t)) x < 0
    rw [((hd x).mul (log_jump_deriv hx0)).deriv]
    have he : (2*x+1) * ((x+1)⁻¹ - x⁻¹) = -((2*x+1)/(x*(x+1))) := by
      field_simp [ne_of_gt hx0, show x+1 ≠ 0 by linarith]
      ring
    linarith [jump_upper hx0]

private theorem log_at_threshold {p a : ℕ} {ε : ℝ} (hp : 0 < p) (ha : 0 < a)
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / a) :
    ε * log p = log ((a : ℝ)+1) - log a := by
  have h' := congrArg Real.log h
  rw [Real.log_rpow (by exact_mod_cast hp),
    Real.log_div (by positivity) (by exact_mod_cast ha.ne')] at h'
  exact h'

private theorem nat_pow_lt_of_log_lt {p q i j : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (i : ℝ) * log p < (j : ℝ) * log q) : p^i < q^j := by
  have hlog : log ((p : ℝ)^i) < log ((q : ℝ)^j) := by simpa only [log_pow] using h
  have hpq : (p : ℝ)^i < (q : ℝ)^j := (log_lt_log_iff (by positivity) (by positivity)).1 hlog
  exact_mod_cast hpq

/-- Strict integer-power tests for a collision at two ordered bases. -/
theorem necessary_power_window {p q a b : ℕ} {ε : ℝ}
    (hp : 0 < p) (hpq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (hpa : (p : ℝ)^ε = ((a : ℝ)+1)/a) (hqb : (q : ℝ)^ε = ((b : ℝ)+1)/b) :
    b < a ∧ q^b < p^a ∧ p^(2*a+1) < q^(2*b+1) := by
  have hq := hp.trans hpq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hba : b < a := by
    by_contra! hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hlt := Real.rpow_lt_rpow (show (0 : ℝ) ≤ p by positivity)
      (show (p : ℝ) < q by exact_mod_cast hpq) he
    rw [hpa, hqb, div_lt_div_iff₀ haR hbR] at hlt
    nlinarith
  have hbaR : (b : ℝ) < a := by exact_mod_cast hba
  have la := log_at_threshold hp ha hpa
  have lb := log_at_threshold hq hb hqb
  have h₁ := exponent_log_increasing hbR haR hbaR
  have h₂ := centered_exponent_log_decreasing hbR haR hbaR
  change (b:ℝ)*(log ((b:ℝ)+1)-log b) < (a:ℝ)*(log ((a:ℝ)+1)-log a) at h₁
  change (2*(a:ℝ)+1)*(log ((a:ℝ)+1)-log a) < (2*(b:ℝ)+1)*(log ((b:ℝ)+1)-log b) at h₂
  rw [← la, ← lb] at h₁ h₂
  refine ⟨hba, nat_pow_lt_of_log_lt hq hp ?_, nat_pow_lt_of_log_lt hp hq ?_⟩
  · apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [h₁]
  · push_cast
    apply (mul_lt_mul_iff_right₀ he).mp
    linarith only [h₂]

namespace OddRay

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.H2.R1.lean (harvitronix)
theorem neighbor_series {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => ((1/(2*a+1))^2)^k / (2*k+1 : ℝ))
      ((2*a+1)/2 * Real.log (1+a⁻¹)) := by
  apply ((Real.hasSum_log_one_add_inv ha).mul_left ((2*a+1)/2)).congr_fun
  intro k
  rw [pow_add,pow_mul]
  field_simp

theorem power_secant {x y : ℝ} (hy : 0≤y) (hxy : y≤x) (n : ℕ) :
    (n+1:ℝ)*y^n*(x-y) ≤ x^(n+1)-y^(n+1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := pow_le_pow_left₀ hy hxy (k+1)
    have h1 := mul_le_mul_of_nonneg_right ih hy
    have h2 := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hxy)
    push_cast
    rw [pow_succ x (k+1),pow_succ y (k+1)]
    rw [pow_succ y k] at h1 h2 ⊢
    nlinarith only [h1,h2]

theorem series_tail {x s : ℝ}
    (h : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) s) :
    HasSum (fun n : ℕ => x^(n+1)/(2*n+3:ℝ)) (s-1) := by
  have t := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one,pow_zero,Nat.cast_zero,mul_zero,zero_add,div_one] at t
  apply t.congr_fun
  intro n
  push_cast
  ring

theorem complement_series {x s : ℝ}
    (h : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) s) :
    HasSum (fun n : ℕ => 2*x^(n+1)/((2*n+1:ℝ)*(2*n+3))) (1-(1-x)*s) := by
  have t := (h.mul_left x).sub (series_tail h)
  rw [show 1-(1-x)*s=x*s-(s-1) by ring]
  apply t.congr_fun
  intro n
  rw [pow_succ]
  field_simp
  <;> ring

theorem series_squeeze {x y X Y : ℝ} (hy : 0<y) (hxy : y<x)
    (hxS : HasSum (fun n : ℕ => x^n/(2*n+1:ℝ)) X)
    (hyS : HasSum (fun n : ℕ => y^n/(2*n+1:ℝ)) Y) :
    (x-y)*Y ≤ 3*(X-Y) ∧ 3*(1-x)*(X-Y) < (x-y)*Y := by
  have d := sub_pos.mpr hxy
  constructor
  · have left := hyS.mul_left ((x-y)/3)
    have right := (series_tail hxS).sub (series_tail hyS)
    have comp (n : ℕ) :
        (x-y)/3 * (y^n/(2*n+1:ℝ)) ≤ x^(n+1)/(2*n+3:ℝ)-y^(n+1)/(2*n+3:ℝ) := by
      have coeff : 1/(3*(2*n+1:ℝ)) ≤ (n+1:ℝ)/(2*n+3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
      rw [←sub_div]
      calc
        _ = (1/(3*(2*n+1:ℝ))) * (y^n*(x-y)) := by field_simp
        _ ≤ ((n+1:ℝ)/(2*n+3)) * (y^n*(x-y)) :=
          mul_le_mul_of_nonneg_right coeff (by positivity)
        _ = ((n+1:ℝ)*y^n*(x-y))/(2*n+3) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (power_secant hy.le hxy.le n) (by positivity)
    have h := hasSum_le comp left right
    linarith
  · have left := hyS.mul_left (2*(x-y)/3)
    have right := (complement_series hxS).sub (complement_series hyS)
    have comp (n : ℕ) :
        2*(x-y)/3*(y^n/(2*n+1:ℝ)) ≤
        2*x^(n+1)/((2*n+1:ℝ)*(2*n+3))-2*y^(n+1)/((2*n+1:ℝ)*(2*n+3)) := by
      have coeff : 2/(3*(2*n+1:ℝ)) ≤ 2*(n+1:ℝ)/((2*n+1)*(2*n+3)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
      rw [←sub_div,←mul_sub]
      calc
        _ = (2/(3*(2*n+1:ℝ))) * (y^n*(x-y)) := by field_simp
        _ ≤ (2*(n+1:ℝ)/((2*n+1)*(2*n+3))) * (y^n*(x-y)) :=
          mul_le_mul_of_nonneg_right coeff (by positivity)
        _ = 2*((n+1:ℝ)*y^n*(x-y))/((2*n+1)*(2*n+3)) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (power_secant hy.le hxy.le n) (by norm_num)) (by positivity)
    have strict : 2*(x-y)/3*(y^1/(2*(1:ℕ)+1:ℝ)) <
        2*x^(1+1)/((2*(1:ℕ)+1:ℝ)*(2*(1:ℕ)+3))-
          2*y^(1+1)/((2*(1:ℕ)+1:ℝ)*(2*(1:ℕ)+3)) := by
      norm_num
      nlinarith only [sq_nonneg (x-y),mul_pos hy d]
    have h := hasSum_lt (i:=1) comp strict left right
    linarith
end OddRay

namespace OddRay

/-- Square window for the denominator of the central exponent ratio.
All occurrences of the unknown scale are contained in B². -/
theorem square_window {a b u v k : ℝ} (hb : 0<b) (hab : b<a) (hu : 0<u) (hv : 0<v)
    (hray : (2*a+1)*v=(2*b+1)*u)
    (ht : Real.log (1+b⁻¹) = k*Real.log (1+a⁻¹)) :
    u^2-v^2 ≤ 3*u*(2*b+1)^2*(v*k-u) ∧
      3*u*((2*b+1)^2-1)*(v*k-u) < u^2-v^2 := by
  let A := 2*a+1
  let B := 2*b+1
  let X := B/2*Real.log (1+b⁻¹)
  let Y := A/2*Real.log (1+a⁻¹)
  have ha := hb.trans hab
  have hB : 0<B := by dsimp [B]; positivity
  have hA : 0<A := by dsimp [A]; positivity
  have BA : B<A := by dsimp [A,B]; linarith
  have hY : 0<Y := by
    refine mul_pos (div_pos hA (by norm_num)) (Real.log_pos ?_)
    simp [ha]
  have hA' : A=B*u/v := (eq_div_iff hv.ne').mpr hray
  have hXY : u*X=(v*k)*Y := by
    dsimp only [X,Y]
    rw [ht,hA']
    field_simp
  have hxy : (1/A)^2 < (1/B)^2 := by
    have h := one_div_lt_one_div_of_lt hB BA
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0<1/B+1/A by positivity)]
  obtain ⟨low,high⟩ := series_squeeze (by positivity : 0<(1/A)^2) hxy
    (neighbor_series hb) (neighbor_series ha)
  change ((1/B)^2-(1/A)^2)*Y ≤ 3*(X-Y) at low
  change 3*(1-(1/B)^2)*(X-Y) < ((1/B)^2-(1/A)^2)*Y at high
  have eq : u*(X-Y)=(v*k-u)*Y := by nlinarith only [hXY]
  have low' : ((1/B)^2-(1/A)^2)*u ≤ 3*(v*k-u) := by
    apply (le_of_mul_le_mul_right (a:=Y) · hY)
    calc
      _ = u*(((1/B)^2-(1/A)^2)*Y) := by ring
      _ ≤ u*(3*(X-Y)) := mul_le_mul_of_nonneg_left low hu.le
      _ = 3*(u*(X-Y)) := by ring
      _ = _ := by rw [eq]; ring
  have high' : 3*(1-(1/B)^2)*(v*k-u) < ((1/B)^2-(1/A)^2)*u := by
    apply (lt_of_mul_lt_mul_right (a:=Y) · hY.le)
    calc
      _ = 3*(1-(1/B)^2)*((v*k-u)*Y) := by ring
      _ = u*(3*(1-(1/B)^2)*(X-Y)) := by rw [←eq]; ring
      _ < u*(((1/B)^2-(1/A)^2)*Y) := mul_lt_mul_of_pos_left high hu
      _ = _ := by ring
  have xid : ((1/B)^2-(1/A)^2)*u * (u*B^2) = u^2-v^2 := by
    rw [hA']; field_simp
  have xid' : (1-(1/B)^2)*(u*B^2)=u*(B^2-1) := by field_simp
  constructor
  · change _ ≤ 3*u*B^2*(v*k-u)
    calc
      _ = _ := xid.symm
      _ ≤ (3*(v*k-u))*(u*B^2) := mul_le_mul_of_nonneg_right low' (by positivity)
      _ = _ := by ring
  · change 3*u*(B^2-1)*(v*k-u) < _
    calc
      _ = 3*(1-(1/B)^2)*(v*k-u)*(u*B^2) := by linear_combination -3*(v*k-u)*xid'
      _ < _ := mul_lt_mul_of_pos_right high' (show 0<u*B^2 by positivity)
      _ = _ := xid

end OddRay

namespace OddRay
theorem transported_order {p q a b : ℕ} {ε : ℝ} (hp : 0<p) (hq : 0<q) (ha : 0<a) (hb : 0<b)
    (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (r s : ℕ) :
    (p^r < q^s ↔ (a+1)^r*b^s < (b+1)^s*a^r) ∧
      (q^s < p^r ↔ (b+1)^s*a^r < (a+1)^r*b^s) := by
  have p' : (0:ℝ)<p := by exact_mod_cast hp
  have q' : (0:ℝ)<q := by exact_mod_cast hq
  have a' : (0:ℝ)<a := by exact_mod_cast ha
  have b' : (0:ℝ)<b := by exact_mod_cast hb
  have pp : ((p:ℝ)^r)^ε=(((a:ℝ)+1)/a)^r := by
    rw [←ep,←Real.rpow_natCast_mul p'.le,←Real.rpow_mul_natCast p'.le,mul_comm]
  have qq : ((q:ℝ)^s)^ε=(((b:ℝ)+1)/b)^s := by
    rw [←eq,←Real.rpow_natCast_mul q'.le,←Real.rpow_mul_natCast q'.le,mul_comm]
  have go {P Q A B C D : ℝ} (hP : 0<P) (hQ : 0<Q) (hB : 0<B) (hD : 0<D)
      (pE : P^ε=A/B) (qE : Q^ε=C/D) : P<Q ↔ A*D<C*B := by
    rw [← Real.rpow_lt_rpow_iff hP.le hQ.le he,pE,qE,div_lt_div_iff₀ hB hD]
  rw [div_pow] at pp qq
  constructor
  · exact_mod_cast (go (pow_pos p' r) (pow_pos q' s) (pow_pos a' r) (pow_pos b' s) pp qq)
  · exact_mod_cast (go (pow_pos q' s) (pow_pos p' r) (pow_pos b' s) (pow_pos a' r) qq pp)

end OddRay
namespace OddRay
theorem log_ratio_of_ties {p q a b ε : ℝ} (hp : 1<p) (hq : 0<q) (ha : 0<a) (hb : 0<b)
    (ep : p^ε=(a+1)/a) (eq : q^ε=(b+1)/b) :
    Real.log (1+b⁻¹) = (Real.log q / Real.log p)*Real.log (1+a⁻¹) := by
  have hp0 : 0<p := by linarith
  have x : 1+a⁻¹ = (a+1)/a := by field_simp
  have y : 1+b⁻¹ = (b+1)/b := by field_simp
  rw [x,y,←ep,←eq,Real.log_rpow hq,Real.log_rpow hp0]
  field_simp [(Real.log_pos hp).ne']

end OddRay

open OddRay
theorem no_strict_cut {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) :
    ¬∃ r s : ℕ, (p^r < q^s ∧ (b+1)^s*a^r < (a+1)^r*b^s) ∨
      (q^s < p^r ∧ (a+1)^r*b^s < (b+1)^s*a^r) := by
  rintro ⟨r,s,h|h⟩
  · exact ((transported_order hp.pos hq.pos ha hb he ep eq r s).1.mp h.1).not_gt h.2
  · exact ((transported_order hp.pos hq.pos ha hb he ep eq r s).2.mp h.1).not_gt h.2

theorem centered_error {a b L : ℝ} (hb : 1≤b) (ba : b<a)
    (logs : Real.log (1+b⁻¹)=L*Real.log (1+a⁻¹)) :
    let A:=2*a+1
    let B:=2*b+1
    0<B*L-A ∧ (2*B)*(B*L-A)<L := by
  let A:=2*a+1
  let B:=2*b+1
  have small : B<A := by dsimp [A,B];linarith
  have big : 3≤B := by dsimp [B];linarith
  have bp : 0<B := by linarith
  have ap : 0<A := bp.trans small
  obtain ⟨lo,hi⟩ := square_window (u:=A) (v:=B) (by linarith) ba ap bp (by dsimp [A,B];ring) logs
  change A^2-B^2≤3*A*B^2*(B*L-A) at lo
  change 3*A*(B^2-1)*(B*L-A)<A^2-B^2 at hi
  have diff : 0<B*L-A := by
    by_contra! bad
    have non := mul_nonpos_of_nonneg_of_nonpos (show 0≤3*A*B^2 by positivity) bad
    nlinarith only [lo,non,mul_pos (sub_pos.mpr small) (add_pos ap bp)]
  have wide : 2*B^2≤3*(B^2-1) := by nlinarith only [mul_nonneg (by linarith : 0≤B-3) (by linarith : 0≤B+3)]
  have bh : 2*B^2*(B*L-A) < A := by
    apply lt_of_mul_lt_mul_left (a:=A)
    · nlinarith only [hi,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right wide diff.le) ap.le,sq_nonneg B]
    · exact ap.le
  refine ⟨diff,?_⟩
  apply lt_of_mul_lt_mul_left (a:=B)
  · nlinarith only [bh,diff]
  · exact bp.le
theorem level_bound {p q a b : ℕ} (hp : p.Prime) (hb : 3≤b) (hq : q≤a+1)
    (up : p^(2*a+1)<q^(2*b+1)) : a<(2*b+1)*(Nat.log 2 (2*b+1)+1) := by
  let B:=2*b+1
  have B7 : 7≤B := by dsimp [B];omega
  have grow {z : ℕ} (hz : 7≤z) : (z+1)^2≤2^z := by
    induction z,hz using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith only [ih,Nat.mul_le_mul_left n hn,hn]
  have wins : 2^(2*a+1)<(a+1)^B := (Nat.pow_le_pow_left hp.two_le _).trans_lt (up.trans_le (Nat.pow_le_pow_left hq _))
  have small : a+1<B^2 := by
    by_contra! large
    let z:=Nat.sqrt (a+1)
    have Bz : B≤z := Nat.le_sqrt.mpr (by simpa only [pow_two] using large)
    have powb : a+1≤2^z := (Nat.lt_succ_sqrt' (a+1)).le.trans (grow (B7.trans Bz))
    have v : z*B≤a+1 := (Nat.mul_le_mul_left z Bz).trans (Nat.sqrt_le _)
    apply wins.not_ge
    calc
      (a+1)^B ≤ (2^z)^B := Nat.pow_le_pow_left powb _
      _ = 2^(z*B) := (pow_mul ..).symm
      _ ≤ 2^(2*a+1) := Nat.pow_le_pow_right (by decide) (by omega)
  let t:=Nat.log 2 B+1
  have bt : B<2^t := (Nat.log_lt_iff_lt_pow (by decide) (by omega : B≠0)).mp (by dsimp [t];omega)
  have le : a+1≤2^(2*t) := by
    rw [mul_comm 2,pow_mul];exact small.le.trans (Nat.pow_le_pow_left bt.le _)
  have w := wins.trans_le (Nat.pow_le_pow_left le B)
  rw [←pow_mul] at w
  by_contra! bad
  exact w.not_ge (Nat.pow_le_pow_right (by decide) (by nlinarith only [bad,show a≥B*t by exact bad]))
/- Each finite row checks the two prime-power windows and supplies exact
integer separating powers for every remaining valuation-supported prime pair. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem higher_relations {b : ℕ} (lo : 3≤b) (hi : b≤32) :
    ∃ (U : ℕ) (cuts : List (ℕ × ℕ)), U=(2*b+1)*(Nat.log 2 (2*b+1)+1) ∧
    ∀ a∈List.range U, b<a →
      let ps:=(a.primeFactorsList++(a+1).primeFactorsList++b.primeFactorsList++(b+1).primeFactorsList).eraseDups
      ∀ p∈ps, ∀ q∈ps, p<q → q≤a+1 → q^b<p^a → p^(2*a+1)<q^(2*b+1) →
      ∃ c∈cuts, (p^c.1<q^c.2 ∧ (b+1)^c.2*a^c.1<(a+1)^c.1*b^c.2) ∨
        (q^c.2<p^c.1 ∧ (a+1)^c.1*b^c.2<(b+1)^c.2*a^c.1) := by
  interval_cases b
  · exact ⟨21,[(10,3),(11,3),(19,12)],by decide,by decide +kernel⟩
  · exact ⟨36,[(4,1),(16,11),(21,5)],by decide,by decide +kernel⟩
  · exact ⟨44,[(7,3),(9,2),(11,7),(13,6),(16,7)],by decide,by decide +kernel⟩
  · exact ⟨52,[(9,4),(10,3),(11,4),(18,7),(19,4),(34,7),(41,28),(62,35)],by decide,by decide +kernel⟩
  · exact ⟨60,[(11,3),(11,4),(26,5)],by decide,by decide +kernel⟩
  · exact ⟨85,[(4,1),(11,2),(14,5),(23,10),(49,12)],by decide,by decide +kernel⟩
  · exact ⟨95,[(7,4),(16,7),(17,3),(24,7),(49,16)],by decide,by decide +kernel⟩
  · exact ⟨105,[(9,2),(17,5),(23,4),(29,5),(34,23),(37,10),(47,8)],by decide,by decide +kernel⟩
  · exact ⟨115,[(6,1),(7,3),(23,7),(31,9),(43,7)],by decide,by decide +kernel⟩
  · exact ⟨125,[(10,3),(11,3),(14,5),(41,12),(44,7),(49,12),(64,13)],by decide,by decide +kernel⟩
  · exact ⟨135,[(14,5),(19,3),(21,5),(37,10)],by decide,by decide +kernel⟩
  · exact ⟨145,[(8,3),(11,3),(14,5),(17,8),(23,13),(26,5),(29,24),(37,16),(46,31)],by decide,by decide +kernel⟩
  · exact ⟨155,[(9,2),(13,2),(13,6),(16,3),(16,11),(19,12),(20,3),(23,10),(33,5),(127,19)],by decide,by decide +kernel⟩
  · exact ⟨198,[(20,3),(26,7),(49,12),(64,37),(67,26),(565,242),(607,89)],by decide,by decide +kernel⟩
  · exact ⟨210,[(7,4),(14,5),(16,13),(18,7),(19,12),(19,13),(37,10),(42,11),(44,19),(49,12),(94,23)],by decide,by decide +kernel⟩
  · exact ⟨222,[(21,5),(23,6),(31,8),(40,7),(48,7),(67,25),(69,10),(191,45)],by decide,by decide +kernel⟩
  · exact ⟨234,[(8,3),(21,5),(24,7),(31,17),(43,18),(64,9),(72,17),(78,11)],by decide,by decide +kernel⟩
  · exact ⟨246,[(9,2),(24,11),(29,5),(51,22),(83,14),(87,31),(104,23),(397,217)],by decide,by decide +kernel⟩
  · exact ⟨258,[(11,3),(13,6),(14,5),(24,7),(26,5),(30,13),(51,7),(67,25)],by decide,by decide +kernel⟩
  · exact ⟨270,[(6,1),(9,2),(14,5),(17,6),(19,12),(22,3),(38,9),(38,11),(104,23),(225,53)],by decide,by decide +kernel⟩
  · exact ⟨282,[(9,2),(17,6),(23,13),(29,7),(31,16),(37,5),(38,15),(43,7),(54,13),(58,25)],by decide,by decide +kernel⟩
  · exact ⟨294,[(21,5),(27,8),(30,13),(37,5),(37,10),(37,13),(52,7)],by decide,by decide +kernel⟩
  · exact ⟨306,[(9,2),(15,2),(17,4),(17,5),(25,4),(31,9),(35,22),(37,10),(44,9),(47,18),(53,7),(61,11),(64,15),(111,20),(167,22),(565,242)],by decide,by decide +kernel⟩
  · exact ⟨318,[(7,3),(17,4),(19,3),(30,7),(37,10),(38,5)],by decide,by decide +kernel⟩
  · exact ⟨330,[(14,5),(19,12),(23,3),(23,13),(54,7),(84,13)],by decide,by decide +kernel⟩
  · exact ⟨342,[(14,5),(23,11),(26,5),(29,6),(37,10),(49,16),(83,24)],by decide,by decide +kernel⟩
  · exact ⟨354,[(17,8),(18,5),(19,7),(19,12),(23,11),(24,5),(29,6),(31,4),(31,7),(39,5),(46,7),(49,12),(49,16),(65,18),(244,37)],by decide,by decide +kernel⟩
  · exact ⟨366,[(10,7),(19,13),(24,11),(25,8),(35,6),(37,16),(47,6),(53,8),(54,11),(55,7),(63,23),(71,9),(79,16),(93,14),(94,21),(104,23)],by decide,by decide +kernel⟩
  · exact ⟨378,[(30,17),(37,10),(38,9),(54,11),(79,16),(106,25),(175,22)],by decide,by decide +kernel⟩
  · exact ⟨455,[(8,1),(14,5),(24,11),(27,4),(28,17),(31,9),(57,20),(84,53),(86,23)],by decide,by decide +kernel⟩
theorem first_prime_exceeds_level {p q a : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (ha : 0<a) (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((1:ℝ)+1)/1) : a+1<q := by
  obtain ⟨ba,_,up⟩ := necessary_power_window (b:=1) hp.pos pq ha (by decide) he ep (by simpa using eq)
  have growth (a : ℕ) (ha : 2≤a) : (a+1)^3≤2^(2*a+1) := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have ratio : (n+2)^3≤4*(n+1)^3 := by nlinarith only [hn,Nat.mul_le_mul_left n hn,Nat.zero_le (n^3)]
      rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add]
      exact ratio.trans (by simpa [mul_comm] using Nat.mul_le_mul_left 4 ih)
  by_contra! small
  exact up.not_ge (((Nat.pow_le_pow_left small 3).trans (growth a ba)).trans (Nat.pow_le_pow_left hp.two_le _))

end OMA.R_oeis_a000705_R5

namespace OMA.R_oeis_a000705_R5

theorem supported_mem {p a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b)
    (hit : p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1) :
    p∈(a.primeFactorsList++(a+1).primeFactorsList++b.primeFactorsList++(b+1).primeFactorsList).eraseDups := by
  simp only [List.mem_eraseDups,List.mem_append,Nat.mem_primeFactorsList ha.ne',
    Nat.mem_primeFactorsList (Nat.succ_ne_zero a),Nat.mem_primeFactorsList hb.ne',
    Nat.mem_primeFactorsList (Nat.succ_ne_zero b),hp,true_and]
  tauto

theorem supported_size {p a b : ℕ} (ha : 0<a) (hb : 0<b) (ba : b<a)
    (hit : p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1) : p≤a+1 := by
  rcases hit with h|h|h|h
  · have := Nat.le_of_dvd ha h;omega
  · exact Nat.le_of_dvd (Nat.succ_pos a) h
  · have := Nat.le_of_dvd hb h;omega
  · have := Nat.le_of_dvd (Nat.succ_pos b) h;omega

theorem supported_two {p q a : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p<q)
    (ha : 0<a) (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((2:ℝ)+1)/2) (qa : q≤a+1) : False := by
  obtain ⟨ba,lo,up⟩ := necessary_power_window (b:=2) hp.pos pq ha (by decide) he ep eq
  have small : a<8 := by
    by_contra! large
    have grow (n : ℕ) (hn : 8≤n) : (n+1)^5≤2^(2*n+1) := by
      induction n,hn using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        have cmp : 9*(n+2)≤10*(n+1) := by omega
        have v := Nat.pow_le_pow_left cmp 5
        rw [mul_pow,mul_pow] at v
        have t : (n+2)^5≤4*(n+1)^5 := by norm_num at v;omega
        rw [show 2*(n+1)+1=(2*n+1)+2 by omega,pow_add]
        simpa [mul_comm] using t.trans (Nat.mul_le_mul_left 4 ih)
    exact up.not_ge ((Nat.pow_le_pow_left qa _).trans ((grow a large).trans (Nat.pow_le_pow_left hp.two_le _)))
  have all : ∀ a∈List.range 8, ∀ p∈List.range 9, ∀ q∈List.range 9,
      2<a → p.Prime → q.Prime → p<q → q≤a+1 → q^2<p^a → p^(2*a+1)<q^5 →
      ∃ c∈([(9,4),(8,3)] : List (ℕ × ℕ)), (p^c.1 < q^c.2 ∧ 3^c.2*a^c.1 < (a+1)^c.1*2^c.2) ∨
        (q^c.2 < p^c.1 ∧ (a+1)^c.1*2^c.2 < 3^c.2*a^c.1) := by decide +kernel
  obtain ⟨⟨r,s⟩,_,cut⟩ := all a (List.mem_range.mpr small) p (List.mem_range.mpr (by omega))
    q (List.mem_range.mpr (by omega)) ba hp hq pq qa lo up
  exact (no_strict_cut (b:=2) hp hq ha (by decide) he ep eq) ⟨r,s,cut⟩

theorem supported_large {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p<q)
    (ha : 0<a) (hb : 0<b) (he : 0<ε) (ep : (p:ℝ)^ε=((a:ℝ)+1)/a)
    (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) (ps : p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1)
    (qs : q∣a ∨ q∣a+1 ∨ q∣b ∨ q∣b+1) : 33≤b := by
  obtain ⟨ba,lo,up⟩ := necessary_power_window hp.pos pq ha hb he ep eq
  have qa := supported_size ha hb ba qs
  by_contra! small
  by_cases b1 : b=1
  · subst b;exact (first_prime_exceeds_level hp hq pq ha he ep (by simpa using eq)).not_ge qa
  by_cases b2 : b=2
  · subst b;exact supported_two hp hq pq ha he ep eq qa
  have b3 : 3≤b := by omega
  obtain ⟨U,L,u,cert⟩ := higher_relations b3 (by omega)
  have aa : a∈List.range U := List.mem_range.mpr (by rw [u];exact level_bound hp b3 qa up)
  obtain ⟨⟨r,s⟩,_,cut⟩ := cert a aa ba p (supported_mem hp ha hb ps) q (supported_mem hq ha hb qs) pq qa lo up
  exact (no_strict_cut hp hq ha hb he ep eq) ⟨r,s,cut⟩

end OMA.R_oeis_a000705_R5

namespace ThresholdGap

/-- The prime-power window gives two-sided bounds on the gap between bases. -/
theorem base_gap {p q b d : ℕ} (hp : 1<p) (pq : p<q)
    (lo : q^b<p^(b+d)) (up : p^(2*(b+d)+1)<q^(2*b+1)) :
    (b:ℝ)*((q:ℝ)-p)<q*d*Real.log p ∧
    2*p*(d:ℝ)*Real.log p<(2*(b:ℝ)+1)*((q:ℝ)-p) := by
  have pp : 0<(p:ℝ) := by positivity
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have logLo := Real.log_lt_log (show 0<(q:ℝ)^b by positivity)
    (show (q:ℝ)^b<(p:ℝ)^(b+d) by exact_mod_cast lo)
  have logUp := Real.log_lt_log (show 0<(p:ℝ)^(2*(b+d)+1) by positivity)
    (show (p:ℝ)^(2*(b+d)+1)<(q:ℝ)^(2*b+1) by exact_mod_cast up)
  simp only [Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at logLo logUp
  have low := Real.log_le_sub_one_of_pos (div_pos pp qp)
  have high := Real.log_le_sub_one_of_pos (div_pos qp pp)
  rw [Real.log_div pp.ne' qp.ne'] at low
  rw [Real.log_div qp.ne' pp.ne'] at high
  have first := mul_le_mul_of_nonneg_right low qp.le
  have second := mul_le_mul_of_nonneg_right high pp.le
  simp only [sub_mul,div_mul_cancel₀ _ qp.ne',one_mul] at first
  simp only [sub_mul,div_mul_cancel₀ _ pp.ne',one_mul] at second
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left first (show 0 ≤ (b:ℝ) by positivity),
      mul_lt_mul_of_pos_right logLo qp]
  · nlinarith only [mul_le_mul_of_nonneg_left second (show 0 ≤ 2*(b:ℝ)+1 by positivity),
      mul_lt_mul_of_pos_right logUp pp]

/-- If both prime bases hit the level interval with the same multiplier, its
length is too short for the lower logarithmic bound, unless the base is small. -/
theorem same_multiple {p q b d m : ℕ} (hb : 0<b) (hd : 0<d) (pq : p<q)
    (blo : b ≤ m*p) (hi : m*q ≤ b+d+1)
    (ine : 2*p*(d:ℝ)*Real.log p<(2*(b:ℝ)+1)*((q:ℝ)-p)) :
    Real.log p < 3 := by
  have pp : 0<(p:ℝ) := by
    have h : 0<p := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hb blo)
    exact_mod_cast h
  have B : (1:ℝ) ≤ b := by exact_mod_cast hb
  have D : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ml : (b:ℝ) ≤ m*p := by exact_mod_cast blo
  have mh : (m:ℝ)*q ≤ b+d+1 := by exact_mod_cast hi
  have w : (m:ℝ)*(q-p) ≤ d+1 := by linarith
  have pos : 0 ≤ (q:ℝ)-p := sub_nonneg.mpr (by exact_mod_cast pq.le)
  have c : 2*(b:ℝ)+1 ≤ 3*(m*p) := by linarith
  by_contra! h
  nlinarith only [ine,mul_le_mul_of_nonneg_right c pos,
    mul_le_mul_of_nonneg_left w (show 0 ≤ 3*(p:ℝ) by positivity),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(p:ℝ)*d by positivity),
    mul_le_mul_of_nonneg_left D pp.le]

/-- When the quotient multiples differ, one full prime step must fit into the
interval length plus the accumulated displacement of its multiples. -/
theorem distinct_multiples {p q b d m n : ℕ} (pq : p<q) (mn : m≠n)
    (mpl : b ≤ m*p) (mph : m*p ≤ b+d+1) (nql : b ≤ n*q) (nqh : n*q ≤ b+d+1) :
    (p:ℝ)  ≤  d+1+n*((q:ℝ)-p) := by
  have xpos : 0 ≤ (n:ℝ)*((q:ℝ)-p) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast pq.le))
  have ml : (b:ℝ) ≤ m*p := by exact_mod_cast mpl
  have mh : (m:ℝ)*p ≤ b+d+1 := by exact_mod_cast mph
  have nl : (b:ℝ) ≤ n*q := by exact_mod_cast nql
  have nh : (n:ℝ)*q ≤ b+d+1 := by exact_mod_cast nqh
  rcases lt_or_gt_of_ne mn with h | h
  · have s : ((m:ℝ)+1)*p ≤ n*p := by exact_mod_cast Nat.mul_le_mul_right p h
    nlinarith only [s,nh,ml,xpos]
  · have s : ((n:ℝ)+1)*p ≤ m*p := by exact_mod_cast Nat.mul_le_mul_right p h
    nlinarith only [s,nl,mh]

end ThresholdGap

namespace ThresholdGap
/-- Two divisors of the level interval, when they satisfy the threshold window,
bound the smaller base in terms of the interval length. -/
theorem strip_log {p q b d m n : ℕ} (hp : 1<p) (pq : p<q) (hd : 0<d)
    (db : d+1 ≤ b) (lo : q^b<p^(b+d)) (up : p^(2*(b+d)+1)<q^(2*b+1))
    (mpl : b ≤ m*p) (mph : m*p ≤ b+d+1) (nql : b ≤ n*q) (nqh : n*q ≤ b+d+1) :
    Real.log p < 3 ∨ (p:ℝ)  ≤  d+1+2*d*Real.log p := by
  obtain ⟨lower,upper⟩ := base_gap hp pq lo up
  by_cases eq : m=n
  · subst n
    exact Or.inl (same_multiple (by omega) hd pq mpl nqh upper)
  right
  have t := distinct_multiples pq eq mpl mph nql nqh
  have br : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have nq : (n:ℝ)*q ≤ 2*b := by exact_mod_cast (show n*q ≤ 2*b by omega)
  have npos : 0<n := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega : 0<b) nql)
  have nr : 0<(n:ℝ) := by exact_mod_cast npos
  have dl : 0 ≤ (d:ℝ)*Real.log p := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp.le))
  have small : (n:ℝ)*((q:ℝ)-p) < 2*d*Real.log p := by
    apply (mul_lt_mul_iff_right₀ br).mp
    nlinarith only [mul_lt_mul_of_pos_left lower nr,mul_le_mul_of_nonneg_right nq dl]
  linarith

theorem strip_base_bound {p d : ℕ} (hp : 1<p) (hd : 0<d)
    (h : Real.log p < 3 ∨ (p:ℝ) ≤ d+1+2*d*Real.log p) :
    p  ≤  32*(d+1)^2 := by
  rcases h with h | h
  · have lt64 : p<64 := by
      by_contra! big
      have hlog := Real.log_le_log (show (0:ℝ)<2^6 by norm_num)
        (show (2:ℝ)^6 ≤ p by exact_mod_cast big)
      rw [Real.log_pow] at hlog
      have half := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
      rw [Real.log_inv] at half
      norm_num at half hlog
      linarith
    have sm := Nat.pow_le_pow_left (show 2 ≤ d+1 by omega) 2
    omega
  have pp : 0 ≤ (p:ℝ) := by positivity
  have sy := Real.sq_sqrt pp
  have sl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (show 0<(p:ℝ) by positivity))
  rw [Real.log_sqrt pp] at sl
  have lg : Real.log p ≤ 2*Real.sqrt p := by linarith
  have coarse : (p:ℝ) ≤ d+1+4*d*Real.sqrt p := by
    nlinarith only [h,mul_le_mul_of_nonneg_left lg (show 0 ≤ 2*(d:ℝ) by positivity)]
  have root : Real.sqrt p  ≤  5*((d:ℝ)+1) := by
    by_contra! no
    have pos : 0 < Real.sqrt p := lt_trans (by positivity : 0<5*((d:ℝ)+1)) no
    have dpos : 0 ≤ (d:ℝ) := by positivity
    nlinarith only [sy,coarse,mul_lt_mul_of_pos_right no pos,
      mul_lt_mul_of_pos_left no (by positivity : 0<(d:ℝ)+1), dpos,
      mul_nonneg dpos (Real.sqrt_nonneg (p:ℝ)),Real.sqrt_nonneg (p:ℝ)]
  have rh := pow_le_pow_left₀ (Real.sqrt_nonneg _) root 2
  exact_mod_cast (show (p:ℝ) ≤ 32*((d:ℝ)+1)^2 by nlinarith only [sy,rh,sq_nonneg ((d:ℝ)+1)])

end ThresholdGap

namespace ThresholdGap
/-- If the base gap is at least s, the lower valuation cannot exceed a
logarithmic multiple of the difference of the two valuations. -/
theorem level_from_base {p q b d s : ℕ} (hp : 1<p) (sg : p+s ≤ q)
    (h : (b:ℝ)*((q:ℝ)-p)<q*d*Real.log p) (hs : 0<s) :
    (s:ℝ)*b < (p+s)*d*Real.log p := by
  have ss : (s:ℝ) ≤ (q:ℝ)-p := by
    have g : (p:ℝ)+s ≤ q := by exact_mod_cast sg
    linarith
  have dp : 0 ≤ (d:ℝ)*Real.log p := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp.le))
  have g : 0 < (q:ℝ)-p := lt_of_lt_of_le (by exact_mod_cast hs) ss
  have comp : (s:ℝ)*q ≤ ((p:ℝ)+s)*(q-p) := by
    nlinarith only [mul_le_mul_of_nonneg_left ss (show 0 ≤ (p:ℝ) by positivity)]
  apply (mul_lt_mul_iff_left₀ g).mp
  nlinarith only [mul_lt_mul_of_pos_left h (by exact_mod_cast hs : 0<(s:ℝ)),
    mul_le_mul_of_nonneg_right comp dp]

theorem log_bounded {p K : ℕ} (hp : 0<p) (bound : p ≤ 2^K) :
    Real.log p ≤ K := by
  have r := Real.log_le_log (by exact_mod_cast hp : 0<(p:ℝ))
    (by exact_mod_cast bound : (p:ℝ) ≤ 2^K)
  rw [Real.log_pow] at r
  have one := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  nlinarith only [r,mul_le_mul_of_nonneg_left one (show 0 ≤ (K:ℝ) by positivity)]

/-- A finite search bound for each prescribed gap, independent of either
valuation, whenever each prime divides an integer in the short interval. -/
theorem effective_strip {p q b d m n : ℕ} (hp : 1<p) (pq : p<q) (hd : 0<d)
    (db : d+1 ≤ b) (lo : q^b<p^(b+d)) (up : p^(2*(b+d)+1)<q^(2*b+1))
    (mpl : b ≤ m*p) (mph : m*p ≤ b+d+1) (nql : b ≤ n*q) (nqh : n*q ≤ b+d+1) :
    let K := Nat.log 2 (32*(d+1)^2)+1
    let P := 64+d+2*d*K
    p ≤ P ∧ b < (P+1)*d*K := by
  intro K P
  have strip := strip_log hp pq hd db lo up mpl mph nql nqh
  have coarse := strip_base_bound hp hd strip
  have pw : 32*(d+1)^2 < 2^K := Nat.lt_pow_succ_log_self (by decide) _
  have lg := log_bounded (p:=p) (by omega) (coarse.trans pw.le)
  have pp : p ≤ P := by
    rcases strip with small | wide
    · by_contra! big
      have p64 : 64 ≤ p := by dsimp [P] at big; omega
      have l64 := Real.log_le_log (show (0:ℝ)<2^6 by norm_num)
        (show (2:ℝ)^6 ≤ p by exact_mod_cast p64)
      rw [Real.log_pow] at l64
      have half := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
      rw [Real.log_inv] at half
      norm_num at half l64
      linarith
    · have h : (p:ℝ) ≤ (64:ℝ)+d+2*d*K := by
        nlinarith only [wide,mul_le_mul_of_nonneg_left lg (show 0 ≤ 2*(d:ℝ) by positivity)]
      exact_mod_cast h
  have base := (base_gap hp pq lo up).1
  have bl := level_from_base (s:=1) hp (by omega) base (by decide)
  have m1 := mul_le_mul_of_nonneg_left lg (show 0 ≤ ((p:ℝ)+1)*d by positivity)
  norm_num at bl
  have B : b < (p+1)*d*K := by exact_mod_cast (show (b:ℝ)<(p+1)*d*K by simpa using bl.trans_le m1)
  exact ⟨pp,B.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right pp _)))⟩

end ThresholdGap

namespace ThresholdGap

private theorem log_sixteen : Real.log 16 ≤ 4 := by
  simpa only [show (16:ℝ)=2^4 by norm_num,Real.log_pow,Nat.cast_ofNat] using
    (show Real.log (16:ℕ) ≤ (4:ℝ) from log_bounded (p:=16) (K:=4) (by decide) (by decide))

private theorem log_two_lower : (3:ℝ)/5 < Real.log 2 := by
  -- Right endpoint sums on four subintervals of [1,2].
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (4/5:ℝ))
  have k := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (5/6:ℝ))
  have t := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (6/7:ℝ))
  have u := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (7/8:ℝ))
  simp only [Real.log_div (by norm_num : (4:ℝ)≠0) (by norm_num : (5:ℝ)≠0)] at h
  rw [Real.log_div (by norm_num) (by norm_num)] at k
  rw [Real.log_div (by norm_num) (by norm_num)] at t
  rw [Real.log_div (by norm_num) (by norm_num)] at u
  have l8 : Real.log 8=3*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow];norm_num
  have l4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  norm_num at h k t u
  linarith

theorem adjacent_levels {p q b m n : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p<q) (hb : 33 ≤ b)
    (lo : q^b<p^(b+1)) (up : p^(2*(b+1)+1)<q^(2*b+1))
    (mpl : b ≤ m*p) (mph : m*p ≤ b+2) (nql : b ≤ n*q) (nqh : n*q ≤ b+2) : False := by
  obtain ⟨lower,upper⟩ := base_gap (d:=1) hp.one_lt pq lo up
  by_cases p2 : p=2
  · subst p
    have x := level_from_base (p:=2) (s:=1) (d:=1) (by decide) (by omega) lower (by decide)
    norm_num at x
    have h := (log_bounded (p:=2) (K:=1) (by decide) (by decide))
    norm_num at h
    have bval : (33:ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have q2 : q≠2 := by have := hp.two_le; omega
  have sep : p+2 ≤ q := by
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two p2
    obtain ⟨j,hj⟩ := hq.odd_of_ne_two q2
    omega
  by_cases mn : m=n
  · subst n
    have diff := Nat.mul_le_mul_left m sep
    rw [Nat.mul_add] at diff
    have mm : m ≤ 1 := by omega
    have bp : b ≤ p := mpl.trans (by simpa using Nat.mul_le_mul_right p mm)
    have lp := same_multiple (d:=1) (by omega) (by decide) pq mpl nqh upper
    have hi := Real.log_le_log (show (0:ℝ)<2^5 by norm_num)
      (show (2:ℝ)^5 ≤ p by exact_mod_cast (show 32 ≤ p by omega))
    rw [Real.log_pow] at hi
    norm_num at hi
    linarith [log_two_lower]
  have dr := distinct_multiples (d:=1) pq mn mpl mph nql nqh
  have wide : (p:ℝ) ≤ 2+2*Real.log p := by
    have nr : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega : 0<b) nql)
    have br : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
    have nq : (n:ℝ)*q ≤ 2*b := by exact_mod_cast (show n*q ≤ 2*b by omega)
    have pos := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1:ℝ) ≤ p)
    have sm : (n:ℝ)*((q:ℝ)-p) < 2*Real.log p := by
      apply (mul_lt_mul_iff_right₀ br).mp
      norm_num at lower
      nlinarith only [mul_lt_mul_of_pos_left lower nr,mul_le_mul_of_nonneg_right nq pos]
    norm_num at dr
    linarith
  have short : p<16 := by
    by_contra! ge
    have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
    have z := Real.log_le_sub_one_of_pos (show 0<(p:ℝ)/16 by positivity)
    rw [Real.log_div pp.ne' (by norm_num)] at z
    have gr : (16:ℝ) ≤ p := by exact_mod_cast ge
    linarith only [wide,z,log_sixteen,gr]
  have ne15 : p≠15 := by intro h; subst p; exact (by decide : ¬Nat.Prime 15) hp
  have lp := log_bounded (p:=p) (K:=4) hp.pos (by omega)
  have x := level_from_base (d:=1) (s:=2) hp.one_lt sep lower (by decide)
  have pr : (p:ℝ) ≤ 14 := by exact_mod_cast (show p≤14 by omega)
  have br : (33:ℝ) ≤ b := by exact_mod_cast hb
  norm_num at x lp
  nlinarith only [x,br,pr,mul_le_mul_of_nonneg_left lp (show 0 ≤ (p:ℝ)+2 by positivity)]

end ThresholdGap

namespace ThresholdGap

/-- A collision along a=kb traps the base q below p^k, with a two-sided
estimate for the distance. The hypotheses are the centered logarithmic window. -/
theorem integer_ray_window {p q b k : ℕ} {S : ℝ} (hp : 1<p) (hq : 0<q) (hb : 0<b) (hk : 2 ≤ k)
    (slope : S*Real.log p=Real.log q) (sk : S<(k:ℝ))
    (center : 0<(2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))<S) :
    q<p^k ∧ (q:ℝ)*((k:ℝ)-1)*Real.log p<2*(2*(b:ℝ)+1)*((p:ℝ)^k-q) ∧
    (2*(b:ℝ)+1)*((p:ℝ)^k-q)<(p:ℝ)^k*((k:ℝ)-1)*Real.log p := by
  let B:ℝ:=2*b+1
  let E:ℝ:=B*S-(2*(k:ℝ)*b+1)
  change 0<E at center
  change 2*B*E<S at err
  have B3 : 3 ≤ B := by
    dsimp [B]
    have r : (1:ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have k2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have kpos : 0<(k:ℝ)-1 := by linarith
  have up : B*((k:ℝ)-S)<k-1 := by dsimp [B,E] at *;linarith
  have low : (k:ℝ)-1 < 2*B*((k:ℝ)-S) := by
    have twice : 2*E<(k:ℝ)-1 := by nlinarith only [mul_le_mul_of_nonneg_right B3 center.le,err,sk,k2]
    dsimp [B,E] at *
    linarith only [twice]
  have lp := Real.log_pos (by exact_mod_cast hp : (1:ℝ)<p)
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have pp : 0<(p:ℝ)^k := by positivity
  have gap : ((k:ℝ)-S)*Real.log p=Real.log ((p:ℝ)^k)-Real.log q := by rw [Real.log_pow];linarith only [slope]
  have pos := mul_pos (sub_pos.mpr sk) lp
  rw [gap] at pos
  have qr := (Real.log_lt_log_iff qp pp).mp (sub_pos.mp pos)
  have small := Real.log_le_sub_one_of_pos (div_pos pp qp)
  rw [Real.log_div pp.ne' qp.ne'] at small
  have large := Real.log_le_sub_one_of_pos (div_pos qp pp)
  rw [Real.log_div qp.ne' pp.ne'] at large
  have lo := mul_le_mul_of_nonneg_right small qp.le
  simp only [sub_mul,div_mul_cancel₀ _ qp.ne',one_mul] at lo
  have hi := mul_le_mul_of_nonneg_right large pp.le
  simp only [sub_mul,div_mul_cancel₀ _ pp.ne',one_mul] at hi
  have BL := mul_lt_mul_of_pos_right low lp
  have BU := mul_lt_mul_of_pos_right up lp
  have gap' : Real.log ((p:ℝ)^k)-Real.log q=((k:ℝ)-S)*Real.log p := gap.symm
  change _ ∧ _<2*B*_ ∧ B*_<_ 
  refine ⟨by exact_mod_cast qr,?_,?_⟩
  · have l : (q:ℝ)*(((k:ℝ)-S)*Real.log p) ≤ (p:ℝ)^k-q := by
      rw [gap];linarith only [lo]
    nlinarith only [mul_lt_mul_of_pos_left BL qp,mul_le_mul_of_nonneg_left l (show 0 ≤ 2*B by linarith)]
  · have h : (p:ℝ)^k-q ≤ (p:ℝ)^k*(((k:ℝ)-S)*Real.log p) := by
      rw [gap];linarith only [hi]
    nlinarith only [mul_lt_mul_of_pos_left BU pp,mul_le_mul_of_nonneg_left h (show 0 ≤ B by linarith)]

/-- Small common multiples force an exact congruence modulo p. -/
theorem residue {p q b k x y s t j : ℕ} (hk : 0<k) (qu : q ≤ p^k)
    (jq : j*q=x*b+s) (pm : p∣y*b+t) :
    (p:ℤ)∣(y:ℤ)*j*(↑(p^k-q):ℤ)+y*s-x*t := by
  obtain ⟨m,hm⟩ := pm
  have pwr := dvd_pow_self p hk.ne'
  obtain ⟨c,hc⟩ := pwr
  refine ⟨(y:ℤ)*j*c-x*m,?_⟩
  rw [Int.natCast_sub qu]
  have qj : (j:ℤ)*q=x*b+s := by exact_mod_cast jq
  have pn : (y:ℤ)*b+t=p*m := by exact_mod_cast hm
  have pc : ((p^k:ℕ):ℤ)=p*c := by exact_mod_cast hc
  linear_combination -(y:ℤ)*qj-(x:ℤ)*pn+(y:ℤ)*j*pc

end ThresholdGap

namespace ThresholdGap

theorem close_ray {p q b k x s j U : ℕ} (hp : 1<p) (hq : 0<q) (hb : 0<b)
    (hk : 2 ≤ k) (hx : 0<x) (xk : x ≤ k) (so : s ≤ 1) (jq : j*q=x*b+s)
    (below : q<U) (near : U ≤ 2*q)
    (lo : (q:ℝ)*((k:ℝ)-1)*Real.log p<2*(2*(b:ℝ)+1)*((U:ℝ)-q))
    (hi : (2*(b:ℝ)+1)*((U:ℝ)-q)<U*((k:ℝ)-1)*Real.log p) :
    (x:ℝ)*((k:ℝ)-1)*Real.log p<6*(j*(↑(U-q):ℝ)) ∧
    (j:ℝ)*(↑(U-q):ℝ)<((k:ℝ)+1)*((k:ℝ)-1)*Real.log p := by
  have br : 0<(b:ℝ) := by exact_mod_cast hb
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have sr : (s:ℝ) ≤ 1 := by exact_mod_cast so
  have cross : (j:ℝ)*q=x*b+s := by exact_mod_cast jq
  have pos : 0<(j:ℝ) := by
    have h : 0 < j*q := by rw [jq];positivity
    exact_mod_cast Nat.pos_of_mul_pos_right h
  have nk : 0 ≤ (U:ℝ)-q := sub_nonneg.mpr (by exact_mod_cast below.le)
  have lpos := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have kl : 0 ≤ ((k:ℝ)-1)*Real.log p := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))) lpos.le
  have cb : (x:ℝ)*b ≤ j*q := by linarith only [cross,show 0 ≤ (s:ℝ) by positivity]
  have cu : (j:ℝ)*q ≤ ((k:ℝ)+1)*b := by
    have xr : (x:ℝ) ≤ k := by exact_mod_cast xk
    nlinarith only [cross,mul_le_mul_of_nonneg_right xr br.le,sr,b1]
  rw [Nat.cast_sub below.le]
  constructor
  · apply (mul_lt_mul_iff_right₀ br).mp
    have t := mul_lt_mul_of_pos_left lo pos
    have six : 2*(2*(b:ℝ)+1) ≤ 6*b := by linarith
    nlinarith only [t,mul_le_mul_of_nonneg_right cb kl,
      mul_le_mul_of_nonneg_right six (mul_nonneg pos.le nk)]
  · have two : 2*(b:ℝ)*((U:ℝ)-q) ≤ (2*b+1)*(U-q) := by nlinarith only [nk]
    have ur : (U:ℝ) ≤ 2*q := by exact_mod_cast near
    have dsmall : (b:ℝ)*((U:ℝ)-q)<q*((k:ℝ)-1)*Real.log p := by
      nlinarith only [two,hi,mul_le_mul_of_nonneg_right ur kl]
    apply (mul_lt_mul_iff_right₀ br).mp
    nlinarith only [mul_lt_mul_of_pos_left dsmall pos,mul_le_mul_of_nonneg_right cu kl]

theorem far_ray {p q b k y t U : ℕ} (hp : 1<p) (hb : 0<b) (hk : 2 ≤ k)
    (yp : 0<y) (yk : y ≤ k) (to1 : t ≤ 1) (pm : p∣y*b+t) (far : 2*q<U)
    (hi : (2*(b:ℝ)+1)*((U:ℝ)-q)<U*((k:ℝ)-1)*Real.log p) :
    (p:ℝ) ≤ 1+k*((k:ℝ)-1)*Real.log p := by
  have ur : 0<(U:ℝ) := by exact_mod_cast (show 0<U by omega)
  have fr : 2*(q:ℝ)<U := by exact_mod_cast far
  have br : 0<(b:ℝ) := by exact_mod_cast hb
  have low : (b:ℝ)*U < (2*(b:ℝ)+1)*((U:ℝ)-q) := by
    nlinarith only [mul_pos br (sub_pos.mpr fr),show 0 ≤ (q:ℝ) by positivity,fr]
  have bcut : (b:ℝ)<((k:ℝ)-1)*Real.log p := by
    apply (mul_lt_mul_iff_left₀ ur).mp
    nlinarith only [low,hi]
  have dv := Nat.le_of_dvd (show 0<y*b+t by positivity) pm
  have natp : p ≤ k*b+1 := dv.trans (Nat.add_le_add (Nat.mul_le_mul_right _ yk) to1)
  have pr : (p:ℝ) ≤ k*b+1 := by exact_mod_cast natp
  nlinarith only [pr,mul_le_mul_of_nonneg_left bcut.le (show 0 ≤ (k:ℝ) by positivity)]

theorem nonzero_residue {p x y s t j n : ℕ} (pp : 0<p) (ts : t ≤ 1)
    (nz : (y:ℤ)*j*n+y*s-x*t≠0) (dv : (p:ℤ)∣(y:ℤ)*j*n+y*s-x*t) :
    p ≤ y*j*n+y*s ∨ p ≤ x := by
  obtain ⟨c,h⟩ := dv
  by_cases pos : 0<c
  · left
    have lb := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show 0 ≤ (p:ℤ) by positivity)
    exact_mod_cast (show (p:ℤ) ≤ y*j*n+y*s by nlinarith only [lb,h,show 0 ≤ (x:ℤ)*t by positivity])
  · right
    have cn : c≠0 := fun e => nz (by simp [e] at h;exact h)
    have lb := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show 0 ≤ (p:ℤ) by positivity)
    have xt : x*t ≤ x := by simpa using Nat.mul_le_mul_left x ts
    have xtr : (x:ℤ)*t ≤ x := by exact_mod_cast xt
    have nonprod : 0 ≤ (y:ℤ)*j*n := by positivity
    have nonadd : 0 ≤ (y:ℤ)*s := by positivity
    exact_mod_cast (show (p:ℤ) ≤ x by nlinarith only [lb,h,xtr,nonprod,nonadd])

end ThresholdGap

namespace ThresholdGap

theorem ray_base {p q b k x y s t j : ℕ} (hp : 1<p) (hq : 0<q) (hb : 0<b) (hk : 2 ≤ k)
    (xp : 0<x) (xk : x ≤ k) (yp : 0<y) (yk : y ≤ k) (os : s ≤ 1) (ot : t ≤ 1)
    (jq : j*q=x*b+s) (pm : p∣y*b+t) (qu : q<p^k)
    (lo : (q:ℝ)*((k:ℝ)-1)*Real.log p<2*(2*(b:ℝ)+1)*((p:ℝ)^k-q))
    (hi : (2*(b:ℝ)+1)*((p:ℝ)^k-q)<(p:ℝ)^k*((k:ℝ)-1)*Real.log p) :
    let D:ℕ:=(k+1)^3
    Real.log p < 6 ∨ (p:ℝ) ≤ D+1+2*D*Real.log p := by
  intro D
  have lpos := Real.log_pos (by exact_mod_cast hp : (1:ℝ)<p)
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have dR : (D:ℝ)=((k:ℝ)+1)^3 := by simp [D]
  have ds : k ≤ D := by
    dsimp [D]
    have u : k+1 ≤ (k+1)^3 := Nat.le_self_pow (by decide : 3≠0) _
    omega
  have t3 : (k:ℝ)*((k:ℝ)+1)*(k-1) ≤ D := by
    rw [dR]
    nlinarith only [sq_nonneg (k:ℝ),k2]
  have dx : ((k:ℝ)-1)*k ≤ D := by
    rw [dR]
    nlinarith only [sq_nonneg (k:ℝ),k2,mul_nonneg (sq_nonneg (k:ℝ)) (show 0 ≤ (k:ℝ) by positivity)]
  have dnon : 0 ≤ (D:ℝ)*Real.log p := mul_nonneg (by positivity) lpos.le
  by_cases near : p^k ≤ 2*q
  · let n:=p^k-q
    obtain ⟨low,high⟩ := close_ray (U:=p^k) hp hq hb hk xp xk os jq qu near (by simpa using lo) (by simpa using hi)
    change (x:ℝ)*((k:ℝ)-1)*Real.log p<6*(j*(n:ℝ)) at low
    change (j:ℝ)*n<((k:ℝ)+1)*((k:ℝ)-1)*Real.log p at high
    have div := residue (k:=k) (by omega) qu.le jq pm
    change (p:ℤ)∣(y:ℤ)*j*n+y*s-x*t at div
    by_cases z : (y:ℤ)*j*n+y*s-x*t=0
    · left
      have e : y*j*n+y*s=x*t := by exact_mod_cast (sub_eq_zero.mp z)
      have b1 : j*n ≤ x := calc
        j*n ≤ y*(j*n) := by simpa using Nat.mul_le_mul_right (j*n) (show 1 ≤ y by omega)
        _ ≤ x*t := by nlinarith only [e,Nat.zero_le (y*s)]
        _ ≤ x := by simpa using Nat.mul_le_mul_left x ot
      have sr : (j:ℝ)*n ≤ x := by exact_mod_cast b1
      have xr : 0<(x:ℝ) := by exact_mod_cast xp
      have kl : 1 ≤ (k:ℝ)-1 := by linarith
      apply (mul_lt_mul_iff_right₀ xr).mp
      nlinarith only [low,mul_le_mul_of_nonneg_right kl (mul_nonneg xr.le lpos.le),sr]
    · right
      rcases nonzero_residue (by omega : 0<p) ot z div with small | small
      · have bound := (Nat.add_le_add (Nat.mul_le_mul_right (j*n) yk) (show y*s ≤ k by
            have h1 := Nat.mul_le_mul yk os
            simpa using h1))
        have nn : p ≤ k*(j*n)+k := small.trans (by simpa [Nat.mul_assoc] using bound)
        have nr : (p:ℝ) ≤ k*((j:ℝ)*n)+k := by exact_mod_cast nn
        have kd : (k:ℝ) ≤ D := by exact_mod_cast ds
        nlinarith only [nr,kd,dnon,mul_le_mul_of_nonneg_right t3 lpos.le,
          mul_le_mul_of_nonneg_left high.le (show 0 ≤ (k:ℝ) by positivity)]
      · have pd := small.trans (xk.trans ds)
        have r : (p:ℝ) ≤ D := by exact_mod_cast pd
        linarith
  · right
    have f := far_ray hp hb hk yp yk ot pm (lt_of_not_ge near) (by simpa using hi)
    nlinarith only [f,dnon,mul_le_mul_of_nonneg_right dx lpos.le,show 0 ≤ (D:ℝ) by positivity]

theorem ray_finite {p q b k x y s t j : ℕ} {S : ℝ} (hp : 1<p) (hq : 0<q) (hb : 0<b) (hk : 2 ≤ k)
    (xp : 0<x) (xk : x ≤ k) (yp : 0<y) (yk : y ≤ k) (os : s ≤ 1) (ot : t ≤ 1)
    (jq : j*q=x*b+s) (pm : p∣y*b+t)
    (slope : S*Real.log p=Real.log q) (sk : S<(k:ℝ))
    (center : 0<(2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))<S) :
    let D:ℕ:=(k+1)^3
    let P:ℕ:=4096+32*(D+1)^2
    let K:ℕ:=Nat.log 2 P+1
    p ≤ P ∧ q<P^k ∧ b<P^k*k*K := by
  intro D P K
  obtain ⟨qu,lo,hi⟩ := integer_ray_window hp hq hb hk slope sk center err
  have dich := ray_base hp hq hb hk xp xk yp yk os ot jq pm qu lo hi
  have pp : p ≤ P := by
    rcases dich with lg | wide
    · have small : p<4096 := by
        by_contra! large
        have h := Real.log_le_log (show (0:ℝ)<2^12 by norm_num)
          (show (2:ℝ)^12 ≤ p by exact_mod_cast large)
        rw [Real.log_pow] at h
        have half := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
        rw [Real.log_inv] at half
        norm_num at half h
        linarith
      dsimp [P];omega
    · have d0 : 0<D := by dsimp [D];positivity
      have u := strip_base_bound (d:=D) hp d0 (Or.inr wide)
      dsimp [P];omega
  have kp := Nat.lt_pow_succ_log_self (by decide : 1<2) P
  have lg := log_bounded (by omega : 0<p) (pp.trans kp.le)
  have np : 1 ≤ (p:ℝ)^k-q := by
    have h : q+1 ≤ p^k := qu
    have h' : (q:ℝ)+1 ≤ (p:ℝ)^k := by exact_mod_cast h
    linarith
  have pw := Nat.pow_le_pow_left pp k
  have lim : ((p:ℝ)^k)*((k:ℝ)-1)*Real.log p ≤ (P:ℝ)^k*k*K := by
    have powR : (p:ℝ)^k ≤ (P:ℝ)^k := by exact_mod_cast pw
    have pos := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
    have jb : ((k:ℝ)-1) ≤ k := by linarith
    have jz : 0 ≤ (k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))
    exact mul_le_mul (mul_le_mul powR jb jz (by positivity)) lg pos.le (by positivity)
  have br : (b:ℝ)<(P:ℝ)^k*k*K := by
    nlinarith only [hi,lim,mul_le_mul_of_nonneg_left np (show 0 ≤ 2*(b:ℝ)+1 by positivity),
      show 0 ≤ (b:ℝ) by positivity]
  exact ⟨pp,qu.trans_le pw,by exact_mod_cast br⟩

end ThresholdGap

namespace ThresholdGap

/-- The logarithmic mean lies between its two endpoint bounds. -/
theorem log_excess {q U : ℝ} (qp : 0<q) (qu : q≤U) :
    0 ≤ U-q-q*(Real.log U-Real.log q) ∧
    q*(U-q-q*(Real.log U-Real.log q)) ≤ (U-q)^2 := by
  have up := qp.trans_le qu
  have ll := Real.log_le_sub_one_of_pos (div_pos up qp)
  have ul := Real.log_le_sub_one_of_pos (div_pos qp up)
  rw [Real.log_div up.ne' qp.ne'] at ll
  rw [Real.log_div qp.ne' up.ne'] at ul
  have l := mul_le_mul_of_nonneg_right ll qp.le
  have u := mul_le_mul_of_nonneg_right ul up.le
  simp only [sub_mul,div_mul_cancel₀ _ qp.ne',one_mul] at l u
  try rw [div_mul_cancel₀ _ up.ne'] at u
  have logpos := sub_nonneg.mpr (Real.log_le_log qp qu)
  have upper : q*(Real.log U-Real.log q) ≤ U-q := by linarith only [l]
  have lower : U-q ≤ U*(Real.log U-Real.log q) := by linarith only [u]
  constructor
  · linarith only [upper]
  · have h1 := mul_le_mul_of_nonneg_left lower qp.le
    have h2 := mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr qu)
    nlinarith only [h1,h2]

/-- Rational approximation forced by a level ray a=kb and a multiple jq=xb+s
in one of the two adjacent level pairs. -/
theorem ray_approx {p q b k x s j : ℕ} {S : ℝ} (hp : 1<p) (hq : 0<q) (hb : 0<b)
    (hk : 2 ≤ k) (xp : 0<x) (xk : x ≤ k) (so : s ≤ 1) (jq : j*q=x*b+s)
    (slope : S*Real.log p=Real.log q) (sk : S<(k:ℝ))
    (center : 0<(2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))<S)
    (near : p^k ≤ 2*q) :
    let n:=p^k-q
    let M:=2*j*n
    let V:=x*(k-1)
    let W:ℝ:=((k:ℝ)+1)^2*(1+Real.log p)
    0 < V ∧ (M:ℝ) ≤ 2*W ∧ V ≤ (k+1)^2 ∧
      q*|((V:ℝ)*Real.log p)-M| ≤ 6*W^2 := by
  intro n M V W
  obtain ⟨qu,lo,hi⟩ := integer_ray_window hp hq hb hk slope sk center err
  obtain ⟨_,jn⟩ := close_ray (U:=p^k) hp hq hb hk xp xk so jq qu near (by simpa using lo) (by simpa using hi)
  change (j:ℝ)*n<((k:ℝ)+1)*((k:ℝ)-1)*Real.log p at jn
  let B:ℝ:=2*b+1
  let E:ℝ:=B*S-(2*(k:ℝ)*b+1)
  let G:ℝ:=Real.log ((p:ℝ)^k)-Real.log q
  have nn : (n:ℝ)=(p:ℝ)^k-q := by dsimp [n];rw [Nat.cast_sub qu.le,Nat.cast_pow]
  have xr : 0<(x:ℝ) := by exact_mod_cast xp
  have kr : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have pr := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have cross : (j:ℝ)*q=x*b+s := by exact_mod_cast jq
  have nonS : (s:ℝ) ≤ 1 := by exact_mod_cast so
  have jp : 1 ≤ j := Nat.pos_of_mul_pos_right (show 0<j*q by rw [jq];positivity)
  have jreal : (1:ℝ) ≤ j := by exact_mod_cast jp
  have xle : (x:ℝ) ≤ k := by exact_mod_cast xk
  have bp : 0<B := by dsimp [B];positivity
  have posE : 0<E := center
  have ecut : 2*B*E<S := err
  have eprod : q*E ≤ (k:ℝ)^2 := by
    have qb : (q:ℝ) ≤ k*B := by
      have lb : q ≤ j*q := by simpa using Nat.mul_le_mul_right q jp
      have ur : (q:ℝ) ≤ j*q := by exact_mod_cast lb
      dsimp [B]
      nlinarith only [ur,cross,nonS,mul_le_mul_of_nonneg_right xle (show 0 ≤ (b:ℝ) by positivity),
        mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0 ≤ (b:ℝ) by positivity), kr]
    have bek : B*E<(k:ℝ) := by nlinarith only [ecut,sk,mul_pos bp posE]
    nlinarith only [mul_le_mul_of_nonneg_right qb posE.le,mul_le_mul_of_nonneg_left bek.le (show 0 ≤ (k:ℝ) by positivity)]
  have excess := log_excess qr (show (q:ℝ) ≤ (p:ℝ)^k by exact_mod_cast qu.le)
  change 0 ≤ _-q*G ∧ (q:ℝ)*(_-q*G)≤_ at excess
  rw [←nn] at excess
  have nonG : 0 ≤ G := sub_nonneg.mpr (Real.log_le_log qr (by exact_mod_cast qu.le))
  have BGeq : B*G=((k:ℝ)-1-E)*Real.log p := by
    dsimp [G,E,B]
    rw [Real.log_pow]
    linear_combination (2*(b:ℝ)+1)*slope
  have identity : (x:ℝ)*((k:ℝ)-1)*Real.log p-2*j*n =
      x*E*Real.log p+((x:ℝ)-2*s)*G-2*j*((n:ℝ)-q*G) := by
    have bm : (x:ℝ)*B=2*j*q+x-2*s := by dsimp [B];linarith only [cross]
    linear_combination (x:ℝ)*(-BGeq)+G*bm
  have npos : 0 ≤ (n:ℝ) := by positivity
  have cut : (j:ℝ)*n ≤ W := by dsimp [W];nlinarith only [jn,pr,sq_nonneg ((k:ℝ)+1)]
  have nb : (n:ℝ) ≤ W := (by nlinarith only [mul_le_mul_of_nonneg_right jreal npos] : (n:ℝ) ≤ j*n).trans cut
  have wk : ((k:ℝ)+1)^2 ≤ W := by
    dsimp [W];nlinarith only [mul_nonneg (sq_nonneg ((k:ℝ)+1)) pr.le]
  have Wp : 0 ≤ W := npos.trans nb
  have sk2 : (k:ℝ)+2 ≤ W := by nlinarith only [wk,kr,sq_nonneg ((k:ℝ)-1)]
  have qg : (q:ℝ)*G ≤ n := by linarith only [excess.1]
  have eBig : (q:ℝ)*x*E*Real.log p ≤ W^2 := by
    have kW : (x:ℝ)*Real.log p ≤ W := by
      dsimp [W]
      nlinarith only [mul_le_mul_of_nonneg_right xle pr.le,
        mul_nonneg (sq_nonneg (k:ℝ)) pr.le,pr,sq_nonneg ((k:ℝ)+1),mul_nonneg (show 0 ≤ (k:ℝ) by positivity) pr.le]
    have k2W : (k:ℝ)^2 ≤ W := by nlinarith only [wk,kr]
    nlinarith only [mul_le_mul (eprod.trans k2W) kW (mul_nonneg xr.le pr.le) Wp]
  have gBig : ((k:ℝ)+2)*((q:ℝ)*G) ≤ W^2 := by
    simpa [pow_two] using mul_le_mul sk2 (qg.trans nb) (mul_nonneg qr.le nonG) Wp
  have tBig : (j:ℝ)*((q:ℝ)*(n-q*G)) ≤ W^2 := by
    have h1 := mul_le_mul_of_nonneg_left excess.2 (show 0 ≤ (j:ℝ) by positivity)
    nlinarith only [h1,mul_le_mul cut nb npos Wp]
  have vr : (V:ℝ)=x*((k:ℝ)-1) := by dsimp [V];rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  have mr : (M:ℝ)=2*j*(n:ℝ) := by dsimp [M];push_cast;rfl
  refine ⟨Nat.mul_pos xp (by omega),by rw [mr];linarith only [cut],?_,?_⟩
  · exact (Nat.mul_le_mul (xk.trans (Nat.le_succ _)) (by omega : k-1 ≤ k+1)).trans_eq (pow_two _).symm
  rw [vr,mr,identity,←abs_of_pos qr,←abs_mul]
  simp only [abs_of_pos qr]
  apply abs_le.mpr
  have lowG : -((k:ℝ)+2) ≤ x-2*s := by linarith
  have hiG : (x:ℝ)-2*s ≤ k+2 := by linarith [show 0 ≤ (s:ℝ) by positivity]
  have ep : 0 ≤ (q:ℝ)*x*E*Real.log p := by positivity
  have tp : 0 ≤ (j:ℝ)*((q:ℝ)*(n-q*G)) := by positivity [excess.1]
  have qgp := mul_nonneg qr.le nonG
  constructor <;> nlinarith only [eBig,gBig,tBig,ep,tp,
    mul_le_mul_of_nonneg_right lowG qgp,mul_le_mul_of_nonneg_right hiG qgp,sq_nonneg W]

end ThresholdGap

namespace ThresholdGap

private theorem exp24 {t : ℕ} (ht : 12≤t) : (2*t+1)^2 ≤ 2^(t-1) := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-1=(n-1)+1 by omega,pow_succ 2 (n-1)]
    nlinarith only [ih,hn,Nat.mul_le_mul_left n hn]

private theorem exp8 {k : ℕ} (hk : 8≤k) : k*(k-1) ≤ 2^(k-2) := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-2=(n-2)+1 by omega,pow_succ 2 (n-2)]
    simp only [Nat.add_sub_cancel]
    have h := Nat.sub_add_cancel (by omega : 1≤n)
    nlinarith only [ih,h,Nat.mul_le_mul_left n (by omega : 3≤n),congrArg (n*·) h]

/-- An endpoint multiple of q is enough to put every integer ray in the near
half of the power window once the smaller valuation is at least 33. -/
theorem always_near {p q b k : ℕ} (hp : 1<p) (hq : 0<q) (hb : 33≤b)
    (hk : 4≤k) (qe : q≤k*b+1) (up : p^(2*(k*b)+1)<q^(2*b+1))
    (hi : (2*(b:ℝ)+1)*((p:ℝ)^k-q)<(p:ℝ)^k*((k:ℝ)-1)*Real.log p) : p^k ≤ 2*q := by
  by_contra! far
  have ur : 2*(q:ℝ)<(p:ℝ)^k := by exact_mod_cast far
  have pos : 0<(p:ℝ)^k := by positivity
  have br : 0<(b:ℝ) := by exact_mod_cast (by omega : 0<b)
  have small : (b:ℝ)<((k:ℝ)-1)*Real.log p := by
    apply lt_of_mul_lt_mul_left (a:=(p:ℝ)^k) _ pos.le
    nlinarith only [hi,mul_pos br (sub_pos.mpr ur),sub_pos.mpr (show (q:ℝ)<(p:ℝ)^k by linarith only [ur,show (0:ℝ)≤q by positivity])]
  have lp : Real.log p ≤ (p:ℝ) := by linarith [Real.log_le_sub_one_of_pos (show 0<(p:ℝ) by exact_mod_cast (by omega : 0<p))]
  have kb : ((k:ℝ)-1)*Real.log p ≤ ((k:ℝ)-1)*p :=
    mul_le_mul_of_nonneg_left lp (sub_nonneg.mpr (by exact_mod_cast (show 1≤k by omega)))
  have bs : b<(k-1)*p := by
    have km : (↑(k-1):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    exact_mod_cast (show (b:ℝ) < (↑(k-1):ℝ)*p by rw [km];exact small.trans_le kb)
  have qs : q ≤ k*(k-1)*p := by
    have lt := Nat.mul_lt_mul_of_pos_left bs (by omega : 0<k)
    simpa [Nat.mul_assoc] using qe.trans lt
  have powlo (t : ℕ) (th : t*(2*b+1)≤2*(k*b)+1) : p^t<q := by
    by_contra! rev
    have z:=Nat.pow_le_pow_left rev (2*b+1)
    rw [←pow_mul] at z
    exact up.not_ge (z.trans (Nat.pow_le_pow_right (by omega) th))
  by_cases large : 24≤k
  · let t:=k/2
    have t12 : 12≤t := by dsimp [t];omega
    have big := exp24 t12
    have cut : t*(2*b+1)≤2*(k*b)+1 := by
      have tk : 2*t≤k := by dsimp [t];omega
      have tb := Nat.mul_le_mul_left t (show 1≤2*b by omega)
      nlinarith only [Nat.mul_le_mul_right b tk,tb]
    have z:=powlo t cut
    have kp : k*(k-1)≤p^(t-1) := calc
      k*(k-1) ≤ (2*t+1)^2 := by
        have c : k ≤ 2*t+1 := by dsimp [t]; omega
        simpa [pow_two] using Nat.mul_le_mul c (show k-1≤2*t+1 by omega)
      _ ≤ 2^(t-1) := big
      _ ≤ _ := Nat.pow_le_pow_left hp _
    have ww := Nat.mul_le_mul_right p kp
    rw [←pow_succ,show t-1+1=t by omega] at ww
    omega
  · have c : (k-1)*(2*b+1) ≤ 2*(k*b)+1 := by
      have km : k-1+1=k := by omega
      have eq := congrArg (· * b) km
      nlinarith only [eq,hb,show k≤23 by omega,km]
    have z:=powlo (k-1) c
    have le : k*(k-1) ≤ p^(k-2) := by
      by_cases k8 : 8≤k
      · exact (exp8 k8).trans (Nat.pow_le_pow_left hp _)
      · have p4 : 4≤p := by
          by_contra! ps
          have h := Nat.mul_le_mul (show k-1≤6 by omega) (show p≤3 by omega)
          omega
        have k7 : k≤7 := by omega
        have v : k*(k-1)≤4^(k-2) := by interval_cases k <;> decide
        exact v.trans (Nat.pow_le_pow_left p4 _)
    have ww := Nat.mul_le_mul_right p le
    rw [←pow_succ,show k-2+1=k-1 by omega] at ww
    omega

end ThresholdGap

namespace ThresholdGap

private theorem smallprime {p : ℕ} (hp : 1<p) (h : (p:ℝ) ≤ 3+24*Real.log p) :
    p<256 := by
  by_contra! ge
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have z := Real.log_le_sub_one_of_pos (show 0<(p:ℝ)/256 by positivity)
  rw [Real.log_div pp.ne' (by norm_num)] at z
  have a := log_bounded (p:=256) (K:=8) (by decide) (by decide)
  norm_num at a
  have pr : (256:ℝ) ≤ p := by exact_mod_cast ge
  linarith

theorem small_ray {p q b k x y s t j : ℕ} (hp : 1<p) (hq : 0<q) (hb : 33 ≤ b)
    (hk : 2 ≤ k) (ks : k ≤ 3) (xp : 0<x) (xk : x ≤ k) (yp : 0<y) (yk : y ≤ k)
    (os : s ≤ 1) (ot : t ≤ 1) (jq : j*q=x*b+s) (pm : p∣y*b+t) (qu : q<p^k)
    (lo : (q:ℝ)*((k:ℝ)-1)*Real.log p<2*(2*(b:ℝ)+1)*((p:ℝ)^k-q))
    (hi : (2*(b:ℝ)+1)*((p:ℝ)^k-q)<(p:ℝ)^k*((k:ℝ)-1)*Real.log p) :
    p<256 ∧ j*(p^k-q) ≤ 64 := by
  let n:=p^k-q
  have dn : (n:ℝ)=(p:ℝ)^k-q := by dsimp [n];rw [Nat.cast_sub qu.le,Nat.cast_pow]
  have lpos := Real.log_pos (by exact_mod_cast hp : (1:ℝ)<p)
  have k2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have k3 : (k:ℝ) ≤ 3 := by exact_mod_cast ks
  have ko : 0 ≤ (k:ℝ)-1 := by linarith
  have d8 : ((k:ℝ)+1)*(k-1) ≤ 8 := by nlinarith only [sq_nonneg ((k:ℝ)-3),mul_nonneg (sub_nonneg.mpr k3) (show 0 ≤ 3+(k:ℝ) by positivity)]
  have e6 : (k:ℝ)*(k-1) ≤ 6 := by nlinarith only [mul_le_mul k3 (show (k:ℝ)-1 ≤ 2 by linarith) ko (by norm_num : 0 ≤ (3:ℝ))]
  have bz : 0<b := by omega
  have p8 {p : ℕ} (pp : 0<p) (ps : p<256) : Real.log p ≤ 8 := by
    simpa using log_bounded (p:=p) (K:=8) pp (by omega)
  by_cases near : p^k ≤ 2*q
  · obtain ⟨_,up⟩ := close_ray (U:=p^k) hp hq bz hk xp xk os jq qu near (by simpa using lo) (by simpa using hi)
    change (j:ℝ)*n<((k:ℝ)+1)*((k:ℝ)-1)*Real.log p at up
    have jn : (j:ℝ)*n<8*Real.log p := up.trans_le (mul_le_mul_of_nonneg_right d8 lpos.le)
    have dv := residue (k:=k) (by omega) qu.le jq pm
    change (p:ℤ)∣(y:ℤ)*j*n+y*s-x*t at dv
    have psmall : p<256 := by
      by_cases z : (y:ℤ)*j*n+y*s-x*t=0
      · have e : y*j*n+y*s=x*t := by exact_mod_cast (sub_eq_zero.mp z)
        have b1 : j*n ≤ x := calc
          j*n ≤ y*(j*n) := by simpa using Nat.mul_le_mul_right (j*n) (show 1 ≤ y by omega)
          _ ≤ x*t := by nlinarith only [e,Nat.zero_le (y*s)]
          _ ≤ x := by simpa using Nat.mul_le_mul_left x ot
        have ub : (j:ℝ)*n ≤ x := by exact_mod_cast b1
        have cross : (j:ℝ)*q=x*b+s := by exact_mod_cast jq
        have jpos : 0<(j:ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right (show 0<j*q by rw [jq];positivity)
        have br : (33:ℝ) ≤ b := by exact_mod_cast hb
        have cB : 2*(2*(b:ℝ)+1) ≤ 9/2*b := by linarith
        have bl : (x:ℝ)*b ≤ j*q := by linarith [show 0 ≤ (s:ℝ) by positivity]
        have xb : 0<(x:ℝ)*b := by positivity
        have hlog : Real.log p < 9/2 := by
          rw [←dn] at lo
          apply (mul_lt_mul_iff_right₀ xb).mp
          have coeff : 1 ≤ (k:ℝ)-1 := by linarith
          have kl := mul_le_mul_of_nonneg_right coeff lpos.le
          nlinarith only [mul_lt_mul_of_pos_left lo jpos,mul_le_mul_of_nonneg_right bl (mul_nonneg ko lpos.le),
            mul_le_mul_of_nonneg_left kl xb.le,mul_le_mul ub cB (by positivity) (by positivity : (0:ℝ) ≤ x)]
        by_contra! ge
        have r := Real.log_le_log (show (0:ℝ)<2^8 by norm_num) (show (2:ℝ)^8 ≤ p by exact_mod_cast ge)
        rw [Real.log_pow] at r
        norm_num at r
        linarith [Real.log_two_gt_d9]
      · rcases nonzero_residue (by omega : 0<p) ot z dv with tiny | tiny
        · have hle : p ≤ 3*(j*n)+3 := tiny.trans (by
            rw [Nat.mul_assoc]
            exact Nat.add_le_add (Nat.mul_le_mul_right _ (yk.trans ks))
              (by simpa using Nat.mul_le_mul (yk.trans ks) os))
          have pr : (p:ℝ) ≤ 3*((j:ℝ)*n)+3 := by exact_mod_cast hle
          exact smallprime hp (by linarith)
        · omega
    exact ⟨psmall,by exact_mod_cast (show (j:ℝ)*n ≤ 64 by linarith [p8 (by omega : 0<p) psmall])⟩
  · have fr : 2*q<p^k := lt_of_not_ge near
    have f := far_ray hp bz hk yp yk ot pm fr (by simpa using hi)
    have psmall := smallprime hp (by nlinarith only [f,mul_le_mul_of_nonneg_right e6 lpos.le,lpos])
    have lp := p8 (by omega : 0<p) psmall
    have ur : 2*(q:ℝ)<(p:ℝ)^k := by exact_mod_cast fr
    have br : (33:ℝ) ≤ b := by exact_mod_cast hb
    have pos : 0<(p:ℝ)^k := by positivity
    have l16 : ((k:ℝ)-1)*Real.log p ≤ 16 :=
      (mul_le_mul (show (k:ℝ)-1 ≤ 2 by linarith) lp lpos.le (by norm_num)).trans_eq (by norm_num)
    exfalso
    nlinarith only [hi,mul_le_mul_of_nonneg_right br pos.le,mul_le_mul_of_nonneg_left l16 pos.le,
      mul_pos (by positivity : 0<(b:ℝ)) (sub_pos.mpr ur),ur,(show 0 ≤ (q:ℝ) by positivity)]

end ThresholdGap

namespace ThresholdRaw
open ThresholdGap


theorem log_box {p : ℕ} (hp : 0<p) :
    (((693147180*(p^256).log2):ℕ):ℝ) ≤ (256*10^9:ℕ)*Real.log p ∧ ((256*10^9:ℕ):ℝ)*Real.log p ≤ ((693147181*((p^256).log2+1)):ℕ) := by
  let c:=((p^256).log2)
  have cdef : c=Nat.log 2 (p^256) := Nat.log2_eq_log_two
  have small : 2^c ≤ p^256 := cdef ▸ Nat.pow_log_le_self 2 (pow_ne_zero _ hp.ne')
  have big : p^256<2^(c+1) := cdef ▸ Nat.lt_pow_succ_log_self (by decide) _
  have h1 := Real.log_le_log (show 0<(2:ℝ)^c by positivity) (show (2:ℝ)^c ≤ (p:ℝ)^256 by exact_mod_cast small)
  have h2 := Real.log_le_log (show 0<(p:ℝ)^256 by positivity) (show (p:ℝ)^256 ≤ (2:ℝ)^(c+1) by exact_mod_cast big.le)
  simp only [Real.log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h1 h2
  have L : (693147180:ℝ) ≤ 10^9*Real.log 2 := by linarith [Real.log_two_gt_d9]
  have U : (10:ℝ)^9*Real.log 2 ≤ 693147181 := by linarith [Real.log_two_lt_d9]
  change (↑(693147180*c):ℝ) ≤ ((256*10^9:ℕ):ℝ)*Real.log p ∧ ((256*10^9:ℕ):ℝ)*Real.log p ≤ ↑(693147181*(c+1))
  push_cast
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right L (show 0 ≤ (c:ℝ) by positivity),
      mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 10^9)]
  · nlinarith only [mul_le_mul_of_nonneg_right U (show 0 ≤ (c:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 10^9)]

theorem ray_natural_tests {p q b k : ℕ} {S : ℝ} (hp : 1<p) (hq : 0<q) (hb : 0<b)
    (hk : 2 ≤ k) (slope : S*Real.log p=Real.log q) (sk : S<(k:ℝ))
    (cen : 0<(2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))<S) :
    let B:=2*b+1
    let n:=p^k-q
    (256*10^9:ℕ)*B*n < p^k*(k-1)*((693147181*((p^256).log2+1)):ℕ) ∧
      (2*B*(k-1)-k)*((693147180*(p^256).log2):ℕ)*q < 2*(256*10^9:ℕ)*B^2*n := by
  intro B n
  obtain ⟨qu,_,hi⟩ := integer_ray_window hp hq hb hk slope sk cen err
  have nn : (n:ℝ)=(p:ℝ)^k-q := by dsimp [n];rw [Nat.cast_sub qu.le,Nat.cast_pow]
  have br : (B:ℝ)=2*(b:ℝ)+1 := by dsimp [B];push_cast;rfl
  have k2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have km : 0 ≤ (k:ℝ)-1 := by linarith
  have bp : 0<(B:ℝ) := by rw [br]; positivity
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have pr := Real.log_pos (by exact_mod_cast hp : (1:ℝ)<p)
  have scalePos : 0<((256*10^9:ℕ):ℝ) := by norm_num
  obtain ⟨boxL,boxU⟩ := log_box (by omega : 0<p)
  have kg : k ≤ 2*B*(k-1) := by
    have bpos : 1 ≤ B := by dsimp [B];omega
    have g := Nat.mul_le_mul_right (k-1) (Nat.mul_le_mul_left 2 bpos)
    omega
  have kmr : (↑(k-1):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  constructor
  · have h : ((256*10^9:ℕ):ℝ)*B*n < (p:ℝ)^k*((k:ℝ)-1)*((693147181*((p^256).log2+1)):ℕ) := by
      rw [←br,←nn] at hi
      nlinarith only [mul_lt_mul_of_pos_left hi scalePos,
        mul_le_mul_of_nonneg_left boxU (mul_nonneg (show 0 ≤ (p:ℝ)^k by positivity) km)]
    exact_mod_cast (by simpa only [← kmr] using h : ((256*10^9:ℕ):ℝ)*B*n < (p:ℝ)^k*↑(k-1:ℕ)*((693147181*((p^256).log2+1)):ℕ))
  · let G := Real.log ((p:ℝ)^k)-Real.log q
    have g1 : (q:ℝ)*G ≤ n := by
      have h:=Real.log_le_sub_one_of_pos (show 0<(p:ℝ)^k/q by positivity)
      rw [Real.log_div (by positivity) qr.ne'] at h
      have r:=mul_le_mul_of_nonneg_right h qr.le
      simp only [sub_mul,div_mul_cancel₀ _ qr.ne',one_mul] at r
      dsimp [G];rw [nn];linarith
    let E:ℝ:=(B:ℝ)*S-(2*(k:ℝ)*b+1)
    change 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))<S at err
    have e : 2*(B:ℝ)*E<(k:ℝ) := by dsimp [E];rw [br];exact err.trans sk
    have id : (B:ℝ)*G=((k:ℝ)-1-E)*Real.log p := by
      dsimp [G,E];rw [br,Real.log_pow]
      linear_combination (2*(b:ℝ)+1)*slope
    have coeff : 0 ≤ 2*(B:ℝ)*((k:ℝ)-1)-k := by
      have kcast : (k:ℝ) ≤ 2*B*(↑(k-1):ℝ) := by exact_mod_cast kg
      rwa [sub_nonneg,←kmr]
    have cut : (2*(B:ℝ)*((k:ℝ)-1)-k)*Real.log p < 2*(B:ℝ)^2*G := by
      nlinarith only [mul_lt_mul_of_pos_right e pr,congrArg (fun z:ℝ => (2*(B:ℝ))*z) id]
    have r : (2*(B:ℝ)*((k:ℝ)-1)-k)*((693147180*(p^256).log2):ℕ)*q < 2*(256*10^9:ℕ)*(B:ℝ)^2*n := by
      have x := mul_le_mul_of_nonneg_left boxL coeff
      have t := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right cut qr) scalePos
      nlinarith only [t,mul_le_mul_of_nonneg_right x qr.le,
        mul_le_mul_of_nonneg_left g1 (show 0 ≤ 2*((256*10^9:ℕ):ℝ)*(B:ℝ)^2 by positivity)]
    have cast : (↑(2*B*(k-1)-k):ℝ)=2*(B:ℝ)*((k:ℝ)-1)-k := by
      rw [Nat.cast_sub kg];push_cast;rw [kmr]
    exact_mod_cast (by rwa [←cast] at r : (↑(2*B*(k-1)-k):ℝ)*((693147180*(p^256).log2):ℕ)*q<2*(256*10^9:ℕ)*(B:ℝ)^2*n)

end ThresholdRaw

namespace ThresholdRaw
open ThresholdGap

private theorem splitRows {gridRow : ℕ → ℕ → Bool} {k lo mid hi : ℕ}
    (l : ∀ p, lo ≤ p → p < mid → gridRow k p = true)
    (r : ∀ p, mid ≤ p → p < hi → gridRow k p = true) :
    ∀ p, lo ≤ p → p < hi → gridRow k p = true := by
  intro p lp ph
  by_cases pm : p < mid
  · exact l p lp pm
  · exact r p (by omega) ph

private theorem checkedRows {gridRow : ℕ → ℕ → Bool} {k lo n : ℕ}
    (c : (List.range' lo n).all (gridRow k) = true) :
    ∀ p, lo ≤ p → p < lo+n → gridRow k p = true := by
  intro p lp ph
  apply List.all_eq_true.mp c p
  simpa [List.mem_range'_1] using And.intro lp ph

section
variable {gridRow : ℕ → ℕ → Bool}
variable (formula : gridRow = fun k p =>
  if ¬ p.Prime then true else
  let U := p^k
  let L := ((693147180*(p^256).log2):ℕ)
  let H := ((693147181*((p^256).log2+1)):ℕ)
  (List.range' 1 64).all fun n =>
    (List.range' 1 (64/n)).all fun j =>
      [1,k].all fun x =>
        [0,1].all fun s =>
          let q := U-n
          let b := (j*q-s)/x
          let B := 2*b+1
          !(p<q && j*q=x*b+s && 33≤b &&
            (p∣b || p∣b+1 || p∣k*b || p∣k*b+1) &&
            (256*10^9:ℕ)*B*n < U*(k-1)*H && (2*B*(k-1)-k)*L*q < 2*(256*10^9:ℕ)*B^2*n))
include formula

set_option maxRecDepth 8192 in
private theorem rows_2_2_5 : ∀ p, 2 ≤ p → p < 5 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=2) (n:=3)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_5_9 : ∀ p, 5 ≤ p → p < 9 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=5) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_2_9 : ∀ p, 2 ≤ p → p < 9 → gridRow 2 p = true := splitRows (rows_2_2_5 formula) (rows_2_5_9 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_9_13 : ∀ p, 9 ≤ p → p < 13 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=9) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_13_17 : ∀ p, 13 ≤ p → p < 17 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=13) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_9_17 : ∀ p, 9 ≤ p → p < 17 → gridRow 2 p = true := splitRows (rows_2_9_13 formula) (rows_2_13_17 formula)

private theorem rows_2_2_17 : ∀ p, 2 ≤ p → p < 17 → gridRow 2 p = true := splitRows (rows_2_2_9 formula) (rows_2_9_17 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_17_21 : ∀ p, 17 ≤ p → p < 21 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=17) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_21_25 : ∀ p, 21 ≤ p → p < 25 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=21) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_17_25 : ∀ p, 17 ≤ p → p < 25 → gridRow 2 p = true := splitRows (rows_2_17_21 formula) (rows_2_21_25 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_25_29 : ∀ p, 25 ≤ p → p < 29 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=25) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_29_33 : ∀ p, 29 ≤ p → p < 33 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=29) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_25_33 : ∀ p, 25 ≤ p → p < 33 → gridRow 2 p = true := splitRows (rows_2_25_29 formula) (rows_2_29_33 formula)

private theorem rows_2_17_33 : ∀ p, 17 ≤ p → p < 33 → gridRow 2 p = true := splitRows (rows_2_17_25 formula) (rows_2_25_33 formula)

private theorem rows_2_2_33 : ∀ p, 2 ≤ p → p < 33 → gridRow 2 p = true := splitRows (rows_2_2_17 formula) (rows_2_17_33 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_33_37 : ∀ p, 33 ≤ p → p < 37 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=33) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_37_41 : ∀ p, 37 ≤ p → p < 41 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=37) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_33_41 : ∀ p, 33 ≤ p → p < 41 → gridRow 2 p = true := splitRows (rows_2_33_37 formula) (rows_2_37_41 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_41_45 : ∀ p, 41 ≤ p → p < 45 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=41) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_45_49 : ∀ p, 45 ≤ p → p < 49 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=45) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_41_49 : ∀ p, 41 ≤ p → p < 49 → gridRow 2 p = true := splitRows (rows_2_41_45 formula) (rows_2_45_49 formula)

private theorem rows_2_33_49 : ∀ p, 33 ≤ p → p < 49 → gridRow 2 p = true := splitRows (rows_2_33_41 formula) (rows_2_41_49 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_49_53 : ∀ p, 49 ≤ p → p < 53 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=49) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_53_57 : ∀ p, 53 ≤ p → p < 57 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=53) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_49_57 : ∀ p, 49 ≤ p → p < 57 → gridRow 2 p = true := splitRows (rows_2_49_53 formula) (rows_2_53_57 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_57_61 : ∀ p, 57 ≤ p → p < 61 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=57) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_61_65 : ∀ p, 61 ≤ p → p < 65 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=61) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_57_65 : ∀ p, 57 ≤ p → p < 65 → gridRow 2 p = true := splitRows (rows_2_57_61 formula) (rows_2_61_65 formula)

private theorem rows_2_49_65 : ∀ p, 49 ≤ p → p < 65 → gridRow 2 p = true := splitRows (rows_2_49_57 formula) (rows_2_57_65 formula)

private theorem rows_2_33_65 : ∀ p, 33 ≤ p → p < 65 → gridRow 2 p = true := splitRows (rows_2_33_49 formula) (rows_2_49_65 formula)

private theorem rows_2_2_65 : ∀ p, 2 ≤ p → p < 65 → gridRow 2 p = true := splitRows (rows_2_2_33 formula) (rows_2_33_65 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_65_69 : ∀ p, 65 ≤ p → p < 69 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=65) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_69_73 : ∀ p, 69 ≤ p → p < 73 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=69) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_65_73 : ∀ p, 65 ≤ p → p < 73 → gridRow 2 p = true := splitRows (rows_2_65_69 formula) (rows_2_69_73 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_73_77 : ∀ p, 73 ≤ p → p < 77 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=73) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_77_81 : ∀ p, 77 ≤ p → p < 81 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=77) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_73_81 : ∀ p, 73 ≤ p → p < 81 → gridRow 2 p = true := splitRows (rows_2_73_77 formula) (rows_2_77_81 formula)

private theorem rows_2_65_81 : ∀ p, 65 ≤ p → p < 81 → gridRow 2 p = true := splitRows (rows_2_65_73 formula) (rows_2_73_81 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_81_85 : ∀ p, 81 ≤ p → p < 85 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=81) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_85_89 : ∀ p, 85 ≤ p → p < 89 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=85) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_81_89 : ∀ p, 81 ≤ p → p < 89 → gridRow 2 p = true := splitRows (rows_2_81_85 formula) (rows_2_85_89 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_89_93 : ∀ p, 89 ≤ p → p < 93 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=89) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_93_97 : ∀ p, 93 ≤ p → p < 97 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=93) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_89_97 : ∀ p, 89 ≤ p → p < 97 → gridRow 2 p = true := splitRows (rows_2_89_93 formula) (rows_2_93_97 formula)

private theorem rows_2_81_97 : ∀ p, 81 ≤ p → p < 97 → gridRow 2 p = true := splitRows (rows_2_81_89 formula) (rows_2_89_97 formula)

private theorem rows_2_65_97 : ∀ p, 65 ≤ p → p < 97 → gridRow 2 p = true := splitRows (rows_2_65_81 formula) (rows_2_81_97 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_97_101 : ∀ p, 97 ≤ p → p < 101 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=97) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_101_105 : ∀ p, 101 ≤ p → p < 105 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=101) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_97_105 : ∀ p, 97 ≤ p → p < 105 → gridRow 2 p = true := splitRows (rows_2_97_101 formula) (rows_2_101_105 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_105_109 : ∀ p, 105 ≤ p → p < 109 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=105) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_109_113 : ∀ p, 109 ≤ p → p < 113 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=109) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_105_113 : ∀ p, 105 ≤ p → p < 113 → gridRow 2 p = true := splitRows (rows_2_105_109 formula) (rows_2_109_113 formula)

private theorem rows_2_97_113 : ∀ p, 97 ≤ p → p < 113 → gridRow 2 p = true := splitRows (rows_2_97_105 formula) (rows_2_105_113 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_113_117 : ∀ p, 113 ≤ p → p < 117 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=113) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_117_121 : ∀ p, 117 ≤ p → p < 121 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=117) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_113_121 : ∀ p, 113 ≤ p → p < 121 → gridRow 2 p = true := splitRows (rows_2_113_117 formula) (rows_2_117_121 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_121_125 : ∀ p, 121 ≤ p → p < 125 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=121) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_125_129 : ∀ p, 125 ≤ p → p < 129 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=125) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_121_129 : ∀ p, 121 ≤ p → p < 129 → gridRow 2 p = true := splitRows (rows_2_121_125 formula) (rows_2_125_129 formula)

private theorem rows_2_113_129 : ∀ p, 113 ≤ p → p < 129 → gridRow 2 p = true := splitRows (rows_2_113_121 formula) (rows_2_121_129 formula)

private theorem rows_2_97_129 : ∀ p, 97 ≤ p → p < 129 → gridRow 2 p = true := splitRows (rows_2_97_113 formula) (rows_2_113_129 formula)

private theorem rows_2_65_129 : ∀ p, 65 ≤ p → p < 129 → gridRow 2 p = true := splitRows (rows_2_65_97 formula) (rows_2_97_129 formula)

private theorem rows_2_2_129 : ∀ p, 2 ≤ p → p < 129 → gridRow 2 p = true := splitRows (rows_2_2_65 formula) (rows_2_65_129 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_129_132 : ∀ p, 129 ≤ p → p < 132 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=129) (n:=3)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_132_136 : ∀ p, 132 ≤ p → p < 136 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=132) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_129_136 : ∀ p, 129 ≤ p → p < 136 → gridRow 2 p = true := splitRows (rows_2_129_132 formula) (rows_2_132_136 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_136_140 : ∀ p, 136 ≤ p → p < 140 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=136) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_140_144 : ∀ p, 140 ≤ p → p < 144 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=140) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_136_144 : ∀ p, 136 ≤ p → p < 144 → gridRow 2 p = true := splitRows (rows_2_136_140 formula) (rows_2_140_144 formula)

private theorem rows_2_129_144 : ∀ p, 129 ≤ p → p < 144 → gridRow 2 p = true := splitRows (rows_2_129_136 formula) (rows_2_136_144 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_144_148 : ∀ p, 144 ≤ p → p < 148 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=144) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_148_152 : ∀ p, 148 ≤ p → p < 152 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=148) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_144_152 : ∀ p, 144 ≤ p → p < 152 → gridRow 2 p = true := splitRows (rows_2_144_148 formula) (rows_2_148_152 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_152_156 : ∀ p, 152 ≤ p → p < 156 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=152) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_156_160 : ∀ p, 156 ≤ p → p < 160 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=156) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_152_160 : ∀ p, 152 ≤ p → p < 160 → gridRow 2 p = true := splitRows (rows_2_152_156 formula) (rows_2_156_160 formula)

private theorem rows_2_144_160 : ∀ p, 144 ≤ p → p < 160 → gridRow 2 p = true := splitRows (rows_2_144_152 formula) (rows_2_152_160 formula)

private theorem rows_2_129_160 : ∀ p, 129 ≤ p → p < 160 → gridRow 2 p = true := splitRows (rows_2_129_144 formula) (rows_2_144_160 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_160_164 : ∀ p, 160 ≤ p → p < 164 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=160) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_164_168 : ∀ p, 164 ≤ p → p < 168 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=164) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_160_168 : ∀ p, 160 ≤ p → p < 168 → gridRow 2 p = true := splitRows (rows_2_160_164 formula) (rows_2_164_168 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_168_172 : ∀ p, 168 ≤ p → p < 172 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=168) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_172_176 : ∀ p, 172 ≤ p → p < 176 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=172) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_168_176 : ∀ p, 168 ≤ p → p < 176 → gridRow 2 p = true := splitRows (rows_2_168_172 formula) (rows_2_172_176 formula)

private theorem rows_2_160_176 : ∀ p, 160 ≤ p → p < 176 → gridRow 2 p = true := splitRows (rows_2_160_168 formula) (rows_2_168_176 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_176_180 : ∀ p, 176 ≤ p → p < 180 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=176) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_180_184 : ∀ p, 180 ≤ p → p < 184 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=180) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_176_184 : ∀ p, 176 ≤ p → p < 184 → gridRow 2 p = true := splitRows (rows_2_176_180 formula) (rows_2_180_184 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_184_188 : ∀ p, 184 ≤ p → p < 188 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=184) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_188_192 : ∀ p, 188 ≤ p → p < 192 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=188) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_184_192 : ∀ p, 184 ≤ p → p < 192 → gridRow 2 p = true := splitRows (rows_2_184_188 formula) (rows_2_188_192 formula)

private theorem rows_2_176_192 : ∀ p, 176 ≤ p → p < 192 → gridRow 2 p = true := splitRows (rows_2_176_184 formula) (rows_2_184_192 formula)

private theorem rows_2_160_192 : ∀ p, 160 ≤ p → p < 192 → gridRow 2 p = true := splitRows (rows_2_160_176 formula) (rows_2_176_192 formula)

private theorem rows_2_129_192 : ∀ p, 129 ≤ p → p < 192 → gridRow 2 p = true := splitRows (rows_2_129_160 formula) (rows_2_160_192 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_192_196 : ∀ p, 192 ≤ p → p < 196 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=192) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_196_200 : ∀ p, 196 ≤ p → p < 200 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=196) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_192_200 : ∀ p, 192 ≤ p → p < 200 → gridRow 2 p = true := splitRows (rows_2_192_196 formula) (rows_2_196_200 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_200_204 : ∀ p, 200 ≤ p → p < 204 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=200) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_204_208 : ∀ p, 204 ≤ p → p < 208 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=204) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_200_208 : ∀ p, 200 ≤ p → p < 208 → gridRow 2 p = true := splitRows (rows_2_200_204 formula) (rows_2_204_208 formula)

private theorem rows_2_192_208 : ∀ p, 192 ≤ p → p < 208 → gridRow 2 p = true := splitRows (rows_2_192_200 formula) (rows_2_200_208 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_208_212 : ∀ p, 208 ≤ p → p < 212 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=208) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_212_216 : ∀ p, 212 ≤ p → p < 216 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=212) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_208_216 : ∀ p, 208 ≤ p → p < 216 → gridRow 2 p = true := splitRows (rows_2_208_212 formula) (rows_2_212_216 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_216_220 : ∀ p, 216 ≤ p → p < 220 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=216) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_220_224 : ∀ p, 220 ≤ p → p < 224 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=220) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_216_224 : ∀ p, 216 ≤ p → p < 224 → gridRow 2 p = true := splitRows (rows_2_216_220 formula) (rows_2_220_224 formula)

private theorem rows_2_208_224 : ∀ p, 208 ≤ p → p < 224 → gridRow 2 p = true := splitRows (rows_2_208_216 formula) (rows_2_216_224 formula)

private theorem rows_2_192_224 : ∀ p, 192 ≤ p → p < 224 → gridRow 2 p = true := splitRows (rows_2_192_208 formula) (rows_2_208_224 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_224_228 : ∀ p, 224 ≤ p → p < 228 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=224) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_228_232 : ∀ p, 228 ≤ p → p < 232 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=228) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_224_232 : ∀ p, 224 ≤ p → p < 232 → gridRow 2 p = true := splitRows (rows_2_224_228 formula) (rows_2_228_232 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_232_236 : ∀ p, 232 ≤ p → p < 236 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=232) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_236_240 : ∀ p, 236 ≤ p → p < 240 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=236) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_232_240 : ∀ p, 232 ≤ p → p < 240 → gridRow 2 p = true := splitRows (rows_2_232_236 formula) (rows_2_236_240 formula)

private theorem rows_2_224_240 : ∀ p, 224 ≤ p → p < 240 → gridRow 2 p = true := splitRows (rows_2_224_232 formula) (rows_2_232_240 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_240_244 : ∀ p, 240 ≤ p → p < 244 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=240) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_244_248 : ∀ p, 244 ≤ p → p < 248 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=244) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_240_248 : ∀ p, 240 ≤ p → p < 248 → gridRow 2 p = true := splitRows (rows_2_240_244 formula) (rows_2_244_248 formula)

set_option maxRecDepth 8192 in
private theorem rows_2_248_252 : ∀ p, 248 ≤ p → p < 252 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=248) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_2_252_256 : ∀ p, 252 ≤ p → p < 256 → gridRow 2 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=2) (lo:=252) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_2_248_256 : ∀ p, 248 ≤ p → p < 256 → gridRow 2 p = true := splitRows (rows_2_248_252 formula) (rows_2_252_256 formula)

private theorem rows_2_240_256 : ∀ p, 240 ≤ p → p < 256 → gridRow 2 p = true := splitRows (rows_2_240_248 formula) (rows_2_248_256 formula)

private theorem rows_2_224_256 : ∀ p, 224 ≤ p → p < 256 → gridRow 2 p = true := splitRows (rows_2_224_240 formula) (rows_2_240_256 formula)

private theorem rows_2_192_256 : ∀ p, 192 ≤ p → p < 256 → gridRow 2 p = true := splitRows (rows_2_192_224 formula) (rows_2_224_256 formula)

private theorem rows_2_129_256 : ∀ p, 129 ≤ p → p < 256 → gridRow 2 p = true := splitRows (rows_2_129_192 formula) (rows_2_192_256 formula)

private theorem rows_2_2_256 : ∀ p, 2 ≤ p → p < 256 → gridRow 2 p = true := splitRows (rows_2_2_129 formula) (rows_2_129_256 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_2_5 : ∀ p, 2 ≤ p → p < 5 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=2) (n:=3)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_5_9 : ∀ p, 5 ≤ p → p < 9 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=5) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_2_9 : ∀ p, 2 ≤ p → p < 9 → gridRow 3 p = true := splitRows (rows_3_2_5 formula) (rows_3_5_9 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_9_13 : ∀ p, 9 ≤ p → p < 13 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=9) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_13_17 : ∀ p, 13 ≤ p → p < 17 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=13) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_9_17 : ∀ p, 9 ≤ p → p < 17 → gridRow 3 p = true := splitRows (rows_3_9_13 formula) (rows_3_13_17 formula)

private theorem rows_3_2_17 : ∀ p, 2 ≤ p → p < 17 → gridRow 3 p = true := splitRows (rows_3_2_9 formula) (rows_3_9_17 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_17_21 : ∀ p, 17 ≤ p → p < 21 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=17) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_21_25 : ∀ p, 21 ≤ p → p < 25 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=21) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_17_25 : ∀ p, 17 ≤ p → p < 25 → gridRow 3 p = true := splitRows (rows_3_17_21 formula) (rows_3_21_25 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_25_29 : ∀ p, 25 ≤ p → p < 29 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=25) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_29_33 : ∀ p, 29 ≤ p → p < 33 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=29) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_25_33 : ∀ p, 25 ≤ p → p < 33 → gridRow 3 p = true := splitRows (rows_3_25_29 formula) (rows_3_29_33 formula)

private theorem rows_3_17_33 : ∀ p, 17 ≤ p → p < 33 → gridRow 3 p = true := splitRows (rows_3_17_25 formula) (rows_3_25_33 formula)

private theorem rows_3_2_33 : ∀ p, 2 ≤ p → p < 33 → gridRow 3 p = true := splitRows (rows_3_2_17 formula) (rows_3_17_33 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_33_37 : ∀ p, 33 ≤ p → p < 37 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=33) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_37_41 : ∀ p, 37 ≤ p → p < 41 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=37) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_33_41 : ∀ p, 33 ≤ p → p < 41 → gridRow 3 p = true := splitRows (rows_3_33_37 formula) (rows_3_37_41 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_41_45 : ∀ p, 41 ≤ p → p < 45 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=41) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_45_49 : ∀ p, 45 ≤ p → p < 49 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=45) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_41_49 : ∀ p, 41 ≤ p → p < 49 → gridRow 3 p = true := splitRows (rows_3_41_45 formula) (rows_3_45_49 formula)

private theorem rows_3_33_49 : ∀ p, 33 ≤ p → p < 49 → gridRow 3 p = true := splitRows (rows_3_33_41 formula) (rows_3_41_49 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_49_53 : ∀ p, 49 ≤ p → p < 53 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=49) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_53_57 : ∀ p, 53 ≤ p → p < 57 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=53) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_49_57 : ∀ p, 49 ≤ p → p < 57 → gridRow 3 p = true := splitRows (rows_3_49_53 formula) (rows_3_53_57 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_57_61 : ∀ p, 57 ≤ p → p < 61 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=57) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_61_65 : ∀ p, 61 ≤ p → p < 65 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=61) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_57_65 : ∀ p, 57 ≤ p → p < 65 → gridRow 3 p = true := splitRows (rows_3_57_61 formula) (rows_3_61_65 formula)

private theorem rows_3_49_65 : ∀ p, 49 ≤ p → p < 65 → gridRow 3 p = true := splitRows (rows_3_49_57 formula) (rows_3_57_65 formula)

private theorem rows_3_33_65 : ∀ p, 33 ≤ p → p < 65 → gridRow 3 p = true := splitRows (rows_3_33_49 formula) (rows_3_49_65 formula)

private theorem rows_3_2_65 : ∀ p, 2 ≤ p → p < 65 → gridRow 3 p = true := splitRows (rows_3_2_33 formula) (rows_3_33_65 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_65_69 : ∀ p, 65 ≤ p → p < 69 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=65) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_69_73 : ∀ p, 69 ≤ p → p < 73 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=69) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_65_73 : ∀ p, 65 ≤ p → p < 73 → gridRow 3 p = true := splitRows (rows_3_65_69 formula) (rows_3_69_73 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_73_77 : ∀ p, 73 ≤ p → p < 77 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=73) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_77_81 : ∀ p, 77 ≤ p → p < 81 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=77) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_73_81 : ∀ p, 73 ≤ p → p < 81 → gridRow 3 p = true := splitRows (rows_3_73_77 formula) (rows_3_77_81 formula)

private theorem rows_3_65_81 : ∀ p, 65 ≤ p → p < 81 → gridRow 3 p = true := splitRows (rows_3_65_73 formula) (rows_3_73_81 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_81_85 : ∀ p, 81 ≤ p → p < 85 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=81) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_85_89 : ∀ p, 85 ≤ p → p < 89 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=85) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_81_89 : ∀ p, 81 ≤ p → p < 89 → gridRow 3 p = true := splitRows (rows_3_81_85 formula) (rows_3_85_89 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_89_93 : ∀ p, 89 ≤ p → p < 93 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=89) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_93_97 : ∀ p, 93 ≤ p → p < 97 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=93) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_89_97 : ∀ p, 89 ≤ p → p < 97 → gridRow 3 p = true := splitRows (rows_3_89_93 formula) (rows_3_93_97 formula)

private theorem rows_3_81_97 : ∀ p, 81 ≤ p → p < 97 → gridRow 3 p = true := splitRows (rows_3_81_89 formula) (rows_3_89_97 formula)

private theorem rows_3_65_97 : ∀ p, 65 ≤ p → p < 97 → gridRow 3 p = true := splitRows (rows_3_65_81 formula) (rows_3_81_97 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_97_101 : ∀ p, 97 ≤ p → p < 101 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=97) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_101_105 : ∀ p, 101 ≤ p → p < 105 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=101) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_97_105 : ∀ p, 97 ≤ p → p < 105 → gridRow 3 p = true := splitRows (rows_3_97_101 formula) (rows_3_101_105 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_105_109 : ∀ p, 105 ≤ p → p < 109 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=105) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_109_113 : ∀ p, 109 ≤ p → p < 113 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=109) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_105_113 : ∀ p, 105 ≤ p → p < 113 → gridRow 3 p = true := splitRows (rows_3_105_109 formula) (rows_3_109_113 formula)

private theorem rows_3_97_113 : ∀ p, 97 ≤ p → p < 113 → gridRow 3 p = true := splitRows (rows_3_97_105 formula) (rows_3_105_113 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_113_117 : ∀ p, 113 ≤ p → p < 117 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=113) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_117_121 : ∀ p, 117 ≤ p → p < 121 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=117) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_113_121 : ∀ p, 113 ≤ p → p < 121 → gridRow 3 p = true := splitRows (rows_3_113_117 formula) (rows_3_117_121 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_121_125 : ∀ p, 121 ≤ p → p < 125 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=121) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_125_129 : ∀ p, 125 ≤ p → p < 129 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=125) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_121_129 : ∀ p, 121 ≤ p → p < 129 → gridRow 3 p = true := splitRows (rows_3_121_125 formula) (rows_3_125_129 formula)

private theorem rows_3_113_129 : ∀ p, 113 ≤ p → p < 129 → gridRow 3 p = true := splitRows (rows_3_113_121 formula) (rows_3_121_129 formula)

private theorem rows_3_97_129 : ∀ p, 97 ≤ p → p < 129 → gridRow 3 p = true := splitRows (rows_3_97_113 formula) (rows_3_113_129 formula)

private theorem rows_3_65_129 : ∀ p, 65 ≤ p → p < 129 → gridRow 3 p = true := splitRows (rows_3_65_97 formula) (rows_3_97_129 formula)

private theorem rows_3_2_129 : ∀ p, 2 ≤ p → p < 129 → gridRow 3 p = true := splitRows (rows_3_2_65 formula) (rows_3_65_129 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_129_132 : ∀ p, 129 ≤ p → p < 132 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=129) (n:=3)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_132_136 : ∀ p, 132 ≤ p → p < 136 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=132) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_129_136 : ∀ p, 129 ≤ p → p < 136 → gridRow 3 p = true := splitRows (rows_3_129_132 formula) (rows_3_132_136 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_136_140 : ∀ p, 136 ≤ p → p < 140 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=136) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_140_144 : ∀ p, 140 ≤ p → p < 144 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=140) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_136_144 : ∀ p, 136 ≤ p → p < 144 → gridRow 3 p = true := splitRows (rows_3_136_140 formula) (rows_3_140_144 formula)

private theorem rows_3_129_144 : ∀ p, 129 ≤ p → p < 144 → gridRow 3 p = true := splitRows (rows_3_129_136 formula) (rows_3_136_144 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_144_148 : ∀ p, 144 ≤ p → p < 148 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=144) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_148_152 : ∀ p, 148 ≤ p → p < 152 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=148) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_144_152 : ∀ p, 144 ≤ p → p < 152 → gridRow 3 p = true := splitRows (rows_3_144_148 formula) (rows_3_148_152 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_152_156 : ∀ p, 152 ≤ p → p < 156 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=152) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_156_160 : ∀ p, 156 ≤ p → p < 160 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=156) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_152_160 : ∀ p, 152 ≤ p → p < 160 → gridRow 3 p = true := splitRows (rows_3_152_156 formula) (rows_3_156_160 formula)

private theorem rows_3_144_160 : ∀ p, 144 ≤ p → p < 160 → gridRow 3 p = true := splitRows (rows_3_144_152 formula) (rows_3_152_160 formula)

private theorem rows_3_129_160 : ∀ p, 129 ≤ p → p < 160 → gridRow 3 p = true := splitRows (rows_3_129_144 formula) (rows_3_144_160 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_160_164 : ∀ p, 160 ≤ p → p < 164 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=160) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_164_168 : ∀ p, 164 ≤ p → p < 168 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=164) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_160_168 : ∀ p, 160 ≤ p → p < 168 → gridRow 3 p = true := splitRows (rows_3_160_164 formula) (rows_3_164_168 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_168_172 : ∀ p, 168 ≤ p → p < 172 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=168) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_172_176 : ∀ p, 172 ≤ p → p < 176 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=172) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_168_176 : ∀ p, 168 ≤ p → p < 176 → gridRow 3 p = true := splitRows (rows_3_168_172 formula) (rows_3_172_176 formula)

private theorem rows_3_160_176 : ∀ p, 160 ≤ p → p < 176 → gridRow 3 p = true := splitRows (rows_3_160_168 formula) (rows_3_168_176 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_176_180 : ∀ p, 176 ≤ p → p < 180 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=176) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_180_184 : ∀ p, 180 ≤ p → p < 184 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=180) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_176_184 : ∀ p, 176 ≤ p → p < 184 → gridRow 3 p = true := splitRows (rows_3_176_180 formula) (rows_3_180_184 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_184_188 : ∀ p, 184 ≤ p → p < 188 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=184) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_188_192 : ∀ p, 188 ≤ p → p < 192 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=188) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_184_192 : ∀ p, 184 ≤ p → p < 192 → gridRow 3 p = true := splitRows (rows_3_184_188 formula) (rows_3_188_192 formula)

private theorem rows_3_176_192 : ∀ p, 176 ≤ p → p < 192 → gridRow 3 p = true := splitRows (rows_3_176_184 formula) (rows_3_184_192 formula)

private theorem rows_3_160_192 : ∀ p, 160 ≤ p → p < 192 → gridRow 3 p = true := splitRows (rows_3_160_176 formula) (rows_3_176_192 formula)

private theorem rows_3_129_192 : ∀ p, 129 ≤ p → p < 192 → gridRow 3 p = true := splitRows (rows_3_129_160 formula) (rows_3_160_192 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_192_196 : ∀ p, 192 ≤ p → p < 196 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=192) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_196_200 : ∀ p, 196 ≤ p → p < 200 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=196) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_192_200 : ∀ p, 192 ≤ p → p < 200 → gridRow 3 p = true := splitRows (rows_3_192_196 formula) (rows_3_196_200 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_200_204 : ∀ p, 200 ≤ p → p < 204 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=200) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_204_208 : ∀ p, 204 ≤ p → p < 208 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=204) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_200_208 : ∀ p, 200 ≤ p → p < 208 → gridRow 3 p = true := splitRows (rows_3_200_204 formula) (rows_3_204_208 formula)

private theorem rows_3_192_208 : ∀ p, 192 ≤ p → p < 208 → gridRow 3 p = true := splitRows (rows_3_192_200 formula) (rows_3_200_208 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_208_212 : ∀ p, 208 ≤ p → p < 212 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=208) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_212_216 : ∀ p, 212 ≤ p → p < 216 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=212) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_208_216 : ∀ p, 208 ≤ p → p < 216 → gridRow 3 p = true := splitRows (rows_3_208_212 formula) (rows_3_212_216 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_216_220 : ∀ p, 216 ≤ p → p < 220 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=216) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_220_224 : ∀ p, 220 ≤ p → p < 224 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=220) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_216_224 : ∀ p, 216 ≤ p → p < 224 → gridRow 3 p = true := splitRows (rows_3_216_220 formula) (rows_3_220_224 formula)

private theorem rows_3_208_224 : ∀ p, 208 ≤ p → p < 224 → gridRow 3 p = true := splitRows (rows_3_208_216 formula) (rows_3_216_224 formula)

private theorem rows_3_192_224 : ∀ p, 192 ≤ p → p < 224 → gridRow 3 p = true := splitRows (rows_3_192_208 formula) (rows_3_208_224 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_224_228 : ∀ p, 224 ≤ p → p < 228 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=224) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_228_232 : ∀ p, 228 ≤ p → p < 232 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=228) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_224_232 : ∀ p, 224 ≤ p → p < 232 → gridRow 3 p = true := splitRows (rows_3_224_228 formula) (rows_3_228_232 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_232_236 : ∀ p, 232 ≤ p → p < 236 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=232) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_236_240 : ∀ p, 236 ≤ p → p < 240 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=236) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_232_240 : ∀ p, 232 ≤ p → p < 240 → gridRow 3 p = true := splitRows (rows_3_232_236 formula) (rows_3_236_240 formula)

private theorem rows_3_224_240 : ∀ p, 224 ≤ p → p < 240 → gridRow 3 p = true := splitRows (rows_3_224_232 formula) (rows_3_232_240 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_240_244 : ∀ p, 240 ≤ p → p < 244 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=240) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_244_248 : ∀ p, 244 ≤ p → p < 248 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=244) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_240_248 : ∀ p, 240 ≤ p → p < 248 → gridRow 3 p = true := splitRows (rows_3_240_244 formula) (rows_3_244_248 formula)

set_option maxRecDepth 8192 in
private theorem rows_3_248_252 : ∀ p, 248 ≤ p → p < 252 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=248) (n:=4)
  rw [formula]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rows_3_252_256 : ∀ p, 252 ≤ p → p < 256 → gridRow 3 p = true := by
  apply checkedRows (gridRow:=gridRow) (k:=3) (lo:=252) (n:=4)
  rw [formula]
  decide +kernel

private theorem rows_3_248_256 : ∀ p, 248 ≤ p → p < 256 → gridRow 3 p = true := splitRows (rows_3_248_252 formula) (rows_3_252_256 formula)

private theorem rows_3_240_256 : ∀ p, 240 ≤ p → p < 256 → gridRow 3 p = true := splitRows (rows_3_240_248 formula) (rows_3_248_256 formula)

private theorem rows_3_224_256 : ∀ p, 224 ≤ p → p < 256 → gridRow 3 p = true := splitRows (rows_3_224_240 formula) (rows_3_240_256 formula)

private theorem rows_3_192_256 : ∀ p, 192 ≤ p → p < 256 → gridRow 3 p = true := splitRows (rows_3_192_224 formula) (rows_3_224_256 formula)

private theorem rows_3_129_256 : ∀ p, 129 ≤ p → p < 256 → gridRow 3 p = true := splitRows (rows_3_129_192 formula) (rows_3_192_256 formula)

private theorem rows_3_2_256 : ∀ p, 2 ≤ p → p < 256 → gridRow 3 p = true := splitRows (rows_3_2_129 formula) (rows_3_129_256 formula)

theorem grid_2 : ∀ p, 2 ≤ p → p < 256 → gridRow 2 p = true := rows_2_2_256 formula
theorem grid_3 : ∀ p, 2 ≤ p → p < 256 → gridRow 3 p = true := rows_3_2_256 formula

theorem grid_rejects {k p n j x s q b : ℕ} (row : gridRow k p = true)
    (hp : p.Prime) (pn : 0<n) (pj : 0<j) (size : j*n≤64)
    (xx : x=1 ∨ x=k) (xp : 0<x) (os : s≤1) (qv : q=p^k-n)
    (pq : p<q) (jq : j*q=x*b+s) (hb : 33≤b)
    (pm : p∣b ∨ p∣b+1 ∨ p∣k*b ∨ p∣k*b+1)
    (lo : (256*10^9:ℕ)*(2*b+1)*n<p^k*(k-1)*((693147181*((p^256).log2+1)):ℕ))
    (up : (2*(2*b+1)*(k-1)-k)*((693147180*(p^256).log2):ℕ)*q<2*(256*10^9:ℕ)*(2*b+1)^2*n) : False := by
  rw [formula] at row
  simp only [if_neg (not_not_intro hp)] at row
  have nm : n∈List.range' 1 64 := by
    have t := Nat.mul_le_mul_right n pj
    simp only [List.mem_range'_1];omega
  have jm : j∈List.range' 1 (64/n) := by
    have t := (Nat.le_div_iff_mul_le pn).mpr size
    simp only [List.mem_range'_1];omega
  have xm : x∈[1,k] := by simpa using xx
  have sm : s∈[0,1] := by simp;omega
  have val := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp row n nm) j jm) x xm) s sm
  have eqb : (j*q-s)/x=b := by
    rw [jq,Nat.add_sub_cancel,Nat.mul_comm x b,Nat.mul_div_cancel _ xp]
  simp only [←qv,eqb,Bool.not_eq_true',Bool.and_eq_false_imp] at val
  norm_num at lo up
  simp [pq,jq,hb,lo,up] at val
  rcases pm with h|h|h|h <;> tauto


end
theorem exclude_small_ray {p q k b x y s t j : ℕ} {S : ℝ}
    (hp : p.Prime) (pq : p<q) (hb : 33≤b) (hk : 2≤k) (ks : k≤3)
    (xx : x=1 ∨ x=k) (yy : y=1 ∨ y=k) (os : s≤1) (ot : t≤1)
    (jq : j*q=x*b+s) (pm : p∣y*b+t)
    (slope : S*Real.log p=Real.log q) (sk : S<(k:ℝ))
    (cen : 0<(2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))<S) : False := by
  let gridRow : ℕ → ℕ → Bool := fun k p =>
    if ¬ p.Prime then true else
    let U := p^k
    let L := ((693147180*(p^256).log2):ℕ)
    let H := ((693147181*((p^256).log2+1)):ℕ)
    (List.range' 1 64).all fun n =>
      (List.range' 1 (64/n)).all fun j =>
        [1,k].all fun x =>
          [0,1].all fun s =>
            let q := U-n
            let b := (j*q-s)/x
            let B := 2*b+1
            !(p<q && j*q=x*b+s && 33≤b &&
              (p∣b || p∣b+1 || p∣k*b || p∣k*b+1) &&
              (256*10^9:ℕ)*B*n < U*(k-1)*H && (2*B*(k-1)-k)*L*q < 2*(256*10^9:ℕ)*B^2*n)
  have hq := hp.pos.trans pq
  have bz : 0<b := by omega
  have xp : 0<x := by omega
  have yp : 0<y := by omega
  obtain ⟨qu,lo,hi⟩ := integer_ray_window hp.one_lt hq bz hk slope sk cen err
  obtain ⟨ps,jn⟩ := small_ray hp.one_lt hq hb hk ks xp (by omega) yp (by omega) os ot jq pm qu lo hi
  have row : gridRow k p = true := by
    rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
    · exact grid_2 (gridRow:=gridRow) rfl p hp.two_le ps
    · exact grid_3 (gridRow:=gridRow) rfl p hp.two_le ps
  have jz : 0<j := Nat.pos_of_mul_pos_right (show 0<j*q by rw [jq];positivity)
  have pm' : p∣b ∨ p∣b+1 ∨ p∣k*b ∨ p∣k*b+1 := by
    rcases yy with rfl|rfl <;> rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp_all
  have qv : q=p^k-(p^k-q) := by omega
  obtain ⟨test1,test2⟩ := ray_natural_tests hp.one_lt hq bz hk slope sk cen err
  exact grid_rejects (gridRow:=gridRow) rfl row hp (Nat.sub_pos_of_lt qu) jz jn xx xp os qv pq jq hb pm' test1 test2


end ThresholdRaw

namespace ThresholdGap

private theorem height8 {k p : ℕ} (hk : 128≤k)
    (pp : p≤4096+32*((k+1)^3+1)^2) : p≤k^8 := by
  have k3 : 1≤k^3 := Nat.one_le_pow _ _ (by omega)
  have a : (k+1)^3≤8*k^3 := by
    have h:=Nat.pow_le_pow_left (show k+1≤2*k by omega) 3
    simpa [mul_pow] using h
  have b : ((k+1)^3+1)^2≤81*k^6 := by
    have h:=Nat.pow_le_pow_left (show (k+1)^3+1≤9*k^3 by omega) 2
    simpa [mul_pow,←pow_mul] using h
  have k6 : 1≤k^6 := Nat.one_le_pow _ _ (by omega)
  have k2 : 8192≤k^2 := by
    have h:=Nat.pow_le_pow_left hk 2
    norm_num at h;omega
  calc
    p ≤ 8192*k^6 := by omega
    _ ≤ k^2*k^6 := Nat.mul_le_mul_right _ k2
    _ = k^8 := by rw [←pow_add]

private theorem log_dominates {k : ℕ} (large : 2^36≤k) :
    80000000*(Real.log (k:ℝ))^2 ≤ (k:ℝ) := by
  have kr : (2:ℝ)^36≤k := by exact_mod_cast large
  have kp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  let t:=Real.sqrt (k:ℝ)/262144
  have root := Real.sq_sqrt kp.le
  have rt : (262144:ℝ) ≤ Real.sqrt (k:ℝ) := by
    by_contra! z
    have bad:=mul_self_lt_mul_self (Real.sqrt_nonneg _) z
    have kr2 : (68719476736:ℝ) ≤ (k:ℝ) := by exact_mod_cast large
    nlinarith only [bad,root,kr2]
  have t1 : 1≤t := by dsimp [t];linarith
  have logt := Real.log_le_sub_one_of_pos (show 0<t by linarith)
  have lh : Real.log t=Real.log k/2-18*Real.log 2 := by
    dsimp [t]
    rw [Real.log_div (Real.sqrt_pos.mpr kp).ne' (by norm_num),Real.log_sqrt kp.le,
      show (262144:ℝ)=2^18 by norm_num,Real.log_pow]
    norm_num
  have lb : Real.log k≤25*t := by linarith [Real.log_two_lt_d9]
  have l0:=Real.log_nonneg (show (1:ℝ)≤k by exact_mod_cast (show 1≤k by omega))
  have l2:=pow_le_pow_left₀ l0 lb 2
  dsimp [t] at l2
  nlinarith only [l2,root,kp]

/-- The rational, positive-integer specialization of Nesterenko and
Waldschmidt, Theorem 5(2), suffices to bound all endpoint-supported
integer multiples simultaneously. -/
theorem uniform_cutoff
    (measure : ∀ p M V : ℕ, 2≤p → 0<V → ∀ L : ℝ, 1≤L → Real.log p≤L →
      |(M:ℝ)/V| *Real.exp 1≤L →
      Real.exp (-105500*L*(Real.log (max M V : ℕ)+Real.log L+1)) ≤
        |Real.log p-(M:ℝ)/V|)
    {p k M V : ℕ} (hp : 2≤p) (pp : p≤4096+32*((k+1)^3+1)^2)
    (vp : 0<V) (vb : V≤(k+1)^2)
    (mb : (M:ℝ)≤2*((k:ℝ)+1)^2*(1+Real.log p))
    (hit : (p:ℝ)^k * |(V:ℝ)*Real.log p-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log p))^2) :
    k<2^36 := by
  by_contra! large
  have k128 : 128≤k := by omega
  let h:=Real.log (k:ℝ)
  let P:=Real.log (p:ℝ)
  let W:=((k:ℝ)+1)^2*(1+P)
  let B:ℝ := (M:ℝ)/V
  have kz : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have pz : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have vz : 0<(V:ℝ) := by exact_mod_cast vp
  have v1 : (1:ℝ)≤V := by exact_mod_cast vp
  have pp0 : 1/2<P := by
    have z:= Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hp : (2:ℝ)≤p)
    dsimp [P];linarith [Real.log_two_gt_d9]
  have hh : 18≤h := by
    have z:=Real.log_le_log (by positivity : 0<(2:ℝ)^36) (by exact_mod_cast large : (2:ℝ)^36≤k)
    rw [Real.log_pow] at z
    dsimp [h];norm_num at z;linarith [Real.log_two_gt_d9]
  have h0 : 0≤h := by linarith
  have hp8 : P≤8*h := by
    have z:=Real.log_le_log pz (by exact_mod_cast height8 k128 pp : (p:ℝ)≤(k:ℝ)^8)
    simpa [P,h,Real.log_pow] using z
  have dom : 80000000*h^2≤(k:ℝ) := log_dominates large
  have kr : (128:ℝ)≤k := by exact_mod_cast k128
  have hklog : h≤(k:ℝ)-1 := Real.log_le_sub_one_of_pos kz
  have sq : ((k:ℝ)+1)^2≤4*(k:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0≤(k:ℝ)-1 by linarith) (show 0≤3*(k:ℝ)+1 by positivity)]
  have w0 : 0≤W := by dsimp [W];exact mul_nonneg (sq_nonneg _) (by linarith)
  have w2 : 2*W≤(k:ℝ)^4 := by
    have h1 : 1+P ≤ 8*(k:ℝ) := by linarith
    have h2 := mul_le_mul sq h1 (by linarith : 0≤1+P) (by positivity : 0≤4*(k:ℝ)^2)
    have h3 := mul_nonneg (show 0≤(k:ℝ)-64 by linarith) (show 0≤(k:ℝ)^3 by positivity)
    dsimp [W];nlinarith only [h2,h3]
  have mh : (M:ℝ) ≤ (k:ℝ)^4 := by dsimp [W,P] at w2; linarith only [w2,mb]
  have vh : (V:ℝ) ≤ (k:ℝ)^4 := by
    have v := (show (V:ℝ)≤((k:ℝ)+1)^2 by exact_mod_cast vb)
    have h1 := mul_nonneg (show 0≤(k:ℝ)^2-4 by nlinarith only [kr,mul_self_nonneg ((k:ℝ)-2)]) (sq_nonneg (k:ℝ))
    nlinarith only [v,sq,h1]
  have max0 : 0<((max M V:ℕ):ℝ) := by exact_mod_cast (lt_of_lt_of_le vp (le_max_right M V))
  have ht : Real.log (max M V : ℕ)≤4*h := by
    have z:=Real.log_le_log max0 (show ((max M V:ℕ):ℝ)≤(k:ℝ)^4 by simpa using max_le mh vh)
    simpa [h,Real.log_pow] using z
  have w9 : 12*W^2 ≤ (k:ℝ)^9 := by
    have w4 : W≤(k:ℝ)^4 := by linarith
    have s:=pow_le_pow_left₀ w0 w4 2
    have u:=mul_nonneg (show 0≤(k:ℝ)-12 by linarith) (show 0≤(k:ℝ)^8 by positivity)
    nlinarith only [s,u]
  have e : (k:ℝ)*P-9*h > 24000000*h^2 := by
    have v:=mul_lt_mul_of_pos_left pp0 kz
    nlinarith only [v,dom,mul_nonneg h0 (show 0≤h-1 by linarith),hh]
  have diff : |(V:ℝ)*P-M| < Real.exp (-24000000*h^2) := by
    apply (mul_lt_mul_iff_right₀ (show 0<(p:ℝ)^k by positivity)).mp
    have cmp := Real.exp_lt_exp.mpr (show 9*h < -24000000*h^2 + (k:ℝ)*P by linarith only [e])
    change Real.exp ((9:ℕ)*h) < Real.exp (-24000000*h^2+(k:ℕ)*P) at cmp
    rw [Real.exp_add,Real.exp_nat_mul h 9,Real.exp_nat_mul P k] at cmp
    dsimp only [P,h] at cmp
    rw [Real.exp_log kz,Real.exp_log pz] at cmp
    exact (hit.trans w9).trans_lt (by simpa only [mul_comm] using cmp)
  have d1 : |(V:ℝ)*P-M| < 1 := diff.trans_le (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg h]))
  have product : (V:ℝ)*(P-B)=(V:ℝ)*P-M := by dsimp [B];field_simp
  have db : |P-B| ≤ |(V:ℝ)*P-M| := by
    rw [←product,abs_mul,abs_of_pos vz]
    simpa using mul_le_mul_of_nonneg_right v1 (abs_nonneg (P-B))
  have b0 : 0≤B := by dsimp [B];positivity
  have b9 : |B| ≤ 9*h := by
    rw [abs_of_nonneg b0]
    linarith [(abs_lt.mp (db.trans_lt d1)).1]
  have hL : 1≤32*h := by linarith
  have e3 : Real.exp 1≤3 := by linarith [Real.exp_one_lt_d9]
  have bz : |B| *Real.exp 1≤32*h := by
    nlinarith only [mul_le_mul b9 e3 (Real.exp_nonneg _) (by linarith : 0≤9*h),h0]
  have r:=measure p M V hp vp (32*h) hL (by linarith only [hp8,h0]) bz
  have logL : Real.log (32*h)≤h := by
    exact Real.log_le_log (by linarith) (by nlinarith only [dom,mul_nonneg h0 (show 0≤h-1 by linarith)])
  have bnd : -24000000*h^2 ≤ -105500*(32*h)*(Real.log (max M V : ℕ)+Real.log (32*h)+1) := by
    have u:=mul_le_mul_of_nonneg_left (show Real.log (max M V : ℕ)+Real.log (32*h)+1≤6*h by linarith) h0
    nlinarith only [u,sq_nonneg h]
  exact (db.trans_lt diff).not_ge ((Real.exp_le_exp.mpr bnd).trans r)

end ThresholdGap

namespace ThresholdGap

/-- Rational endpoints for log of (1+x)/(1-x). The closed propositions
passed to this lemma involve rational arithmetic only. -/
theorem atanh_interval {x lo hi : ℚ} {n : ℕ} (hx : 0≤x) (x1 : x<1)
    (l : lo≤2*∑ i∈Finset.range n, x^(2*i+1)/(2*i+1:ℚ))
    (u : 2*((∑ i∈Finset.range n, x^(2*i+1)/(2*i+1:ℚ))+x^(2*n+1)/(1-x^2))≤hi) :
    (lo:ℝ) ≤ Real.log ((1+(x:ℝ))/(1-x)) ∧ Real.log ((1+(x:ℝ))/(1-x)) ≤ (hi:ℝ) := by
  have xr : 0≤(x:ℝ) := by exact_mod_cast hx
  have xlt : (x:ℝ)<1 := by exact_mod_cast x1
  have h1:=Real.sum_range_le_log_div xr xlt n
  have h2:=Real.log_div_le_sum_range_add xr xlt n
  have l' : (lo:ℝ)≤2*∑ i∈Finset.range n, (x:ℝ)^(2*i+1)/(2*i+1:ℝ) := by exact_mod_cast l
  have u' : 2*((∑ i∈Finset.range n, (x:ℝ)^(2*i+1)/(2*i+1:ℝ))+(x:ℝ)^(2*n+1)/(1-(x:ℝ)^2))≤(hi:ℝ) := by exact_mod_cast u
  constructor <;> linarith

theorem log_two_interval {lo hi : ℚ} {n : ℕ}
    (l : lo≤2*∑ i∈Finset.range n, (1/3:ℚ)^(2*i+1)/(2*i+1:ℚ))
    (u : 2*((∑ i∈Finset.range n, (1/3:ℚ)^(2*i+1)/(2*i+1:ℚ))+(1/3:ℚ)^(2*n+1)/(1-(1/3:ℚ)^2))≤hi) :
    (lo:ℝ)≤Real.log 2 ∧ Real.log 2≤(hi:ℝ) := by
  have h:=atanh_interval (x:=1/3) (n:=n) (by norm_num) (by norm_num) l u
  norm_num at h
  exact h

end ThresholdGap

namespace ThresholdGap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box200 :
    (((1113844574712631719546256151097547306333272293549090750737802:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (((1113844574712631719546256151097547306333272293549090750737803:ℚ)/2^200 : ℚ):ℝ) := by
  apply log_two_interval (n:=70) (lo:=(1113844574712631719546256151097547306333272293549090750737802:ℚ)/2^200) (hi:=(1113844574712631719546256151097547306333272293549090750737803:ℚ)/2^200)
  · decide +kernel
  · decide +kernel
end ThresholdGap

namespace ThresholdGap

theorem rational_mesh {L : ℝ} {c d Q V M : ℕ} (vp : 0<V) (vq : V≤Q) (qd : Q<d)
    (co : c.Coprime d) (good : 2*Q*|(d:ℝ)*L-c|≤1) :
    1 ≤ 2*d*|(V:ℝ)*L-M| := by
  have mismatch : V*c≠M*d := by
    intro eq
    have dv : d∣V*c := eq ▸ dvd_mul_left d M
    have vd := co.symm.dvd_of_dvd_mul_right dv
    exact (Nat.le_of_dvd vp vd).not_gt (vq.trans_lt qd)
  have lattice : 1≤|(V:ℝ)*c-M*d| := by
    rcases lt_or_gt_of_ne mismatch with lt|gt
    · have x : V*c+1≤M*d := lt
      have r : (V:ℝ)*c+1≤M*d := by exact_mod_cast x
      rw [abs_of_nonpos (by linarith)];linarith
    · have x : M*d+1≤V*c := gt
      have r : (M:ℝ)*d+1≤V*c := by exact_mod_cast x
      rw [abs_of_nonneg (by linarith)];linarith
  have tri:=abs_add_le ((d:ℝ)*((V:ℝ)*L-M)) (-((V:ℝ)*((d:ℝ)*L-c)))
  rw [show (d:ℝ)*(V*L-M) + -(V*(d*L-c)) = V*c-M*d by ring] at tri
  simp only [abs_mul,abs_neg,show |(d:ℝ)|=(d:ℝ) from abs_of_nonneg (Nat.cast_nonneg _),
    show |(V:ℝ)|=(V:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)] at tri
  have cmp := mul_le_mul_of_nonneg_right (show (V:ℝ)≤Q by exact_mod_cast vq) (abs_nonneg ((d:ℝ)*L-c))
  nlinarith only [lattice,tri,good,cmp]

theorem mesh_from_box {L : ℝ} {lo hi : ℚ} {c d Q : ℕ}
    (box : (lo:ℝ)≤L ∧ L≤(hi:ℝ))
    (below : -(1:ℚ) ≤ 2*Q*(d*lo-c)) (above : 2*(Q:ℚ)*(d*hi-c) ≤ 1) :
    2*(Q:ℝ)*|(d:ℝ)*L-c|≤1 := by
  have l : -(1:ℝ) ≤ 2*Q*(d*(lo:ℝ)-c) := by exact_mod_cast below
  have h : 2*(Q:ℝ)*(d*(hi:ℝ)-c) ≤ 1 := by exact_mod_cast above
  have x:=mul_le_mul_of_nonneg_left box.1 (by positivity : 0≤2*(Q:ℝ)*d)
  have y:=mul_le_mul_of_nonneg_left box.2 (by positivity : 0≤2*(Q:ℝ)*d)
  rw [←abs_of_nonneg (by positivity : 0≤2*(Q:ℝ)),←abs_mul,abs_le]
  constructor <;> nlinarith only [l,h,x,y]

theorem mesh_reduce {k M V c d Q N : ℕ} {L : ℝ}
    (vp : 0<V) (vq : V≤Q) (qd : Q<d) (co : c.Coprime d)
    (good : 2*Q*|(d:ℝ)*L-c|≤1)
    (small : (2:ℝ)^k * |(V:ℝ)*L-M| ≤ 48*(Q:ℝ)^2)
    (scale : 96*d*Q^2<2^N) : k<N := by
  have low:=rational_mesh (M:=M) vp vq qd co good
  have cmp : (2:ℝ)^k ≤ 96*d*(Q:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left low (show 0≤(2:ℝ)^k by positivity),
      mul_le_mul_of_nonneg_left small (show 0≤2*(d:ℝ) by positivity)]
  have nn : 2^k ≤ 96*d*Q^2 := by exact_mod_cast cmp
  by_contra! big
  exact (nn.trans_lt scale).not_ge (Nat.pow_le_pow_right (by decide) big)

end ThresholdGap

namespace ThresholdGap

theorem binary_ray_bound {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vb : V≤(k+1)^2)
    (cut : (2:ℝ)^k * |(V:ℝ)*Real.log 2-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 2))^2) :
    k<41 := by
  have step {N Q c d L : ℕ} (old : k<N) (sq : N^2=Q)
      (qd : Q<d) (co : c.Coprime d) (good : 2*Q*|(d:ℝ)*Real.log 2-c|≤1)
      (size : 96*d*Q^2<2^L) : k<L := by
    have vq : (k+1)^2≤Q := sq ▸ Nat.pow_le_pow_left (show k+1≤N by omega) _
    apply mesh_reduce (M:=M) vp (vb.trans vq) qd co good _ size
    have q0 : ((k:ℝ)+1)^2≤Q := by exact_mod_cast vq
    have t : ((k:ℝ)+1)^2*(1+Real.log 2) ≤ (Q:ℝ)*2 :=
      mul_le_mul q0 (by linarith [Real.log_two_lt_d9]) (by linarith [Real.log_two_gt_d9]) (by positivity)
    have zz := pow_le_pow_left₀ (show 0≤((k:ℝ)+1)^2*(1+Real.log 2) from mul_nonneg (sq_nonneg _) (by linarith [Real.log_two_gt_d9])) t 2
    nlinarith only [cut,zz]
  have k1 : k<225 := by
    apply step (N:=68719476736) (Q:=4722366482869645213696) (c:=8968859842602767906779) (d:=12939329617351182155195) k0 (by decide) (by decide) (by decide) _ (by decide)
    exact mesh_from_box box200 (by decide +kernel) (by decide +kernel)
  have k2 : k<57 := by
    apply step (N:=225) (Q:=50625) (c:=261740) (d:=377611) k1 (by decide) (by decide) (by decide) _ (by decide)
    exact mesh_from_box box200 (by decide +kernel) (by decide +kernel)
  have k3 : k<42 := by
    apply step (N:=57) (Q:=3249) (c:=2731) (d:=3940) k2 (by decide) (by decide) (by decide) _ (by decide)
    exact mesh_from_box box200 (by decide +kernel) (by decide +kernel)
  have k4 : k<40 := by
    apply step (N:=42) (Q:=1764) (c:=1588) (d:=2291) k3 (by decide) (by decide) (by decide) _ (by decide)
    exact mesh_from_box box200 (by decide +kernel) (by decide +kernel)
  omega

end ThresholdGap

namespace ThresholdGap

theorem tests_with_box {p q b k : ℕ} {S : ℝ} {R L H : ℕ} (rpos : 0<R)
    (boxL : (L:ℝ) ≤ (R:ℝ)*Real.log p) (boxU : (R:ℝ)*Real.log p≤H) (hp : 1<p) (hq : 0<q) (hb : 0<b)
    (hk : 2 ≤ k) (slope : S*Real.log p=Real.log q) (sk : S<(k:ℝ))
    (cen : 0<(2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))<S) :
    let B:=2*b+1
    let n:=p^k-q
    R*B*n < p^k*(k-1)*H ∧
      (2*B*(k-1)-k)*L*q < 2*R*B^2*n := by
  intro B n
  obtain ⟨qu,_,hi⟩ := integer_ray_window hp hq hb hk slope sk cen err
  have nn : (n:ℝ)=(p:ℝ)^k-q := by dsimp [n];rw [Nat.cast_sub qu.le,Nat.cast_pow]
  have br : (B:ℝ)=2*(b:ℝ)+1 := by dsimp [B];push_cast;rfl
  have k2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have km : 0 ≤ (k:ℝ)-1 := by linarith
  have bp : 0<(B:ℝ) := by rw [br]; positivity
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have pr := Real.log_pos (by exact_mod_cast hp : (1:ℝ)<p)
  have scalePos : 0<(R:ℝ) := by exact_mod_cast rpos
  have kg : k ≤ 2*B*(k-1) := by
    have bpos : 1 ≤ B := by dsimp [B];omega
    have g := Nat.mul_le_mul_right (k-1) (Nat.mul_le_mul_left 2 bpos)
    omega
  have kmr : (↑(k-1):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  constructor
  · have h : (R:ℝ)*B*n < (p:ℝ)^k*((k:ℝ)-1)*H := by
      rw [←br,←nn] at hi
      nlinarith only [mul_lt_mul_of_pos_left hi scalePos,
        mul_le_mul_of_nonneg_left boxU (mul_nonneg (show 0 ≤ (p:ℝ)^k by positivity) km)]
    exact_mod_cast (by simpa only [← kmr] using h : (R:ℝ)*B*n < (p:ℝ)^k*↑(k-1:ℕ)*H)
  · let G := Real.log ((p:ℝ)^k)-Real.log q
    have g1 : (q:ℝ)*G ≤ n := by
      have h:=Real.log_le_sub_one_of_pos (show 0<(p:ℝ)^k/q by positivity)
      rw [Real.log_div (by positivity) qr.ne'] at h
      have r:=mul_le_mul_of_nonneg_right h qr.le
      simp only [sub_mul,div_mul_cancel₀ _ qr.ne',one_mul] at r
      dsimp [G];rw [nn];linarith
    let E:ℝ:=(B:ℝ)*S-(2*(k:ℝ)*b+1)
    change 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))<S at err
    have e : 2*(B:ℝ)*E<(k:ℝ) := by dsimp [E];rw [br];exact err.trans sk
    have id : (B:ℝ)*G=((k:ℝ)-1-E)*Real.log p := by
      dsimp [G,E];rw [br,Real.log_pow]
      linear_combination (2*(b:ℝ)+1)*slope
    have coeff : 0 ≤ 2*(B:ℝ)*((k:ℝ)-1)-k := by
      have kcast : (k:ℝ) ≤ 2*B*(↑(k-1):ℝ) := by exact_mod_cast kg
      rwa [sub_nonneg,←kmr]
    have cut : (2*(B:ℝ)*((k:ℝ)-1)-k)*Real.log p < 2*(B:ℝ)^2*G := by
      nlinarith only [mul_lt_mul_of_pos_right e pr,congrArg (fun z:ℝ => (2*(B:ℝ))*z) id]
    have r : (2*(B:ℝ)*((k:ℝ)-1)-k)*L*q < 2*R*(B:ℝ)^2*n := by
      have x := mul_le_mul_of_nonneg_left boxL coeff
      have t := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right cut qr) scalePos
      nlinarith only [t,mul_le_mul_of_nonneg_right x qr.le,
        mul_le_mul_of_nonneg_left g1 (show 0 ≤ 2*(R:ℝ)*(B:ℝ)^2 by positivity)]
    have cast : (↑(2*B*(k-1)-k):ℝ)=2*(B:ℝ)*((k:ℝ)-1)-k := by
      rw [Nat.cast_sub kg];push_cast;rw [kmr]
    exact_mod_cast (by rwa [←cast] at r : (↑(2*B*(k-1)-k):ℝ)*L*q<2*R*(B:ℝ)^2*n)

end ThresholdGap

namespace ThresholdGap
section
variable {rows : ℕ → Bool}
variable (form : rows = fun (k : ℕ) =>
  let U := 2^k
  let R := 10^9
  let T := 48*R*(k+1)^4
  [1,k].all fun x =>
    let V := x*(k-1)
    (List.range' 1 ((k+1)^2)).all fun z =>
      if U*V*693147180 ≤ U*2*z*R+T ∧ U*2*z*R ≤ U*V*693147181+T then
        (List.range' 1 z).all fun n =>
          if n∣z then
            let j:=z/n
            let q:=U-n
            [0,1].all fun s =>
              let b:=(j*q-s)/x
              let B:=2*b+1
              !(q%2=1 && j*q=x*b+s && 33≤b && R*B*n < U*(k-1)*693147181 &&
                (2*B*(k-1)-k)*693147180*q < 2*R*B^2*n) ||
                (k==9 && b==54 && q==487)
          else true
      else true)
include form
set_option maxRecDepth 8192 in
private theorem bin4 : rows 4 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin5 : rows 5 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin6 : rows 6 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin7 : rows 7 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin8 : rows 8 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin9 : rows 9 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin10 : rows 10 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin11 : rows 11 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin12 : rows 12 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin13 : rows 13 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin14 : rows 14 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin15 : rows 15 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin16 : rows 16 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin17 : rows 17 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin18 : rows 18 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin19 : rows 19 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin20 : rows 20 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin21 : rows 21 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin22 : rows 22 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin23 : rows 23 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin24 : rows 24 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin25 : rows 25 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin26 : rows 26 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin27 : rows 27 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin28 : rows 28 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin29 : rows 29 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin30 : rows 30 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin31 : rows 31 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin32 : rows 32 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin33 : rows 33 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin34 : rows 34 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin35 : rows 35 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin36 : rows 36 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin37 : rows 37 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin38 : rows 38 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin39 : rows 39 = true := by rw [form]; decide +kernel
set_option maxRecDepth 8192 in
private theorem bin40 : rows 40 = true := by rw [form]; decide +kernel
theorem all_bin {k : ℕ} (hs : 4≤k) (hl : k≤40) : rows k = true := by
  interval_cases k
  · exact bin4 form
  · exact bin5 form
  · exact bin6 form
  · exact bin7 form
  · exact bin8 form
  · exact bin9 form
  · exact bin10 form
  · exact bin11 form
  · exact bin12 form
  · exact bin13 form
  · exact bin14 form
  · exact bin15 form
  · exact bin16 form
  · exact bin17 form
  · exact bin18 form
  · exact bin19 form
  · exact bin20 form
  · exact bin21 form
  · exact bin22 form
  · exact bin23 form
  · exact bin24 form
  · exact bin25 form
  · exact bin26 form
  · exact bin27 form
  · exact bin28 form
  · exact bin29 form
  · exact bin30 form
  · exact bin31 form
  · exact bin32 form
  · exact bin33 form
  · exact bin34 form
  · exact bin35 form
  · exact bin36 form
  · exact bin37 form
  · exact bin38 form
  · exact bin39 form
  · exact bin40 form
end


end ThresholdGap

namespace ThresholdGap
theorem two_box_values :
    (693147180:ℝ)≤10^9*Real.log 2 ∧ (10:ℝ)^9*Real.log 2≤693147181 := by
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem binary_natural_approx {k V z : ℕ}
    (cut : (2:ℝ)^k * |(V:ℝ)*Real.log 2-2*z| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 2))^2) :
    2^k*V*693147180 ≤ 2^k*2*z*10^9+48*10^9*(k+1)^4 ∧
    2^k*2*z*10^9 ≤ 2^k*V*693147181+48*10^9*(k+1)^4 := by
  have wr : ((k:ℝ)+1)^2*(1+Real.log 2) ≤ 2*((k:ℝ)+1)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2≤1) (sq_nonneg ((k:ℝ)+1))]
  have h := pow_le_pow_left₀ (mul_nonneg (sq_nonneg ((k:ℝ)+1)) (by linarith [Real.log_two_gt_d9])) wr 2
  have small : (2:ℝ)^k * |(V:ℝ)*Real.log 2-2*z| ≤ 48*((k:ℝ)+1)^4 := by nlinarith only [cut,h]
  have uw : 0≤(2:ℝ)^k := by positivity
  have volk : 0≤(2:ℝ)^k*V := by positivity
  have bb := two_box_values
  have upper := le_abs_self ((V:ℝ)*Real.log 2-2*z)
  have lower := neg_le_abs ((V:ℝ)*Real.log 2-2*z)
  constructor
  · have r : (2:ℝ)^k*V*693147180 ≤ (2:ℝ)^k*2*z*10^9+48*10^9*((k:ℝ)+1)^4 := by
      nlinarith only [mul_le_mul_of_nonneg_left bb.1 volk,
        mul_le_mul_of_nonneg_left upper uw,small]
    exact_mod_cast r
  · have r : (2:ℝ)^k*2*z*10^9 ≤ (2:ℝ)^k*V*693147181+48*10^9*((k:ℝ)+1)^4 := by
      nlinarith only [mul_le_mul_of_nonneg_left bb.2 volk,
        mul_le_mul_of_nonneg_left lower uw,small]
    exact_mod_cast r

theorem binary_finish {k q b x s n j : ℕ}
    (kk : 4≤k) (ks : k≤40) (hq : q.Prime) (pq : 2<q) (bb : 33≤b)
    (xx : x=1 ∨ x=k) (os : s≤1) (jq : j*q=x*b+s)
    (qn : q=2^k-n) (np : 0<n) (jp : 0<j) (sz : j*n≤(k+1)^2)
    (l : 10^9*(2*b+1)*n < 2^k*(k-1)*693147181)
    (u : (2*(2*b+1)*(k-1)-k)*693147180*q < 2*10^9*(2*b+1)^2*n)
    (cut : (2:ℝ)^k * |((x*(k-1):ℕ):ℝ)*Real.log 2-2*(j*n:ℕ)| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 2))^2) :
    q=487 ∧ b=54 ∧ k=9 := by
  let rows : ℕ → Bool := fun (k : ℕ) =>
    let U := 2^k
    let R := 10^9
    let T := 48*R*(k+1)^4
    [1,k].all fun x =>
      let V := x*(k-1)
      (List.range' 1 ((k+1)^2)).all fun z =>
        if U*V*693147180 ≤ U*2*z*R+T ∧ U*2*z*R ≤ U*V*693147181+T then
          (List.range' 1 z).all fun n =>
            if n∣z then
              let j:=z/n
              let q:=U-n
              [0,1].all fun s =>
                let b:=(j*q-s)/x
                let B:=2*b+1
                !(q%2=1 && j*q=x*b+s && 33≤b && R*B*n < U*(k-1)*693147181 &&
                  (2*B*(k-1)-k)*693147180*q < 2*R*B^2*n) ||
                  (k==9 && b==54 && q==487)
            else true
        else true
  have row := all_bin (rows:=rows) rfl kk ks
  dsimp only [rows] at row
  have xm : x∈[1,k] := by simpa using xx
  have zm : j*n∈List.range' 1 ((k+1)^2) := by
    have pos:=Nat.mul_pos jp np
    simp only [List.mem_range'_1];omega
  have mz := List.all_eq_true.mp (List.all_eq_true.mp row x xm) (j*n) zm
  have bounds := binary_natural_approx cut
  simp only [if_pos bounds] at mz
  have nm : n∈List.range' 1 (j*n) := by
    have t:=Nat.mul_le_mul_right n jp
    simp only [List.mem_range'_1];omega
  have mm := List.all_eq_true.mp mz n nm
  simp only [if_pos (dvd_mul_left n j),Nat.mul_div_cancel _ np,←qn] at mm
  have sm : s∈[0,1] := by simp;omega
  have ms := List.all_eq_true.mp mm s sm
  have xp : 0<x := by omega
  have eqb : (j*q-s)/x=b := by rw [jq,Nat.add_sub_cancel,Nat.mul_comm x b,Nat.mul_div_cancel _ xp]
  have odd := (Nat.Prime.eq_two_or_odd hq).resolve_left (by omega)
  rw [eqb] at ms
  norm_num at l u
  simpa [odd,jq,bb,l,u,and_comm,and_assoc,and_left_comm] using ms

end ThresholdGap

namespace ThresholdGap

private theorem cubic_exp {k : ℕ} (hk : 2≤k) : k^3 ≤ 4*2^k := by
  by_cases tiny : k≤5
  · interval_cases k <;> decide
  have k6 : 6≤k := by omega
  induction k,k6 using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have cmp : 6*(n+1) ≤ 7*n := by omega
    have c:=Nat.pow_le_pow_left cmp 3
    rw [mul_pow,mul_pow] at c
    have z : (n+1)^3 ≤ 2*n^3 := by norm_num at c;omega
    rw [pow_succ 2];omega

/-- No centered integral slope is possible if q is at most the larger
valuation plus one. This includes bases that divide none of the endpoints. -/
theorem no_centered_integer {p q a b : ℕ} {S : ℝ} (pp : 2≤p) (qp : 0<q)
    (hb : 0<b) (ba : b<a) (qa : q≤a+1)
    (sl : S*Real.log p=Real.log q)
    (cen : 0<(2*(b:ℝ)+1)*S-(2*(a:ℝ)+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(a:ℝ)+1))<S) :
    ¬(2*b+1)∣(2*a+1) := by
  rintro ⟨k,h⟩
  let B:ℝ:=2*b+1
  have k2 : 2≤k := by
    by_contra! small
    have le:=Nat.mul_le_mul_left (2*b+1) (show k≤1 by omega)
    omega
  have kr : (2:ℝ)≤k := by exact_mod_cast k2
  have br : 3≤B := by
    have hb1 : (1:ℝ)≤b := by exact_mod_cast hb
    dsimp [B];linarith
  have eq : 2*(a:ℝ)+1=B*k := by dsimp [B];exact_mod_cast h
  rw [eq] at cen err
  change 0<B*S-B*k at cen
  change 2*B*(B*S-B*k)<S at err
  have bp : 0<B := by linarith
  have pos : (k:ℝ)<S := by
    apply (mul_lt_mul_iff_right₀ bp).mp
    linarith
  have gap := sub_pos.mpr pos
  have B2 : 9≤B^2 := by nlinarith only [br,mul_nonneg (by linarith : 0≤B-3) (by linarith : 0≤B+3)]
  have Sup : 8*S≤9*k := by nlinarith only [err,mul_le_mul_of_nonneg_right B2 gap.le,gap]
  have pz : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have qz : (0:ℝ)<q := by exact_mod_cast qp
  have lp:=Real.log_pos (show (1:ℝ)<p by exact_mod_cast pp)
  have cp : Real.log p≤(p:ℝ)/2 := by
    have z:=Real.log_le_sub_one_of_pos (show 0<(p:ℝ)/2 by positivity)
    rw [Real.log_div pz.ne' (by norm_num)] at z
    linarith [Real.log_two_lt_d9]
  have lg : Real.log q-Real.log ((p:ℝ)^k)=(S-k)*Real.log p := by rw [Real.log_pow];linarith
  have lt : (p:ℝ)^k<q := (Real.log_lt_log_iff (by positivity) qz).mp (by linarith only [lg,mul_pos gap lp])
  have one : (p:ℝ)^k+1≤q := by
    have z : p^k<q := by exact_mod_cast lt
    exact_mod_cast (Nat.succ_le_of_lt z)
  have z:=Real.log_le_sub_one_of_pos (show 0<(p:ℝ)^k/q by positivity)
  rw [Real.log_div (by positivity) qz.ne'] at z
  have r:=mul_le_mul_of_nonneg_right z qz.le
  simp only [sub_mul,div_mul_cancel₀ _ qz.ne',one_mul] at r
  have n1 : 1 ≤ (q:ℝ)*(S-k)*Real.log p := by
    nlinarith only [r,one,congrArg (fun t:ℝ => (q:ℝ)*t) lg]
  have bd : 2*B^2 < (q:ℝ)*S*Real.log p := by
    nlinarith only [mul_le_mul_of_nonneg_left n1 (by positivity : 0≤2*B^2),
      mul_lt_mul_of_pos_right err (mul_pos qz lp)]
  have qa' : (q:ℝ)≤a+1 := by exact_mod_cast qa
  have qk : 3*(q:ℝ)≤2*k*B := by nlinarith only [qa',eq,kr,br,mul_le_mul kr br (by norm_num : (0:ℝ)≤3) (by positivity : 0≤(k:ℝ))]
  have bsmall : 8*B < 3*(k:ℝ)^2*Real.log p := by
    apply (mul_lt_mul_iff_right₀ bp).mp
    have sp : 0<S := by linarith
    have v:=mul_le_mul qk Sup (by positivity : 0≤8*S) (by positivity : 0≤2*(k:ℝ)*B)
    nlinarith only [bd,mul_le_mul_of_nonneg_right v lp.le]
  have kl : 4*(p:ℝ)^k < (k:ℝ)^3*Real.log p := by
    nlinarith only [lt,qk,mul_lt_mul_of_pos_left bsmall (show 0<(k:ℝ) by linarith)]
  have pw : (k:ℝ)^3*(p:ℝ) ≤ 8*(p:ℝ)^k := by
    have z:=cubic_exp k2
    have ks : k-1+1=k := by omega
    have hpow : 2^k=2^(k-1)*2 := by rw [←pow_succ,ks]
    have t : k^3≤8*p^(k-1) := by
      have pk:=Nat.pow_le_pow_left pp (k-1)
      omega
    have u := Nat.mul_le_mul_right p t
    rw [Nat.mul_assoc,←pow_succ,ks] at u
    exact_mod_cast u
  nlinarith only [kl,pw,mul_le_mul_of_nonneg_left cp (show 0≤(k:ℝ)^3 by positivity)]

end ThresholdGap

namespace ThresholdGap

/-- The integer k need not divide the larger level. If a=kb+h with
8(h+1)≤k, the displacement h costs at most a factor of two in the lower
bound for the distance from q to the power p^k. -/
theorem offset_window {p q b k h : ℕ} {S : ℝ} (hp : 1<p) (hq : 0<q) (hb : 0<b)
    (hh : 8*(h+1)≤k) (slope : S*Real.log p=Real.log q)
    (cen : 0<(2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))<S) :
    q<p^k ∧ (q:ℝ)*((k:ℝ)-1)*Real.log p<4*(2*(b:ℝ)+1)*((p:ℝ)^k-q) ∧
      (2*(b:ℝ)+1)*((p:ℝ)^k-q)<(p:ℝ)^k*((k:ℝ)-1)*Real.log p ∧ S<k := by
  let B:ℝ:=2*b+1
  let E:ℝ:=B*S-(2*((k:ℝ)*b+h)+1)
  change 0<E at cen
  change 2*B*E<S at err
  have B3 : 3≤B := by
    have h1 : (1:ℝ)≤b := by exact_mod_cast hb
    dsimp [B];linarith
  have kh : 8*((h:ℝ)+1)≤k := by exact_mod_cast hh
  have h0 : 0≤(h:ℝ) := by positivity
  have id : B*((k:ℝ)-S)=(k:ℝ)-2*h-1-E := by dsimp [B,E];ring
  have sk : S<(k:ℝ) := by
    by_contra! ge
    have non := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤B) (sub_nonpos.mpr ge)
    have hi : (k:ℝ) ≤ S := ge
    have shr : S-(k:ℝ) ≤ B*(S-k) := by nlinarith only [mul_nonneg (show 0≤B-1 by linarith) (sub_nonneg.mpr ge)]
    nlinarith only [id,non,shr,kh,h0,err,mul_le_mul_of_nonneg_right B3 cen.le]
  have low : (k:ℝ)-1 < 4*B*((k:ℝ)-S) := by
    nlinarith only [id,kh,h0,sk,err,mul_le_mul_of_nonneg_right B3 cen.le]
  have high : B*((k:ℝ)-S)<(k:ℝ)-1 := by linarith only [id,h0,cen]
  have lp := Real.log_pos (by exact_mod_cast hp : (1:ℝ)<p)
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have pu : 0<(p:ℝ)^k := by positivity
  have gap : ((k:ℝ)-S)*Real.log p=Real.log ((p:ℝ)^k)-Real.log q := by rw [Real.log_pow];linarith only [slope]
  have pos:=mul_pos (sub_pos.mpr sk) lp
  rw [gap] at pos
  have qt := (Real.log_lt_log_iff qr pu).mp (sub_pos.mp pos)
  have z:=Real.log_le_sub_one_of_pos (div_pos pu qr)
  rw [Real.log_div pu.ne' qr.ne'] at z
  have zz:=mul_le_mul_of_nonneg_right z qr.le
  simp only [sub_mul,div_mul_cancel₀ _ qr.ne',one_mul] at zz
  rw [←sub_mul,←gap] at zz
  have u:=Real.log_le_sub_one_of_pos (div_pos qr pu)
  rw [Real.log_div qr.ne' pu.ne'] at u
  have uu:=mul_le_mul_of_nonneg_right u pu.le
  simp only [sub_mul,div_mul_cancel₀ _ pu.ne',one_mul] at uu
  have gg : Real.log q-Real.log ((p:ℝ)^k) = -(((k:ℝ)-S)*Real.log p) := by linarith only [gap]
  rw [←sub_mul,gg] at uu
  refine ⟨by exact_mod_cast qt,?_,?_,sk⟩
  · change _<4*B*_
    nlinarith only [mul_lt_mul_of_pos_right low (mul_pos qr lp),mul_le_mul_of_nonneg_left zz (by linarith : 0≤4*B)]
  · change B*_ < _
    nlinarith only [mul_lt_mul_of_pos_right high (mul_pos pu lp),mul_le_mul_of_nonneg_left uu (by linarith : 0≤B)]

theorem offset_close {p q b k s j x : ℕ} (hp : 1<p) (hq : 0<q) (hb : 0<b)
    (hk : 2≤k) (xp : 0<x) (xk : x≤k) (sb : s≤b) (cross : j*q=x*b+s)
    (qu : q<p^k) (near : p^k≤2*q)
    (lo : (q:ℝ)*((k:ℝ)-1)*Real.log p<4*(2*(b:ℝ)+1)*((p:ℝ)^k-q))
    (hi : (2*(b:ℝ)+1)*((p:ℝ)^k-q)<(p:ℝ)^k*((k:ℝ)-1)*Real.log p) :
    (x:ℝ)*((k:ℝ)-1)*Real.log p < 12*j*(↑(p^k-q):ℝ) ∧
    (j:ℝ)*(↑(p^k-q):ℝ) < ((k:ℝ)+1)*((k:ℝ)-1)*Real.log p := by
  have br : (1:ℝ)≤b := by exact_mod_cast hb
  have bp : 0<(b:ℝ) := by linarith
  have pr := Real.log_pos (by exact_mod_cast hp : (1:ℝ)<p)
  have cu : (j:ℝ)*q ≤ ((k:ℝ)+1)*b := by
    have cr : (j:ℝ)*q=x*b+s := by exact_mod_cast cross
    nlinarith only [cr,mul_le_mul_of_nonneg_right (by exact_mod_cast xk : (x:ℝ)≤k) bp.le,(by exact_mod_cast sb : (s:ℝ)≤b)]
  have cb : (x:ℝ)*b≤j*q := by
    exact_mod_cast (show x*b≤j*q by rw [cross];omega)
  have jp : 0<(j:ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_right (show 0<j*q by rw [cross];positivity)
  have n0 : 0<(p:ℝ)^k-q := sub_pos.mpr (by exact_mod_cast qu)
  have k0 : 0≤((k:ℝ)-1)*Real.log p := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1≤k))) pr.le
  rw [Nat.cast_sub qu.le,Nat.cast_pow]
  constructor
  · apply (mul_lt_mul_iff_right₀ bp).mp
    have t:=mul_lt_mul_of_pos_left lo jp
    have e : 4*(2*(b:ℝ)+1)≤12*b := by linarith
    nlinarith only [t,mul_le_mul_of_nonneg_right cb k0,mul_le_mul_of_nonneg_right e (mul_nonneg jp.le n0.le)]
  · have dsmall : (b:ℝ)*((p:ℝ)^k-q)<q*((k:ℝ)-1)*Real.log p := by
      nlinarith only [hi,mul_le_mul_of_nonneg_right (by exact_mod_cast near : (p:ℝ)^k≤2*q) k0,n0]
    apply (mul_lt_mul_iff_right₀ bp).mp
    nlinarith only [mul_lt_mul_of_pos_left dsmall jp,mul_le_mul_of_nonneg_right cu k0]

end ThresholdGap

namespace ThresholdGap

theorem offset_approx {p q b k x s j h : ℕ} {S : ℝ} (hp : 1<p) (hq : 0<q) (hb : 0<b)
    (hk : 2 ≤ k) (xp : 0<x) (xk : x ≤ k) (sb : s≤b) (so : s≤k) (hh : 8*(h+1)≤k) (jq : j*q=x*b+s)
    (slope : S*Real.log p=Real.log q)
    (center : 0<(2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))<S)
    (near : p^k ≤ 2*q) :
    let n:=p^k-q
    let M:=2*j*n
    let V:=x*(k-(2*h+1))
    let W:ℝ:=((k:ℝ)+1)^2*(1+Real.log p)
    0 < V ∧ (M:ℝ) ≤ 2*W ∧ V ≤ (k+1)^2 ∧
      q*|((V:ℝ)*Real.log p)-M| ≤ 6*W^2 := by
  intro n M V W
  obtain ⟨qu,lo,hi,sk⟩ := offset_window hp hq hb hh slope center err
  obtain ⟨_,jn⟩ := offset_close hp hq hb hk xp xk sb jq qu near (by simpa using lo) (by simpa using hi)
  change (j:ℝ)*n<((k:ℝ)+1)*((k:ℝ)-1)*Real.log p at jn
  let B:ℝ:=2*b+1
  let E:ℝ:=B*S-(2*((k:ℝ)*b+h)+1)
  let G:ℝ:=Real.log ((p:ℝ)^k)-Real.log q
  have nn : (n:ℝ)=(p:ℝ)^k-q := by dsimp [n];rw [Nat.cast_sub qu.le,Nat.cast_pow]
  have xr : 0<(x:ℝ) := by exact_mod_cast xp
  have kr : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have pr := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have cross : (j:ℝ)*q=x*b+s := by exact_mod_cast jq
  have nonS : (s:ℝ) ≤ k := by exact_mod_cast so
  have jp : 1 ≤ j := Nat.pos_of_mul_pos_right (show 0<j*q by rw [jq];positivity)
  have jreal : (1:ℝ) ≤ j := by exact_mod_cast jp
  have xle : (x:ℝ) ≤ k := by exact_mod_cast xk
  have bp : 0<B := by dsimp [B];positivity
  have posE : 0<E := center
  have ecut : 2*B*E<S := err
  have eprod : q*E ≤ (k:ℝ)^2 := by
    have qb : (q:ℝ) ≤ k*B := by
      have lb : q ≤ j*q := by simpa using Nat.mul_le_mul_right q jp
      have ur : (q:ℝ) ≤ j*q := by exact_mod_cast lb
      dsimp [B]
      nlinarith only [ur,cross,nonS,mul_le_mul_of_nonneg_right xle (show 0 ≤ (b:ℝ) by positivity),
        mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0 ≤ (b:ℝ) by positivity), kr]
    have bek : B*E<(k:ℝ) := by nlinarith only [ecut,sk,mul_pos bp posE]
    nlinarith only [mul_le_mul_of_nonneg_right qb posE.le,mul_le_mul_of_nonneg_left bek.le (show 0 ≤ (k:ℝ) by positivity)]
  have excess := log_excess qr (show (q:ℝ) ≤ (p:ℝ)^k by exact_mod_cast qu.le)
  change 0 ≤ _-q*G ∧ (q:ℝ)*(_-q*G)≤_ at excess
  rw [←nn] at excess
  have nonG : 0 ≤ G := sub_nonneg.mpr (Real.log_le_log qr (by exact_mod_cast qu.le))
  have BGeq : B*G=((k:ℝ)-(2*h+1)-E)*Real.log p := by
    dsimp [G,E,B]
    rw [Real.log_pow]
    linear_combination (2*(b:ℝ)+1)*slope
  have identity : (x:ℝ)*((k:ℝ)-(2*h+1))*Real.log p-2*j*n =
      x*E*Real.log p+((x:ℝ)-2*s)*G-2*j*((n:ℝ)-q*G) := by
    have bm : (x:ℝ)*B=2*j*q+x-2*s := by dsimp [B];linarith only [cross]
    linear_combination (x:ℝ)*(-BGeq)+G*bm
  have npos : 0 ≤ (n:ℝ) := by positivity
  have cut : (j:ℝ)*n ≤ W := by dsimp [W];nlinarith only [jn,pr,sq_nonneg ((k:ℝ)+1)]
  have nb : (n:ℝ) ≤ W := (by nlinarith only [mul_le_mul_of_nonneg_right jreal npos] : (n:ℝ) ≤ j*n).trans cut
  have wk : ((k:ℝ)+1)^2 ≤ W := by
    dsimp [W];nlinarith only [mul_nonneg (sq_nonneg ((k:ℝ)+1)) pr.le]
  have Wp : 0 ≤ W := npos.trans nb
  have sk2 : 2*(k:ℝ) ≤ W := by nlinarith only [wk,kr,sq_nonneg ((k:ℝ)-1)]
  have qg : (q:ℝ)*G ≤ n := by linarith only [excess.1]
  have eBig : (q:ℝ)*x*E*Real.log p ≤ W^2 := by
    have kW : (x:ℝ)*Real.log p ≤ W := by
      dsimp [W]
      nlinarith only [mul_le_mul_of_nonneg_right xle pr.le,
        mul_nonneg (sq_nonneg (k:ℝ)) pr.le,pr,sq_nonneg ((k:ℝ)+1),mul_nonneg (show 0 ≤ (k:ℝ) by positivity) pr.le]
    have k2W : (k:ℝ)^2 ≤ W := by nlinarith only [wk,kr]
    nlinarith only [mul_le_mul (eprod.trans k2W) kW (mul_nonneg xr.le pr.le) Wp]
  have gBig : (2*(k:ℝ))*((q:ℝ)*G) ≤ W^2 := by
    simpa [pow_two] using mul_le_mul sk2 (qg.trans nb) (mul_nonneg qr.le nonG) Wp
  have tBig : (j:ℝ)*((q:ℝ)*(n-q*G)) ≤ W^2 := by
    have h1 := mul_le_mul_of_nonneg_left excess.2 (show 0 ≤ (j:ℝ) by positivity)
    nlinarith only [h1,mul_le_mul cut nb npos Wp]
  have vr : (V:ℝ)=x*((k:ℝ)-(2*h+1)) := by
    dsimp [V];rw [Nat.cast_mul,Nat.cast_sub (by omega : 2*h+1≤k)];push_cast;rfl
  have mr : (M:ℝ)=2*j*(n:ℝ) := by dsimp [M];push_cast;rfl
  refine ⟨Nat.mul_pos xp (by omega),by rw [mr];linarith only [cut],?_,?_⟩
  · exact (Nat.mul_le_mul (xk.trans (Nat.le_succ _)) (by omega : k-(2*h+1) ≤ k+1)).trans_eq (pow_two _).symm
  rw [vr,mr,identity,←abs_of_pos qr,←abs_mul]
  simp only [abs_of_pos qr]
  apply abs_le.mpr
  have lowG : -(2*(k:ℝ)) ≤ x-2*s := by linarith
  have hiG : (x:ℝ)-2*s ≤ 2*k := by linarith [show 0 ≤ (s:ℝ) by positivity]
  have ep : 0 ≤ (q:ℝ)*x*E*Real.log p := by positivity
  have tp : 0 ≤ (j:ℝ)*((q:ℝ)*(n-q*G)) := by positivity [excess.1]
  have qgp := mul_nonneg qr.le nonG
  constructor <;> nlinarith only [eBig,gBig,tBig,ep,tp,
    mul_le_mul_of_nonneg_right lowG qgp,mul_le_mul_of_nonneg_right hiG qgp,sq_nonneg W]


end ThresholdGap

namespace ThresholdGap

private theorem square_vs_pow {t : ℕ} (ht : 12≤t) : (2*t+1)^2≤2^(t-1) := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-1=(n-1)+1 by omega,pow_succ 2 (n-1)]
    nlinarith only [ih,hn,Nat.mul_le_mul_left n hn]

theorem offset_near {p q b k h : ℕ} (hp : 2≤p) (hb : 0<b) (hk : 24≤k)
    (qe : q≤(k+1)*b) (up : p^(2*(k*b+h)+1)<q^(2*b+1))
    (hi : (2*(b:ℝ)+1)*((p:ℝ)^k-q)<(p:ℝ)^k*((k:ℝ)-1)*Real.log p) : p^k≤2*q := by
  by_contra! far
  have ur : 2*(q:ℝ)<(p:ℝ)^k := by exact_mod_cast far
  have pos : 0<(p:ℝ)^k := by positivity
  have br : 0<(b:ℝ) := by exact_mod_cast hb
  have small : (b:ℝ)<((k:ℝ)-1)*Real.log p := by
    apply lt_of_mul_lt_mul_left (a:=(p:ℝ)^k) _ pos.le
    nlinarith only [hi,mul_pos br (sub_pos.mpr ur),sub_pos.mpr (show (q:ℝ)<(p:ℝ)^k by linarith only [ur,show (0:ℝ)≤q by positivity])]
  have lp : Real.log p ≤ (p:ℝ) := by linarith [Real.log_le_sub_one_of_pos (show 0<(p:ℝ) by exact_mod_cast (by omega : 0<p))]
  have kr : (1:ℝ)≤k := by exact_mod_cast (by omega : 1≤k)
  have bs : b≤k*p := by
    exact_mod_cast (show (b:ℝ)≤k*p by nlinarith only [small,mul_le_mul_of_nonneg_left lp (sub_nonneg.mpr kr),show 0≤(p:ℝ) by positivity])
  have qs : q ≤ (k+1)*k*p := by simpa [Nat.mul_assoc] using qe.trans (Nat.mul_le_mul_left (k+1) bs)
  let t:=(k+1)/2
  have t12 : 12≤t := by dsimp [t];omega
  have big:=square_vs_pow t12
  have cut : t*(2*b+1)≤2*(k*b+h)+1 := by
    have tk : 2*t ≤ k+1 := by dsimp [t];omega
    have diff : t≤k-1 := by dsimp [t];omega
    have b1 : 1≤b := hb
    have z:=Nat.mul_le_mul (show t≤k-1 by omega) b1
    have km : k-1+1=k := by omega
    nlinarith only [Nat.mul_le_mul_right b tk,z,congrArg (·*b) km,Nat.zero_le h]
  have lower : p^t<q := by
    by_contra! rev
    have z:=Nat.pow_le_pow_left rev (2*b+1)
    rw [←pow_mul] at z
    exact up.not_ge (z.trans (Nat.pow_le_pow_right (by omega) cut))
  have kp : (k+1)*k≤p^(t-1) := calc
    (k+1)*k ≤ (2*t+1)^2 := by
      have c : k+1≤2*t+1 := by dsimp [t];omega
      simpa [pow_two] using Nat.mul_le_mul c (show k≤2*t+1 by omega)
    _ ≤ 2^(t-1) := big
    _ ≤ _ := Nat.pow_le_pow_left hp _
  have ww:=Nat.mul_le_mul_right p kp
  rw [←pow_succ,show t-1+1=t by omega] at ww
  omega

theorem offset_base {p q b k h x y s t j : ℕ} (hp : 1<p) (hq : 0<q) (hb : 0<b)
    (hh : 8*(h+1)≤k) (xp : 0<x) (xk : x≤k) (yp : 0<y) (yk : y≤k)
    (sb : s≤b) (sh : s≤h+1) (tt : t≤h+1) (jq : j*q=x*b+s) (pm : p∣y*b+t)
    (qu : q<p^k) (near : p^k≤2*q)
    (lo : (q:ℝ)*((k:ℝ)-1)*Real.log p<4*(2*(b:ℝ)+1)*((p:ℝ)^k-q))
    (hi : (2*(b:ℝ)+1)*((p:ℝ)^k-q)<(p:ℝ)^k*((k:ℝ)-1)*Real.log p) :
    p≤4096+32*((k+1)^3+1)^2 := by
  let n:=p^k-q
  let D:ℕ:=(k+1)^3
  have k2 : 2≤k := by omega
  have kl : 2≤(k:ℝ) := by exact_mod_cast k2
  have lp:=Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  obtain ⟨a,z⟩ := offset_close hp hq hb k2 xp xk sb jq qu near lo hi
  change (x:ℝ)*((k:ℝ)-1)*Real.log p<12*j*n at a
  change (j:ℝ)*n<((k:ℝ)+1)*((k:ℝ)-1)*Real.log p at z
  have dv:=residue (by omega : 0<k) qu.le jq pm
  change (p:ℤ)∣(y:ℤ)*j*n+y*s-x*t at dv
  by_cases zero : (y:ℤ)*j*n+y*s-x*t=0
  · have e : y*j*n+y*s=x*t := by exact_mod_cast (sub_eq_zero.mp zero)
    have zn : j*n ≤ x*(h+1) := calc
      j*n ≤ y*(j*n) := by simpa using Nat.mul_le_mul_right (j*n) (show 1≤y by omega)
      _ ≤ x*t := by nlinarith only [e,Nat.zero_le (y*s)]
      _ ≤ _ := Nat.mul_le_mul_left x tt
    have zz : (j:ℝ)*n≤x*((h:ℝ)+1) := by exact_mod_cast zn
    have kH : 12*((h:ℝ)+1)≤2*((k:ℝ)-1) := by
      have kh : 8*((h:ℝ)+1)≤k := by exact_mod_cast hh
      linarith [show 0≤(h:ℝ) by positivity]
    have pos : 0<(x:ℝ)*((k:ℝ)-1) := by
      have xx : 0<(x:ℝ) := by exact_mod_cast xp
      exact mul_pos xx (by linarith)
    have log2 : Real.log p < 2 := by
      apply (mul_lt_mul_iff_right₀ pos).mp
      nlinarith only [a,zz,mul_le_mul_of_nonneg_left kH (show 0≤(x:ℝ) by positivity)]
    by_contra! large
    have w : 16≤p := by omega
    have v:=Real.log_le_log (by norm_num : 0<(2:ℝ)^4) (by exact_mod_cast w : (2:ℝ)^4≤p)
    rw [Real.log_pow] at v
    norm_num at v;linarith [Real.log_two_gt_d9]
  · obtain ⟨c,e⟩:=dv
    have cn : c≠0 := fun v=>zero (by rw [e,v,mul_zero])
    have maxp : p≤k*(j*n)+k^2 := by
      have ys : y*s≤k^2 := by simpa [pow_two] using Nat.mul_le_mul yk (show s≤k by omega)
      have xt : x*t≤k^2 := by simpa [pow_two] using Nat.mul_le_mul xk (show t≤k by omega)
      have yn : y*j*n≤k*(j*n) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (j*n) yk
      by_cases cp : 0<c
      · have w:=Int.mul_le_mul_of_nonneg_left (show 1≤c by omega) (show 0≤(p:ℤ) by positivity)
        have v : (p:ℤ)≤y*j*n+y*s := by nlinarith only [w,e,show 0≤(x:ℤ)*t by positivity]
        have vv : p≤y*j*n+y*s := by exact_mod_cast v
        omega
      · have w:=Int.mul_le_mul_of_nonneg_left (show c≤ -1 by omega) (show 0≤(p:ℤ) by positivity)
        have v : (p:ℤ)≤x*t := by nlinarith only [w,e,show 0≤(y:ℤ)*j*n by positivity,show 0≤(y:ℤ)*s by positivity]
        have vv : p≤x*t := by exact_mod_cast v
        omega
    have ps : (p:ℝ)≤k*((j:ℝ)*n)+(k:ℝ)^2 := by exact_mod_cast maxp
    have ds : (D:ℝ)=((k:ℝ)+1)^3 := by simp [D]
    have d1 : (k:ℝ)^2 ≤ D := by rw [ds];nlinarith only [sq_nonneg (k:ℝ),kl,show 0≤(k:ℝ)^3 by positivity]
    have d2 : (k:ℝ)*((k:ℝ)+1)*(k-1) ≤ D := by rw [ds];nlinarith only [sq_nonneg (k:ℝ),kl]
    have w : (p:ℝ)≤D+1+2*D*Real.log p := by
      nlinarith only [ps,d1,mul_le_mul_of_nonneg_left z.le (show 0≤(k:ℝ) by positivity),
        mul_le_mul_of_nonneg_right d2 lp.le,mul_nonneg (show 0≤(D:ℝ) by positivity) lp.le]
    have t0:=strip_base_bound (d:=D) hp (by dsimp [D];positivity) (Or.inr w)
    dsimp [D] at t0
    omega

end ThresholdGap

namespace ThresholdGap

theorem offset_hit {p k b h : ℕ} (d : p∣k*b+h ∨ p∣k*b+h+1 ∨ p∣b ∨ p∣b+1) :
    ∃ x s : ℕ, (x=1 ∨ x=k) ∧ s≤h+1 ∧ p∣x*b+s := by
  rcases d with d|d|d|d
  · exact ⟨k,h,Or.inr rfl,by omega,d⟩
  · exact ⟨k,h+1,Or.inr rfl,by omega,by simpa [Nat.add_assoc] using d⟩
  · exact ⟨1,0,Or.inl rfl,by omega,by simpa using d⟩
  · exact ⟨1,1,Or.inl rfl,by omega,by simpa using d⟩

theorem quotient_cut
    (measure : ∀ p M V : ℕ, 2≤p → 0<V → ∀ L : ℝ, 1≤L → Real.log p≤L →
      |(M:ℝ)/V| * Real.exp 1≤L →
      Real.exp (-105500*L*(Real.log (max M V : ℕ)+Real.log L+1)) ≤ |Real.log p-(M:ℝ)/V|)
    {p q b k h : ℕ} {S : ℝ} (hp : 2≤p) (hq : 0<q) (rsmall : h<b)
    (ps : p∣k*b+h ∨ p∣k*b+h+1 ∨ p∣b ∨ p∣b+1)
    (qs : q∣k*b+h ∨ q∣k*b+h+1 ∨ q∣b ∨ q∣b+1)
    (qa : q≤k*b+h+1) (up : p^(2*(k*b+h)+1)<q^(2*b+1))
    (slope : S*Real.log p=Real.log q)
    (cen : 0<(2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))<S) :
    k<2^36 ∨ k<8*(h+1) := by
  by_contra! bad
  obtain ⟨large,hh⟩:=bad
  have hb : 0<b := by omega
  have hk : 2≤k := by omega
  obtain ⟨x,s,xx,os,j,hj⟩:=offset_hit qs
  have jq : j*q=x*b+s := by rw [hj,Nat.mul_comm]
  obtain ⟨y,t,yy,ot,pm⟩:=offset_hit ps
  obtain ⟨qu,lo,hi,_⟩:=offset_window hp hq hb hh slope cen err
  have qe : q≤(k+1)*b := by rw [Nat.add_mul,one_mul];omega
  have near:=offset_near hp hb (by omega : 24≤k) qe up hi
  have bp:=offset_base hp hq hb hh (by omega : 0<x) (by omega) (by omega : 0<y)
    (by omega) (by omega) os ot jq pm qu near lo hi
  obtain ⟨vp,mh,vh,ap⟩:=offset_approx hp hq hb hk (by omega : 0<x) (by omega)
    (by omega) (by omega) hh jq slope cen err near
  let M:=2*j*(p^k-q)
  let V:=x*(k-(2*h+1))
  let W:ℝ:=((k:ℝ)+1)^2*(1+Real.log p)
  change 0<V at vp
  change (M:ℝ)≤2*W at mh
  change q*|(V:ℝ)*Real.log p-M|≤6*W^2 at ap
  have hn : (p:ℝ)^k≤2*q := by exact_mod_cast near
  have bound : (p:ℝ)^k * |(V:ℝ)*Real.log p-M|≤12*W^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hn (abs_nonneg ((V:ℝ)*Real.log p-M)),ap]
  exact large.not_gt (uniform_cutoff measure hp bp vp vh (by simpa only [W,mul_assoc] using mh) bound)

end ThresholdGap

namespace ThresholdGap

theorem unsigned_residue {p q b k x y s t j : ℕ} (hk : 0<k) (yp : 0<y)
    (jq : j*q=x*b+s) (pm : p∣y*b+t) :
    let n:=((p^k:ℤ)-q).natAbs
    y*j*n ≤ x*t+y*s ∨ p ≤ y*j*n+y*s+x*t := by
  intro n
  let A:ℤ:=y*j*((p:ℤ)^k-q)
  let B:ℤ:=(y:ℤ)*s-(x:ℤ)*t
  have av : A.natAbs=y*j*n := by simp [A,n,Int.natAbs_mul]
  have bv : B.natAbs≤y*s+x*t := by
    dsimp [B]
    simpa [sub_eq_add_neg,Int.natAbs_mul] using Int.natAbs_add_le ((y:ℤ)*s) (-((x:ℤ)*t))
  obtain ⟨m,hm⟩:=pm
  obtain ⟨c,hc⟩:=dvd_pow_self p hk.ne'
  have dv : (p:ℤ)∣A+B := by
    refine ⟨(y:ℤ)*j*c-x*m,?_⟩
    have qj : (j:ℤ)*q=x*b+s := by exact_mod_cast jq
    have pn : (y:ℤ)*b+t=p*m := by exact_mod_cast hm
    have pc : (p:ℤ)^k=p*c := by exact_mod_cast hc
    dsimp [A,B]
    linear_combination -(y:ℤ)*qj-(x:ℤ)*pn+(y:ℤ)*j*pc
  by_cases v : A+B=0
  · left
    have eq : A= -B := by omega
    have ab := congrArg Int.natAbs eq
    rw [Int.natAbs_neg,av] at ab
    have yy := Nat.mul_le_mul_right (j*n) (show 1≤y by omega)
    have yy2 : j*n ≤ y*j*n := by simpa [Nat.mul_assoc] using yy
    omega
  · right
    have d : p∣(A+B).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dv
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr v) d
    have triangle := Int.natAbs_add_le A B
    omega

private theorem positive_log_dist {u v : ℝ} (u0 : 0<u) (uv : u≤v) :
    u*(Real.log v-Real.log u)≤v-u ∧ v-u≤v*(Real.log v-Real.log u) := by
  have v0:=u0.trans_le uv
  have l:=Real.log_le_sub_one_of_pos (div_pos v0 u0)
  have h:=Real.log_le_sub_one_of_pos (div_pos u0 v0)
  rw [Real.log_div v0.ne' u0.ne'] at l
  rw [Real.log_div u0.ne' v0.ne'] at h
  have a:=mul_le_mul_of_nonneg_right l u0.le
  have b:=mul_le_mul_of_nonneg_right h v0.le
  simp only [sub_mul,div_mul_cancel₀ _ u0.ne',div_mul_cancel₀ _ v0.ne',one_mul] at a b
  constructor <;> nlinarith only [a,b]

theorem gap_mean {U q : ℕ} (u0 : 0<U) (q0 : 0<q) :
    let n:=((U:ℤ)-q).natAbs
    let G:=|Real.log U-Real.log q|
    (min U q:ℕ)*G ≤ (n:ℝ) ∧ (n:ℝ)≤(max U q:ℕ)*G ∧
      (2*min U q < max U q → Real.log 2 ≤ G) := by
  intro n G
  have up : 0<(U:ℝ) := by exact_mod_cast u0
  have qp : 0<(q:ℝ) := by exact_mod_cast q0
  rcases le_total U q with le|le
  · have ur : (U:ℝ)≤q := by exact_mod_cast le
    have nn : (n:ℝ)=(q:ℝ)-U := by dsimp [n];rw [Int.natAbs_natCast_sub_natCast_of_le le,Nat.cast_sub le]
    have gg : G=Real.log q-Real.log U := abs_sub_comm .. |>.trans (abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log up ur)))
    rw [nn,gg,min_eq_left le,max_eq_right le]
    refine ⟨(positive_log_dist up ur).1,(positive_log_dist up ur).2,?_⟩
    intro far
    have h:=Real.log_le_log (mul_pos (by norm_num : 0<(2:ℝ)) up) (show (2:ℝ)*U≤q by exact_mod_cast far.le)
    rw [Real.log_mul (by norm_num) up.ne'] at h;linarith
  · have qr : (q:ℝ)≤U := by exact_mod_cast le
    have nn : (n:ℝ)=(U:ℝ)-q := by dsimp [n];rw [Int.natAbs_natCast_sub_natCast_of_ge le,Nat.cast_sub le]
    have gg : G=Real.log U-Real.log q := abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log qp qr))
    rw [nn,gg,min_eq_right le,max_eq_left le]
    refine ⟨(positive_log_dist qp qr).1,(positive_log_dist qp qr).2,?_⟩
    intro far
    have h:=Real.log_le_log (mul_pos (by norm_num : 0<(2:ℝ)) qp) (show (2:ℝ)*q≤U by exact_mod_cast far.le)
    rw [Real.log_mul (by norm_num) qp.ne'] at h;linarith

/-- The integer centered offset is nonzero. The slope defect is therefore
bounded below even for an offset of either sign. -/
theorem signed_log_window {p q k b h : ℕ} {S : ℝ} (hp : 1<p) (hb : 0<b)
    (slope : S*Real.log p=Real.log q) (sb : S<(b:ℝ)) (unequal : k≠2*h+1)
    (cen : 0<(2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))<S) :
    let T:ℕ:=k+2*h+3
    let G:=|Real.log (p^k:ℕ)-Real.log q|
    Real.log p≤2*(2*(b:ℝ)+1)*G ∧ (2*(b:ℝ)+1)*G ≤ T*Real.log p := by
  intro T G
  let B:ℝ:=2*b+1
  let E:ℝ:=B*S-(2*((k:ℝ)*b+h)+1)
  change 0<E at cen
  change 2*B*E<S at err
  have br : 1≤(b:ℝ) := by exact_mod_cast hb
  have bp : 0<B := by dsimp [B];linarith
  have ehalf : E<1/2 := by
    by_contra! bad
    have z:=mul_le_mul_of_nonneg_left bad (show 0≤2*B by positivity)
    dsimp [B] at z err;linarith
  have id : B*((k:ℝ)-S)=(k:ℝ)-(2*h+1)-E := by dsimp [B,E];ring
  have tr : (T:ℝ)=k+2*(h:ℝ)+3 := by dsimp [T];push_cast;rfl
  have lpos:=Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have g : G=|((k:ℝ)-S)*Real.log p| := by dsimp [G];rw [Nat.cast_pow,Real.log_pow,←slope];congr 1;ring
  rw [g,abs_mul,abs_of_pos lpos]
  change _≤2*B*(|_| *_) ∧ B*(|_| *_)≤_
  have y : B*|(k:ℝ)-S|=|(k:ℝ)-(2*h+1)-E| := by rw [←id,abs_mul,abs_of_pos bp]
  have w : |(k:ℝ)-(2*h+1)-E|≤T := by rw [tr,abs_le];constructor <;> linarith [show 0≤(k:ℝ) by positivity,show 0≤(h:ℝ) by positivity]
  have z : 1/2 ≤ |(k:ℝ)-(2*h+1)-E| := by
    rcases lt_or_gt_of_ne unequal with lt|lt
    · have hh : (k:ℝ)+1≤2*h+1 := by exact_mod_cast lt
      exact le_trans (by linarith only [hh,cen] : 1/2 ≤ -((k:ℝ)-(2*h+1)-E)) (neg_le_abs _)
    · have hh : 2*(h:ℝ)+1+1≤k := by exact_mod_cast lt
      exact le_trans (by linarith only [hh,ehalf] : 1/2 ≤ (k:ℝ)-(2*h+1)-E) (le_abs_self _)
  rw [←y] at z w
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_right z lpos.le,mul_le_mul_of_nonneg_right w lpos.le]

end ThresholdGap

namespace ThresholdGap

theorem compare_near {U q b x k s j n T : ℕ} {G L : ℝ}
    (hb : 0<b) (xp : 0<x) (xk : x≤k) (sb : s≤b)
    (jq : j*q=x*b+s) (gn : 0≤G) (lp : 0<L)
    (near : max U q≤2*min U q) (np : 0<n)
    (m1 : (min U q:ℕ)*G≤(n:ℝ)) (m2 : (n:ℝ)≤(max U q:ℕ)*G)
    (l : L≤2*(2*(b:ℝ)+1)*G) (u : (2*(b:ℝ)+1)*G≤T*L) :
    (x:ℝ)*L≤12*j*n ∧ (j:ℝ)*n≤2*((k:ℝ)+1)*T*L ∧ (b:ℝ)≤4*U*T*L := by
  have br : 1≤(b:ℝ) := by exact_mod_cast hb
  have bp : 0<(b:ℝ) := by linarith
  have qmin : q≤2*min U q := (le_max_right U q).trans near
  have maxq : max U q≤2*q := near.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  have maxU : max U q≤2*U := near.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
  have c1 := mul_le_mul_of_nonneg_right (by exact_mod_cast qmin : (q:ℝ)≤2*(min U q:ℕ)) gn
  have c2 := mul_le_mul_of_nonneg_right (by exact_mod_cast maxq : ((max U q:ℕ):ℝ)≤2*q) gn
  have c3 := mul_le_mul_of_nonneg_right (by exact_mod_cast maxU : ((max U q:ℕ):ℝ)≤2*U) gn
  have nnon : 0≤(n:ℝ) := by positivity
  have pone : (1:ℝ)≤n := by exact_mod_cast np
  have cross : (j:ℝ)*q=x*b+s := by exact_mod_cast jq
  have cb : (x:ℝ)*b ≤ j*q := by linarith only [cross,show 0≤(s:ℝ) by positivity]
  have cu : (j:ℝ)*q≤((k:ℝ)+1)*b := by
    nlinarith only [cross,mul_le_mul_of_nonneg_right (by exact_mod_cast xk : (x:ℝ)≤k) bp.le,(by exact_mod_cast sb : (s:ℝ)≤b)]
  have qg : (q:ℝ)*G≤2*n := by linarith only [c1,m1]
  have nn : (n:ℝ)≤2*q*G := by linarith only [m2,c2]
  have nu : (n:ℝ)≤2*U*G := by linarith only [m2,c3]
  have bpositive : 0≤2*(b:ℝ)+1 := by positivity
  have tl : 0 ≤ (T:ℝ)*L := by positivity
  have low : (q:ℝ)*L ≤ 12*b*n := by
    nlinarith only [mul_le_mul_of_nonneg_left l (show 0≤(q:ℝ) by positivity),
      mul_le_mul_of_nonneg_left qg (mul_nonneg (by norm_num : (0:ℝ)≤2) bpositive),
      mul_le_mul_of_nonneg_right br nnon]
  have high : (b:ℝ)*n≤2*q*T*L := by
    nlinarith only [mul_le_mul_of_nonneg_left nn bpositive,
      mul_le_mul_of_nonneg_left u (show 0≤2*(q:ℝ) by positivity),mul_nonneg bp.le nnon,nnon]
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ bp).mp
    nlinarith only [mul_le_mul_of_nonneg_left low (show 0≤(j:ℝ) by positivity),mul_le_mul_of_nonneg_right cb lp.le]
  · apply (mul_le_mul_iff_left₀ bp).mp
    nlinarith only [mul_le_mul_of_nonneg_left high (show 0≤(j:ℝ) by positivity),mul_le_mul_of_nonneg_right cu tl]
  · nlinarith only [mul_le_mul_of_nonneg_left nu bpositive,mul_le_mul_of_nonneg_left u (show 0≤2*(U:ℝ) by positivity),
      mul_le_mul_of_nonneg_left pone bp.le,nnon,mul_nonneg bp.le nnon,mul_nonneg (Nat.cast_nonneg U) tl]

theorem rectangle_box {p q b k h x y s t j : ℕ} {S : ℝ}
    (hp : 2≤p) (hq : 0<q) (hb : 0<b) (hk : 0<k) (kh : k≠2*h+1)
    (xp : 0<x) (xk : x≤k) (yp : 0<y) (yk : y≤k) (sb : s≤b) (sh : s≤h+1) (th : t≤h+1)
    (jq : j*q=x*b+s) (pm : p∣y*b+t) (pa : p≤(k+1)*b) (ne : p^k≠q)
    (slope : S*Real.log p=Real.log q) (sk : S<(b:ℝ))
    (cen : 0<(2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))<S) :
    let T:=k+2*h+3
    let D:=4*T^3
    let P:=2^(50*(h+1))+32*(D+1)^2
    p≤P ∧ b≤4*P^k*T*P := by
  intro T D P
  let U:=p^k
  let n:=((U:ℤ)-q).natAbs
  let G:=|Real.log U-Real.log q|
  let L:=Real.log (p:ℝ)
  obtain ⟨l,u⟩:=signed_log_window hp hb slope sk kh cen err
  change L≤2*(2*(b:ℝ)+1)*G at l
  change (2*(b:ℝ)+1)*G≤T*L at u
  have u0 : 0<U := pow_pos (by omega) _
  have n0 : 0<n := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast ne : (U:ℤ)≠q))
  have lp : 0<L := Real.log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have gn : 0≤G := abs_nonneg _
  obtain ⟨m1,m2,far⟩ := gap_mean u0 hq
  have br : 0<(b:ℝ) := by exact_mod_cast hb
  have xr : 0<(x:ℝ) := by exact_mod_cast xp
  have ht : (T:ℝ)=k+2*(h:ℝ)+3 := by dsimp [T];push_cast;rfl
  have dt : (D:ℝ)=4*(T:ℝ)^3 := by simp [D]
  have t1 : 1≤(T:ℝ) := by rw [ht];linarith [show 0≤(k:ℝ) by positivity,show 0≤(h:ℝ) by positivity]
  have kT : (k:ℝ)+1≤T := by rw [ht];linarith [show 0≤(h:ℝ) by positivity]
  have rk : 0≤(k:ℝ) := by positivity
  have hr : (h:ℝ)+1≤T := by rw [ht];linarith [show 0≤(h:ℝ) by positivity]
  have d3 : (T:ℝ)^2≤(T:ℝ)^3 := by nlinarith only [mul_nonneg (sq_nonneg (T:ℝ)) (sub_nonneg.mpr t1)]
  have d2 : 2*(T:ℝ)^2≤D := by rw [dt];nlinarith only [d3,sq_nonneg (T:ℝ)]
  have d1 : 2*(k:ℝ)*((k:ℝ)+1)*T≤D := by
    have z:=mul_le_mul (show (k:ℝ)≤T by linarith) kT (by positivity : (0:ℝ)≤k+1) (by positivity : 0≤(T:ℝ))
    rw [dt];nlinarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg T),show 0≤(T:ℝ)^3 by positivity]
  have dich : (L≤24*((h:ℝ)+1) ∨ (p:ℝ)≤D+1+2*D*L) ∧ (b:ℝ)≤4*U*T*L := by
    by_cases close : max U q≤2*min U q
    · obtain ⟨xl,jn,bd⟩:=compare_near hb xp xk sb jq gn lp close n0 m1 m2 l u
      refine ⟨?_,bd⟩
      rcases unsigned_residue hk yp jq pm with sm|bg
      · left
        change y*j*n≤x*t+y*s at sm
        have ncut : j*n≤x*t+s := by
          by_contra! gt
          have z:=Nat.mul_lt_mul_of_pos_left gt yp
          have w:=Nat.mul_le_mul_right (x*t) (show 1≤y by omega)
          nlinarith only [sm,z,w]
        have zn : j*n≤(x+1)*(h+1) := by
          have z:=Nat.mul_le_mul_left x th
          nlinarith only [ncut,z,sh]
        have zr : (j:ℝ)*n ≤ ((x:ℝ)+1)*((h:ℝ)+1) := by exact_mod_cast zn
        have xx : (1:ℝ)≤x := by exact_mod_cast xp
        apply (mul_le_mul_iff_right₀ xr).mp
        nlinarith only [xl,zr,mul_le_mul_of_nonneg_right xx (show 0≤(h:ℝ)+1 by positivity)]
      · right
        change p≤y*j*n+y*s+x*t at bg
        have zz : p≤k*(j*n)+2*k*(h+1) := by
          have z0:=Nat.mul_le_mul_right (j*n) yk
          rw [←Nat.mul_assoc] at z0
          have z1:=Nat.mul_le_mul yk sh
          have z2:=Nat.mul_le_mul xk th
          nlinarith only [bg,z0,z1,z2]
        have zr : (p:ℝ)≤k*((j:ℝ)*n)+2*k*((h:ℝ)+1) := by exact_mod_cast zz
        have z2:=mul_le_mul (show (k:ℝ)≤T by linarith) hr (by positivity : (0:ℝ)≤h+1) (Nat.cast_nonneg T)
        nlinarith only [zr,mul_le_mul_of_nonneg_left jn rk,mul_le_mul_of_nonneg_right d1 lp.le,
          z2,d2,mul_nonneg (Nat.cast_nonneg D) lp.le]
    · have f:=(far (lt_of_not_ge close))
      change Real.log 2≤G at f
      have bcut : (b:ℝ)≤2*T*L := by
        nlinarith only [u,f,Real.log_two_gt_d9,mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤G by linarith [Real.log_two_gt_d9]) br.le,gn]
      have pr : (p:ℝ)≤((k:ℝ)+1)*b := by exact_mod_cast pa
      have z2:=mul_le_mul_of_nonneg_right kT (Nat.cast_nonneg T)
      have uu : (1:ℝ)≤U := by exact_mod_cast u0
      refine ⟨Or.inr ?_,?_⟩
      · nlinarith only [pr,mul_le_mul_of_nonneg_left bcut (show 0≤(k:ℝ)+1 by positivity),
          mul_le_mul_of_nonneg_right z2 lp.le,mul_le_mul_of_nonneg_right d2 lp.le,mul_nonneg (Nat.cast_nonneg D) lp.le]
      · nlinarith only [bcut,mul_le_mul_of_nonneg_right uu (mul_nonneg (Nat.cast_nonneg T) lp.le),
          mul_nonneg (Nat.cast_nonneg T) lp.le]
  have pb : p≤P := by
    rcases dich.1 with low|hi
    · suffices p≤2^(50*(h+1)) by exact this.trans (Nat.le_add_right ..)
      by_contra! large
      have z:=Real.log_lt_log (by positivity : 0<(2:ℝ)^(50*(h+1)))
        (by exact_mod_cast large : (2:ℝ)^(50*(h+1))<p)
      rw [Real.log_pow] at z
      push_cast at z
      dsimp [L] at low
      nlinarith only [z,low,mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (show 0≤50*((h:ℝ)+1) by positivity),show 0≤(h:ℝ) by positivity]
    · have d0 : 0<D := by dsimp [D,T];positivity
      have lim:=strip_base_bound (d:=D) hp d0 (Or.inr hi)
      dsimp only [P];exact lim.trans (Nat.le_add_left ..)
  have logp : L≤P := by
    have le := Real.log_le_sub_one_of_pos (show 0<(p:ℝ) by exact_mod_cast (show 0<p by omega))
    have r : (p:ℝ)≤P := by exact_mod_cast pb
    dsimp [L];linarith
  have us : U≤P^k := Nat.pow_le_pow_left pb _
  have ucast : (U:ℝ)≤(P:ℝ)^k := by exact_mod_cast us
  have z:=mul_le_mul ucast logp lp.le (show 0≤(P:ℝ)^k by positivity)
  refine ⟨pb,?_⟩
  exact_mod_cast (show (b:ℝ)≤4*(P:ℝ)^k*T*P by nlinarith only [dich.2,mul_le_mul_of_nonneg_left z (show 0≤4*(T:ℝ) by positivity)])

end ThresholdGap

namespace OMA.R_oeis_a000705_R5

theorem below_square {a b : ℕ} (hb : 33≤b)
    (bound : a<(2*b+1)*(Nat.log 2 (2*b+1)+1)) : a+1<b^2 := by
  have expbound (v : ℕ) (v0 : 7≤v) : 8*v+7<2^v := by
    induction v,v0 using Nat.le_induction with
    | base => decide
    | succ v hv ih => rw [pow_succ];omega
  have t : 2*b+1 < 2^(b/4) :=
    lt_of_le_of_lt (by omega : 2*b+1≤8*(b/4)+7) (expbound (b/4) (by omega))
  have lg := (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : 2*b+1≠0)).mpr t
  have c : Nat.log 2 (2*b+1)+1≤b/4 := by omega
  have h := bound.trans_le (Nat.mul_le_mul_left (2*b+1) c)
  have b4 : 4*(b/4)≤b := by omega
  nlinarith only [h,Nat.mul_le_mul_left (2*b+1) b4,hb,Nat.zero_le ((b-1)^2),
    Nat.mul_le_mul_left b (show 2≤b by omega)]

theorem residue_box {p q a b : ℕ} {S : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p<q) (bb : 33≤b)
    (ba : b<a) (lim : a<(2*b+1)*(Nat.log 2 (2*b+1)+1))
    (pa : p≤a+1) (qa : q≤a+1)
    (ps : p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1) (qs : q∣a ∨ q∣a+1 ∨ q∣b ∨ q∣b+1)
    (low : q^b<p^a) (slope : S*Real.log p=Real.log q)
    (cen : 0<(2*(b:ℝ)+1)*S-(2*(a:ℝ)+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(a:ℝ)+1))<S) :
    let k:=a/b
    let h:=a%b
    let T:=k+2*h+3
    let D:=4*T^3
    let P:=2^(50*(h+1))+32*(D+1)^2
    p≤P ∧ b≤4*P^k*T*P := by
  intro k h T D P
  have hb : 0<b := by omega
  have div : a=k*b+h := by simpa [k,h,Nat.mul_comm] using (Nat.div_add_mod a b).symm
  have hr : h<b := Nat.mod_lt _ hb
  have hk : 0<k := Nat.div_pos ba.le hb
  have notcenter:=ThresholdGap.no_centered_integer hp.two_le hq.pos hb ba qa slope cen err
  have kh : k≠2*h+1 := by
    intro eq
    apply notcenter
    exact ⟨k,by rw [div];nlinarith only [eq]⟩
  have square:=below_square bb lim
  have lp:=Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ)<p)
  have sk : S<(b:ℝ) := by
    have z:=Real.log_lt_log (pow_pos (by exact_mod_cast hq.pos : 0<(q:ℝ)) b) (by exact_mod_cast low : (q:ℝ)^b<(p:ℝ)^a)
    rw [Real.log_pow,Real.log_pow,←slope] at z
    have az : (a:ℝ)<(b:ℝ)^2 := by exact_mod_cast (by omega : a<b^2)
    by_contra! ge
    have hb0 : 0≤(b:ℝ) := by positivity
    nlinarith only [z,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ge hb0) lp.le,
      mul_lt_mul_of_pos_right az lp]
  have ne : p^k≠q := by
    intro e
    have pd : p∣q := e ▸ dvd_pow_self p hk.ne'
    exact pq.ne (((Nat.dvd_prime hq).mp pd).resolve_left hp.ne_one)
  have ps' := div ▸ ps
  have qs' := div ▸ qs
  obtain ⟨x,s,xx,os,j,hj⟩:=ThresholdGap.offset_hit qs'
  obtain ⟨y,t,yy,ot,pm⟩:=ThresholdGap.offset_hit ps'
  have jq : j*q=x*b+s := by rw [hj,Nat.mul_comm]
  have pe : p≤(k+1)*b := by rw [Nat.add_mul,one_mul];omega
  have c : 0<(2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1) := by simpa only [div,Nat.cast_add,Nat.cast_mul] using cen
  have e : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))<S := by simpa only [div,Nat.cast_add,Nat.cast_mul] using err
  exact ThresholdGap.rectangle_box hp.two_le hq.pos hb hk kh (by omega) (by omega) (by omega) (by omega)
    (by omega) os ot jq pm pe ne slope sk c e

theorem quotient_at_levels
    (measure : ∀ p M V : ℕ, 2≤p → 0<V → ∀ L : ℝ, 1≤L → Real.log p≤L →
      |(M:ℝ)/V| * Real.exp 1≤L →
      Real.exp (-105500*L*(Real.log (max M V : ℕ)+Real.log L+1)) ≤ |Real.log p-(M:ℝ)/V|)
    {p q a b : ℕ} {S : ℝ} (hp : 2≤p) (hq : 0<q) (hb : 0<b)
    (ps : p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1) (qs : q∣a ∨ q∣a+1 ∨ q∣b ∨ q∣b+1)
    (qa : q≤a+1) (up : p^(2*a+1)<q^(2*b+1))
    (slope : S*Real.log p=Real.log q)
    (cen : 0<(2*(b:ℝ)+1)*S-(2*(a:ℝ)+1))
    (err : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(a:ℝ)+1))<S) :
    a/b<2^36 ∨ a/b<8*(a%b+1) := by
  let k:=a/b
  let h:=a%b
  have div : a=k*b+h := by simpa [k,h,Nat.mul_comm] using (Nat.div_add_mod a b).symm
  have r : h<b := Nat.mod_lt _ hb
  have c : 0<(2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1) := by simpa only [div,Nat.cast_add,Nat.cast_mul] using cen
  have e : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*((k:ℝ)*b+h)+1))<S := by simpa only [div,Nat.cast_add,Nat.cast_mul] using err
  exact ThresholdGap.quotient_cut measure hp hq r (div ▸ ps) (div ▸ qs) (div ▸ qa) (div ▸ up) slope c e

end OMA.R_oeis_a000705_R5

namespace OMA.R_oeis_a000705_R5

/-- A simultaneous price forces the square of a rescaled level difference
within half a unit of a multiple of eight. The inequality is uniform in the
two bases and does not require either to divide a valuation endpoint. -/
theorem difference_square {a b S : ℝ} (hb : 1≤b) (ba : b<a)
    (logs : Real.log (1+b⁻¹)=S*Real.log (1+a⁻¹)) :
    |(2*(a-b)/(S-1))^2-4*b*(b+1)| < 1/2 := by
  let A:=2*a+1
  let B:=2*b+1
  have ab : B<A := by dsimp [A,B];linarith
  have b3 : 3≤B := by dsimp [B];linarith
  have bp : 0<B := by linarith
  have ap : 0<A := bp.trans ab
  have bs : 3≤B^2 := by nlinarith only [b3,mul_nonneg (by linarith : 0≤B-3) (by linarith : 0≤B+3)]
  have cen := (centered_error hb ba logs).1
  change 0<B*S-A at cen
  have sp : 0<S-1 := by
    by_contra! h
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos bp.le h,cen,ab]
  let z:=(A-B)/(S-1)
  let C:=B-z
  have zp : 0<z := div_pos (sub_pos.mpr ab) sp
  have zr : z*(S-1)=A-B := div_mul_cancel₀ _ sp.ne'
  have er : B*S-A=C*(S-1) := by dsimp [C];nlinarith only [zr]
  have cp : 0<C := (pos_of_mul_pos_left (er ▸ cen) sp.le)
  obtain ⟨lo,hi⟩ := OddRay.square_window (u:=A) (v:=B) (by linarith) ba ap bp (by dsimp [A,B];ring) logs
  change A^2-B^2≤3*A*B^2*(B*S-A) at lo
  change 3*A*(B^2-1)*(B*S-A)<A^2-B^2 at hi
  have sq : A^2-B^2=z*(A+B)*(S-1) := by linear_combination -(A+B)*zr
  rw [sq,er,←mul_assoc] at lo
  rw [sq,er,←mul_assoc] at hi
  have l:= (le_of_mul_le_mul_right lo sp)
  have h:= (lt_of_mul_lt_mul_right hi sp.le)
  have left : z<3*B^2*C := by
    apply (mul_lt_mul_iff_right₀ ap).mp
    nlinarith only [l,mul_pos zp bp]
  have right : 3*(B^2-1)*C<2*z := by
    apply (mul_lt_mul_iff_right₀ ap).mp
    nlinarith only [h,mul_pos zp (sub_pos.mpr ab)]
  have id : z=B-C := by dsimp [C];ring
  rw [id] at left right
  have cmp:=mul_nonneg (sub_nonneg.mpr bs) cp.le
  have low : 3<10*B*C := by
    apply (mul_lt_mul_iff_right₀ bp).mp
    nlinarith only [left,cmp]
  have high : 4*B*C<3 := by
    apply (mul_lt_mul_iff_right₀ bp).mp
    nlinarith only [right,cmp]
  have thin : 4*C<B := by
    apply (mul_lt_mul_iff_right₀ bp).mp
    nlinarith only [high,bs]
  have ann : 1/2 < B^2-z^2 ∧ B^2-z^2 < 3/2 := by
    rw [id]
    constructor
    · nlinarith only [mul_lt_mul_of_pos_right thin cp,low]
    · nlinarith only [high,sq_nonneg C]
  have zident : 2*(a-b)/(S-1)=z := by dsimp [z,A,B];congr 1;ring
  rw [zident,abs_lt]
  dsimp [B] at ann
  constructor <;> nlinarith only [ann.1,ann.2]

end OMA.R_oeis_a000705_R5

namespace OMA.R_oeis_a000705_R5.FreeGap

private theorem tail_bound {p q b d N : ℕ} (pq : p<q) (nb : N≤b)
    (cut : p^(N+d)≤(p+1)^N) : p^(b+d)≤q^b := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le nb
  rw [show N+u+d=(N+d)+u by omega,pow_add,pow_add q]
  exact Nat.mul_le_mul (cut.trans (Nat.pow_le_pow_left pq N)) (Nat.pow_le_pow_left pq.le u)

section
variable {R : ℕ → ℕ → ℕ → Prop}
variable (cut : ∀ p d b z i j k l : ℕ, z^j≤p^i → (b+d+1)^i*b^j<(b+1)^j*(b+d)^i →
  p^k≤(z+1)^l → (b+1)^l*(b+d)^k<(b+d+1)^k*b^l → R p d b)
variable (far : ∀ p d N : ℕ, p^(N+d)≤(p+1)^N → ∀ b, N≤b → R p d b)
include cut

private theorem checked_chunk {p d L n : ℕ} (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (cert : ∀ t∈List.range n,
      let b:=L+t
      let (z,i,j,k,l):=cs[t]!
      z^j≤p^i ∧ (b+d+1)^i*b^j<(b+1)^j*(b+d)^i ∧
      p^k≤(z+1)^l ∧ (b+1)^l*(b+d)^k<(b+d+1)^k*b^l) :
    ∀ b, L≤b → b<L+n → R p d b := by
  intro b lb ub
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lb
  have h:=cert u (List.mem_range.mpr (by omega))
  generalize hx : cs[u]! = v at h
  obtain ⟨z,i,j,k,l⟩ := v
  exact cut _ _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2

omit cut in
private theorem join_chunks {f : ℕ → Prop} {a b c : ℕ}
    (left : ∀ t, a≤t → t<b → f t) (right : ∀ t, b≤t → t<c → f t) :
    ∀ t, a≤t → t<c → f t := by
  intro t lo hi
  by_cases h : t<b
  · exact left t lo h
  · exact right t (by omega) hi


private theorem part_2_1_1 : ∀ b, 1≤b → b<2 → R 2 1 b := by
  apply checked_chunk cut (L:=1) (n:=1) [(3,5,3,2,1)]
  decide +kernel


include far in
private theorem run_2_1 : ∀ b, 0<b → R 2 1 b := by
  intro b hb
  by_cases h : 2≤b
  · exact far 2 1 2 (by decide +kernel) b h
  · exact (part_2_1_1 cut) b hb (by omega)


private theorem part_2_2_1 : ∀ b, 1≤b → b<4 → R 2 2 b := by
  apply checked_chunk cut (L:=1) (n:=3) [(5,7,3,5,2),(3,5,3,2,1),(2,1,1,19,12)]
  decide +kernel


include far in
private theorem run_2_2 : ∀ b, 0<b → R 2 2 b := by
  intro b hb
  by_cases h : 4≤b
  · exact far 2 2 4 (by decide +kernel) b h
  · exact (part_2_2_1 cut) b hb (by omega)


private theorem part_2_3_1 : ∀ b, 1≤b → b<6 → R 2 3 b := by
  apply checked_chunk cut (L:=1) (n:=5) [(8,31,10,19,6),(4,11,5,9,4),(3,5,3,2,1),(3,5,3,2,1),(2,1,1,11,7)]
  decide +kernel


include far in
private theorem run_2_3 : ∀ b, 0<b → R 2 3 b := by
  intro b hb
  by_cases h : 6≤b
  · exact far 2 3 6 (by decide +kernel) b h
  · exact (part_2_3_1 cut) b hb (by omega)


private theorem part_2_4_1 : ∀ b, 1≤b → b<7 → R 2 4 b := by
  apply checked_chunk cut (L:=1) (n:=6) [(13,15,4,118,31),(6,13,5,8,3),(4,15,7,9,4),(3,5,3,2,1),(3,5,3,2,1),(3,8,5,2,1)]
  decide +kernel


include far in
private theorem run_2_4 : ∀ b, 0<b → R 2 4 b := by
  intro b hb
  by_cases h : 7≤b
  · exact far 2 4 7 (by decide +kernel) b h
  · exact (part_2_4_1 cut) b hb (by omega)


private theorem part_3_1_1 : ∀ b, 1≤b → b<4 → R 3 1 b := by
  apply checked_chunk cut (L:=1) (n:=3) [(6,5,3,7,4),(4,4,3,10,7),(4,9,7,4,3)]
  decide +kernel


include far in
private theorem run_3_1 : ∀ b, 0<b → R 3 1 b := by
  intro b hb
  by_cases h : 4≤b
  · exact far 3 1 4 (by decide +kernel) b h
  · exact (part_3_1_1 cut) b hb (by omega)


private theorem part_3_2_1 : ∀ b, 1≤b → b<8 → R 3 2 b := by
  apply checked_chunk cut (L:=1) (n:=7) [(14,53,22,17,7),(7,9,5,11,6),(5,3,2,8,5),(4,4,3,16,11),(4,4,3,7,5),(4,9,7,4,3),(4,19,15,4,3)]
  decide +kernel


include far in
private theorem run_3_2 : ∀ b, 0<b → R 3 2 b := by
  intro b hb
  by_cases h : 8≤b
  · exact far 3 2 8 (by decide +kernel) b h
  · exact (part_3_2_1 cut) b hb (by omega)


private theorem part_3_3_1 : ∀ b, 1≤b → b<12 → R 3 3 b := by
  apply checked_chunk cut (L:=1) (n:=11) [(30,31,10,25,8),(11,11,5,9,4),(7,9,5,15,8),(6,5,3,7,4),(5,3,2,8,5),(4,4,3,41,28),(4,4,3,10,7),(4,4,3,7,5),(4,9,7,4,3),(4,9,7,4,3),(3,1,1,82,65)]
  decide +kernel


include far in
private theorem run_3_3 : ∀ b, 0<b → R 3 3 b := by
  intro b hb
  by_cases h : 12≤b
  · exact far 3 3 12 (by decide +kernel) b h
  · exact (part_3_3_1 cut) b hb (by omega)


private theorem part_3_4_1 : ∀ b, 1≤b → b<13 → R 3 4 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(65,19,5,61,16),(17,13,5,121,46),(10,15,7,13,6),(8,53,28,2,1),(6,5,3,7,4),(5,3,2,13,8),(5,3,2,8,5),(5,22,15,3,2),(4,4,3,10,7),(4,4,3,7,5),(4,4,3,7,5),(4,9,7,4,3)]
  decide +kernel


private theorem part_3_4_13 : ∀ b, 13≤b → b<16 → R 3 4 b := by
  apply checked_chunk cut (L:=13) (n:=3) [(4,9,7,4,3),(4,14,11,4,3),(3,1,1,29,23)]
  decide +kernel


include far in
private theorem run_3_4 : ∀ b, 0<b → R 3 4 b := by
  intro b hb
  by_cases h : 16≤b
  · exact far 3 4 16 (by decide +kernel) b h
  · exact (join_chunks (part_3_4_1 cut) (part_3_4_13 cut)) b hb (by omega)


private theorem part_5_1_1 : ∀ b, 1≤b → b<9 → R 5 1 b := by
  apply checked_chunk cut (L:=1) (n:=8) [(15,17,10,12,7),(9,7,5,10,7),(7,5,4,31,24),(7,11,9,5,4),(6,7,6,6,5),(6,8,7,6,5),(6,9,8,6,5),(6,19,17,6,5)]
  decide +kernel


include far in
private theorem run_5_1 : ∀ b, 0<b → R 5 1 b := by
  intro b hb
  by_cases h : 9≤b
  · exact far 5 1 9 (by decide +kernel) b h
  · exact (part_5_1_1 cut) b hb (by omega)


private theorem part_5_2_1 : ∀ b, 1≤b → b<13 → R 5 2 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(48,53,22,29,12),(18,9,5,20,11),(12,11,7,19,12),(10,13,9,16,11),(9,157,115,7,5),(8,13,10,4,3),(7,5,4,9,7),(7,11,9,5,4),(7,23,19,5,4),(6,7,6,6,5),(6,7,6,6,5),(6,8,7,6,5)]
  decide +kernel


private theorem part_5_2_13 : ∀ b, 13≤b → b<18 → R 5 2 b := by
  apply checked_chunk cut (L:=13) (n:=5) [(6,8,7,6,5),(6,9,8,6,5),(6,9,8,6,5),(6,19,17,6,5),(6,39,35,6,5)]
  decide +kernel


include far in
private theorem run_5_2 : ∀ b, 0<b → R 5 2 b := by
  intro b hb
  by_cases h : 18≤b
  · exact far 5 2 18 (by decide +kernel) b h
  · exact (join_chunks (part_5_2_1 cut) (part_5_2_13 cut)) b hb (by omega)


private theorem part_5_3_1 : ∀ b, 1≤b → b<13 → R 5 3 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(148,59,19,87,28),(35,20,9,69,31),(20,41,22,15,8),(14,5,3,37,22),(12,17,11,11,7),(10,13,9,22,15),(9,7,5,10,7),(8,4,3,15,11),(8,13,10,4,3),(7,5,4,31,24),(7,5,4,9,7),(7,11,9,5,4)]
  decide +kernel


private theorem part_5_3_13 : ∀ b, 13≤b → b<25 → R 5 3 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(7,11,9,5,4),(6,6,5,29,24),(6,7,6,6,5),(6,7,6,6,5),(6,7,6,6,5),(6,8,7,6,5),(6,8,7,6,5),(6,8,7,6,5),(6,9,8,6,5),(6,9,8,6,5),(6,9,8,6,5),(6,19,17,6,5)]
  decide +kernel


private theorem part_5_3_25 : ∀ b, 25≤b → b<27 → R 5 3 b := by
  apply checked_chunk cut (L:=25) (n:=2) [(6,19,17,6,5),(5,1,1,285,256)]
  decide +kernel


include far in
private theorem run_5_3 : ∀ b, 0<b → R 5 3 b := by
  intro b hb
  by_cases h : 27≤b
  · exact far 5 3 27 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (part_5_3_1 cut) (part_5_3_13 cut)) (part_5_3_25 cut)) b hb (by omega)


private theorem part_5_4_1 : ∀ b, 1≤b → b<13 → R 5 4 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(454,441,116,289,76),(68,21,8,121,46),(32,28,13,13,6),(21,53,28,19,10),(16,19,11,7,4),(13,8,5,13,8),(11,3,2,20,13),(10,13,9,28,19),(9,7,5,10,7),(9,11,8,7,5),(8,4,3,15,11),(8,13,10,4,3)]
  decide +kernel


private theorem part_5_4_13 : ∀ b, 13≤b → b<25 → R 5 4 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(8,22,17,4,3),(7,5,4,9,7),(7,5,4,9,7),(7,11,9,5,4),(7,11,9,5,4),(7,17,14,5,4),(6,6,5,29,24),(6,7,6,6,5),(6,7,6,6,5),(6,7,6,6,5),(6,7,6,6,5),(6,8,7,6,5)]
  decide +kernel


private theorem part_5_4_25 : ∀ b, 25≤b → b<36 → R 5 4 b := by
  apply checked_chunk cut (L:=25) (n:=11) [(6,8,7,6,5),(6,8,7,6,5),(6,8,7,6,5),(6,9,8,6,5),(6,9,8,6,5),(6,9,8,6,5),(6,9,8,6,5),(6,19,17,6,5),(6,19,17,6,5),(6,29,26,6,5),(5,1,1,59,53)]
  decide +kernel


include far in
private theorem run_5_4 : ∀ b, 0<b → R 5 4 b := by
  intro b hb
  by_cases h : 36≤b
  · exact far 5 4 36 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (part_5_4_1 cut) (part_5_4_13 cut)) (part_5_4_25 cut)) b hb (by omega)


private theorem part_7_1_1 : ∀ b, 1≤b → b<13 → R 7 1 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(27,17,10,53,31),(15,7,5,17,12),(12,9,7,13,10),(10,6,5,16,13),(9,7,6,84,71),(9,8,7,7,6),(9,17,15,7,6),(8,10,9,9,8),(8,11,10,9,8),(8,12,11,9,8),(8,13,12,9,8),(8,14,13,9,8)]
  decide +kernel


private theorem part_7_1_13 : ∀ b, 13≤b → b<15 → R 7 1 b := by
  apply checked_chunk cut (L:=13) (n:=2) [(8,15,14,9,8),(8,31,29,9,8)]
  decide +kernel


include far in
private theorem run_7_1 : ∀ b, 0<b → R 7 1 b := by
  intro b hb
  by_cases h : 15≤b
  · exact far 7 1 15 (by decide +kernel) b h
  · exact (join_chunks (part_7_1_1 cut) (part_7_1_13 cut)) b hb (by omega)


private theorem part_7_2_1 : ∀ b, 1≤b → b<13 → R 7 2 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(108,53,22,94,39),(34,29,16,20,11),(21,11,7,19,12),(16,10,7,16,11),(14,15,11,11,8),(12,9,7,21,16),(11,5,4,14,11),(11,21,17,5,4),(10,6,5,11,9),(10,19,16,6,5),(9,7,6,13,11),(9,8,7,7,6)]
  decide +kernel


private theorem part_7_2_13 : ∀ b, 13≤b → b<25 → R 7 2 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(9,8,7,7,6),(9,17,15,7,6),(8,9,8,341,302),(8,10,9,9,8),(8,10,9,9,8),(8,11,10,9,8),(8,11,10,9,8),(8,12,11,9,8),(8,12,11,9,8),(8,13,12,9,8),(8,13,12,9,8),(8,14,13,9,8)]
  decide +kernel


private theorem part_7_2_25 : ∀ b, 25≤b → b<30 → R 7 2 b := by
  apply checked_chunk cut (L:=25) (n:=5) [(8,14,13,9,8),(8,15,14,9,8),(8,15,14,9,8),(8,31,29,9,8),(7,1,1,47,44)]
  decide +kernel


include far in
private theorem run_7_2 : ∀ b, 0<b → R 7 2 b := by
  intro b hb
  by_cases h : 30≤b
  · exact far 7 2 30 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (part_7_2_1 cut) (part_7_2_13 cut)) (part_7_2_25 cut)) b hb (by omega)


private theorem part_7_3_1 : ∀ b, 1≤b → b<13 → R 7 3 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(421,205,66,146,47),(75,20,9,89,40),(37,13,7,28,15),(25,5,3,77,46),(20,17,11,14,9),(17,19,13,22,15),(15,7,5,17,12),(13,4,3,42,31),(12,9,7,54,41),(12,9,7,13,10),(11,5,4,14,11),(11,21,17,5,4)]
  decide +kernel


private theorem part_7_3_13 : ∀ b, 13≤b → b<25 → R 7 3 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(10,6,5,16,13),(10,6,5,11,9),(10,19,16,6,5),(9,7,6,84,71),(9,7,6,13,11),(9,8,7,7,6),(9,8,7,7,6),(9,8,7,7,6),(9,17,15,7,6),(9,17,15,7,6),(8,9,8,35,31),(8,10,9,9,8)]
  decide +kernel


private theorem part_7_3_25 : ∀ b, 25≤b → b<37 → R 7 3 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(8,10,9,9,8),(8,10,9,9,8),(8,11,10,9,8),(8,11,10,9,8),(8,11,10,9,8),(8,12,11,9,8),(8,12,11,9,8),(8,12,11,9,8),(8,13,12,9,8),(8,13,12,9,8),(8,13,12,9,8),(8,14,13,9,8)]
  decide +kernel


private theorem part_7_3_37 : ∀ b, 37≤b → b<44 → R 7 3 b := by
  apply checked_chunk cut (L:=37) (n:=7) [(8,14,13,9,8),(8,14,13,9,8),(8,15,14,9,8),(8,15,14,9,8),(8,15,14,9,8),(8,31,29,9,8),(8,31,29,9,8)]
  decide +kernel


include far in
private theorem run_7_3 : ∀ b, 0<b → R 7 3 b := by
  intro b hb
  by_cases h : 44≤b
  · exact far 7 3 44 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (part_7_3_1 cut) (part_7_3_13 cut)) (join_chunks (part_7_3_25 cut) (part_7_3_37 cut))) b hb (by omega)


private theorem part_7_4_1 : ∀ b, 1≤b → b<13 → R 7 4 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(1632,441,116,403,106),(167,192,73,50,19),(66,28,13,41,19),(39,17,9,36,19),(29,841,486,26,15),(23,21,13,13,8),(19,23,15,20,13),(17,19,13,28,19),(15,7,5,37,26),(14,11,8,18,13),(13,4,3,23,17),(13,29,22,4,3)]
  decide +kernel


private theorem part_7_4_13 : ∀ b, 13≤b → b<25 → R 7 4 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(12,9,7,13,10),(11,5,4,60,47),(11,5,4,14,11),(11,21,17,5,4),(10,6,5,16,13),(10,6,5,11,9),(10,6,5,11,9),(10,19,16,6,5),(10,32,27,6,5),(9,7,6,13,11),(9,7,6,13,11),(9,8,7,7,6)]
  decide +kernel


private theorem part_7_4_25 : ∀ b, 25≤b → b<37 → R 7 4 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(9,8,7,7,6),(9,8,7,7,6),(9,8,7,7,6),(9,17,15,7,6),(9,17,15,7,6),(9,26,23,7,6),(8,9,8,35,31),(8,10,9,9,8),(8,10,9,9,8),(8,10,9,9,8),(8,10,9,9,8),(8,11,10,9,8)]
  decide +kernel


private theorem part_7_4_37 : ∀ b, 37≤b → b<49 → R 7 4 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(8,11,10,9,8),(8,11,10,9,8),(8,11,10,9,8),(8,12,11,9,8),(8,12,11,9,8),(8,12,11,9,8),(8,12,11,9,8),(8,13,12,9,8),(8,13,12,9,8),(8,13,12,9,8),(8,13,12,9,8),(8,14,13,9,8)]
  decide +kernel


private theorem part_7_4_49 : ∀ b, 49≤b → b<59 → R 7 4 b := by
  apply checked_chunk cut (L:=49) (n:=10) [(8,14,13,9,8),(8,14,13,9,8),(8,14,13,9,8),(8,15,14,9,8),(8,15,14,9,8),(8,15,14,9,8),(8,15,14,9,8),(8,31,29,9,8),(8,31,29,9,8),(7,1,1,78,73)]
  decide +kernel


include far in
private theorem run_7_4 : ∀ b, 0<b → R 7 4 b := by
  intro b hb
  by_cases h : 59≤b
  · exact far 7 4 59 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (part_7_4_1 cut) (part_7_4_13 cut)) (join_chunks (part_7_4_25 cut) (part_7_4_37 cut))) (part_7_4_49 cut)) b hb (by omega)


private theorem part_11_1_1 : ∀ b, 1≤b → b<13 → R 11 1 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(60,41,24,12,7),(29,31,22,17,12),(22,107,83,13,10),(18,11,9,27,22),(17,13,11,6,5),(15,8,7,37,32),(15,17,15,8,7),(14,10,9,9,8),(14,21,19,9,8),(13,12,11,11,10),(13,13,12,11,10),(13,14,13,11,10)]
  decide +kernel


private theorem part_11_1_13 : ∀ b, 13≤b → b<25 → R 11 1 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(13,15,14,11,10),(12,16,15,77,72),(12,17,16,16,15),(12,18,17,16,15),(12,19,18,16,15),(12,20,19,16,15),(12,21,20,16,15),(12,22,21,16,15),(12,23,22,16,15),(12,24,23,16,15),(12,25,24,16,15),(12,26,25,16,15)]
  decide +kernel


private theorem part_11_1_25 : ∀ b, 25≤b → b<28 → R 11 1 b := by
  apply checked_chunk cut (L:=25) (n:=3) [(12,27,26,16,15),(12,28,27,16,15),(12,57,55,16,15)]
  decide +kernel


include far in
private theorem run_11_1 : ∀ b, 0<b → R 11 1 b := by
  intro b hb
  by_cases h : 28≤b
  · exact far 11 1 28 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (part_11_1_1 cut) (part_11_1_13 cut)) (part_11_1_25 cut)) b hb (by omega)


private theorem part_11_2_1 : ∀ b, 1≤b → b<13 → R 11 2 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(322,53,22,306,127),(78,129,71,20,11),(43,11,7,101,64),(32,55,38,16,11),(26,15,11,26,19),(23,17,13,21,16),(20,5,4,33,26),(19,16,13,26,21),(18,23,19,11,9),(17,13,11,6,5),(16,7,6,20,17),(16,22,19,7,6)]
  decide +kernel


private theorem part_11_2_13 : ∀ b, 13≤b → b<25 → R 11 2 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(15,8,7,15,13),(15,17,15,8,7),(14,9,8,131,116),(14,10,9,9,8),(14,10,9,9,8),(14,21,19,9,8),(14,43,39,9,8),(13,12,11,11,10),(13,12,11,11,10),(13,13,12,11,10),(13,13,12,11,10),(13,14,13,11,10)]
  decide +kernel


private theorem part_11_2_25 : ∀ b, 25≤b → b<37 → R 11 2 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(13,14,13,11,10),(13,15,14,11,10),(13,15,14,11,10),(13,46,43,11,10),(12,16,15,31,29),(12,17,16,16,15),(12,17,16,16,15),(12,18,17,16,15),(12,18,17,16,15),(12,19,18,16,15),(12,19,18,16,15),(12,20,19,16,15)]
  decide +kernel


private theorem part_11_2_37 : ∀ b, 37≤b → b<49 → R 11 2 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(12,20,19,16,15),(12,21,20,16,15),(12,21,20,16,15),(12,22,21,16,15),(12,22,21,16,15),(12,23,22,16,15),(12,23,22,16,15),(12,24,23,16,15),(12,24,23,16,15),(12,25,24,16,15),(12,25,24,16,15),(12,26,25,16,15)]
  decide +kernel


private theorem part_11_2_49 : ∀ b, 49≤b → b<56 → R 11 2 b := by
  apply checked_chunk cut (L:=49) (n:=7) [(12,26,25,16,15),(12,27,26,16,15),(12,27,26,16,15),(12,28,27,16,15),(12,28,27,16,15),(12,57,55,16,15),(11,1,1,86,83)]
  decide +kernel


include far in
private theorem run_11_2 : ∀ b, 0<b → R 11 2 b := by
  intro b hb
  by_cases h : 56≤b
  · exact far 11 2 56 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (part_11_2_1 cut) (part_11_2_13 cut)) (join_chunks (part_11_2_25 cut) (part_11_2_37 cut))) (part_11_2_49 cut)) b hb (by omega)


private theorem part_11_3_1 : ∀ b, 1≤b → b<13 → R 11 3 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(1717,497,160,146,47),(206,20,9,1023,460),(87,41,22,28,15),(54,5,3,249,149),(40,17,11,48,31),(33,19,13,22,15),(28,7,5,66,47),(25,23,17,19,14),(23,17,13,29,22),(21,9,7,58,45),(20,5,4,19,15),(19,16,13,36,29)]
  decide +kernel


private theorem part_11_3_13 : ∀ b, 13≤b → b<25 → R 11 3 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(18,11,9,27,22),(18,35,29,11,9),(17,13,11,6,5),(17,13,11,6,5),(16,7,6,20,17),(16,22,19,7,6),(15,8,7,37,32),(15,8,7,15,13),(15,17,15,8,7),(15,17,15,8,7),(14,9,8,35,31),(14,10,9,9,8)]
  decide +kernel


private theorem part_11_3_25 : ∀ b, 25≤b → b<37 → R 11 3 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(14,10,9,9,8),(14,10,9,9,8),(14,21,19,9,8),(14,21,19,9,8),(14,65,59,9,8),(13,12,11,11,10),(13,12,11,11,10),(13,12,11,11,10),(13,13,12,11,10),(13,13,12,11,10),(13,13,12,11,10),(13,14,13,11,10)]
  decide +kernel


private theorem part_11_3_37 : ∀ b, 37≤b → b<49 → R 11 3 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(13,14,13,11,10),(13,14,13,11,10),(13,15,14,11,10),(13,15,14,11,10),(13,15,14,11,10),(13,46,43,11,10),(12,16,15,77,72),(12,16,15,31,29),(12,17,16,16,15),(12,17,16,16,15),(12,17,16,16,15),(12,18,17,16,15)]
  decide +kernel


private theorem part_11_3_49 : ∀ b, 49≤b → b<61 → R 11 3 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(12,18,17,16,15),(12,18,17,16,15),(12,19,18,16,15),(12,19,18,16,15),(12,19,18,16,15),(12,20,19,16,15),(12,20,19,16,15),(12,20,19,16,15),(12,21,20,16,15),(12,21,20,16,15),(12,21,20,16,15),(12,22,21,16,15)]
  decide +kernel


private theorem part_11_3_61 : ∀ b, 61≤b → b<73 → R 11 3 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(12,22,21,16,15),(12,22,21,16,15),(12,23,22,16,15),(12,23,22,16,15),(12,23,22,16,15),(12,24,23,16,15),(12,24,23,16,15),(12,24,23,16,15),(12,25,24,16,15),(12,25,24,16,15),(12,25,24,16,15),(12,26,25,16,15)]
  decide +kernel


private theorem part_11_3_73 : ∀ b, 73≤b → b<83 → R 11 3 b := by
  apply checked_chunk cut (L:=73) (n:=10) [(12,26,25,16,15),(12,26,25,16,15),(12,27,26,16,15),(12,27,26,16,15),(12,27,26,16,15),(12,28,27,16,15),(12,28,27,16,15),(12,28,27,16,15),(12,57,55,16,15),(12,57,55,16,15)]
  decide +kernel


include far in
private theorem run_11_3 : ∀ b, 0<b → R 11 3 b := by
  intro b hb
  by_cases h : 83≤b
  · exact far 11 3 83 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (part_11_3_1 cut) (part_11_3_13 cut)) (join_chunks (part_11_3_25 cut) (part_11_3_37 cut))) (join_chunks (join_chunks (part_11_3_49 cut) (part_11_3_61 cut)) (part_11_3_73 cut))) b hb (by omega)


private theorem part_11_4_1 : ∀ b, 1≤b → b<13 → R 11 4 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(9102,1285,338,422,111),(548,192,73,121,46),(175,293,136,69,32),(93,53,28,485,256),(63,64,37,26,15),(48,21,13,34,21),(39,23,15,43,28),(34,103,70,28,19),(30,27,19,10,7),(27,11,8,18,13),(25,31,23,19,14),(23,17,13,37,28)]
  decide +kernel


private theorem part_11_4_13 : ∀ b, 13≤b → b<25 → R 11 4 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(22,22,17,13,10),(21,14,11,9,7),(20,5,4,19,15),(19,16,13,46,37),(19,43,35,16,13),(18,17,14,11,9),(17,6,5,135,112),(17,13,11,6,5),(17,13,11,6,5),(16,7,6,33,28),(16,7,6,20,17),(16,22,19,7,6)]
  decide +kernel


private theorem part_11_4_25 : ∀ b, 25≤b → b<37 → R 11 4 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(16,59,51,7,6),(15,8,7,15,13),(15,8,7,15,13),(15,17,15,8,7),(15,17,15,8,7),(15,26,23,8,7),(14,9,8,35,31),(14,10,9,9,8),(14,10,9,9,8),(14,10,9,9,8),(14,10,9,9,8),(14,21,19,9,8)]
  decide +kernel


private theorem part_11_4_37 : ∀ b, 37≤b → b<49 → R 11 4 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(14,21,19,9,8),(14,32,29,9,8),(14,87,79,9,8),(13,12,11,11,10),(13,12,11,11,10),(13,12,11,11,10),(13,12,11,11,10),(13,13,12,11,10),(13,13,12,11,10),(13,13,12,11,10),(13,13,12,11,10),(13,14,13,11,10)]
  decide +kernel


private theorem part_11_4_49 : ∀ b, 49≤b → b<61 → R 11 4 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(13,14,13,11,10),(13,14,13,11,10),(13,14,13,11,10),(13,15,14,11,10),(13,15,14,11,10),(13,15,14,11,10),(13,15,14,11,10),(13,46,43,11,10),(12,16,15,169,158),(12,16,15,31,29),(12,16,15,31,29),(12,17,16,16,15)]
  decide +kernel


private theorem part_11_4_61 : ∀ b, 61≤b → b<73 → R 11 4 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(12,17,16,16,15),(12,17,16,16,15),(12,17,16,16,15),(12,18,17,16,15),(12,18,17,16,15),(12,18,17,16,15),(12,18,17,16,15),(12,19,18,16,15),(12,19,18,16,15),(12,19,18,16,15),(12,19,18,16,15),(12,20,19,16,15)]
  decide +kernel


private theorem part_11_4_73 : ∀ b, 73≤b → b<85 → R 11 4 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(12,20,19,16,15),(12,20,19,16,15),(12,20,19,16,15),(12,21,20,16,15),(12,21,20,16,15),(12,21,20,16,15),(12,21,20,16,15),(12,22,21,16,15),(12,22,21,16,15),(12,22,21,16,15),(12,22,21,16,15),(12,23,22,16,15)]
  decide +kernel


private theorem part_11_4_85 : ∀ b, 85≤b → b<97 → R 11 4 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(12,23,22,16,15),(12,23,22,16,15),(12,23,22,16,15),(12,24,23,16,15),(12,24,23,16,15),(12,24,23,16,15),(12,24,23,16,15),(12,25,24,16,15),(12,25,24,16,15),(12,25,24,16,15),(12,25,24,16,15),(12,26,25,16,15)]
  decide +kernel


private theorem part_11_4_97 : ∀ b, 97≤b → b<109 → R 11 4 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(12,26,25,16,15),(12,26,25,16,15),(12,26,25,16,15),(12,27,26,16,15),(12,27,26,16,15),(12,27,26,16,15),(12,27,26,16,15),(12,28,27,16,15),(12,28,27,16,15),(12,28,27,16,15),(12,28,27,16,15),(12,57,55,16,15)]
  decide +kernel


private theorem part_11_4_109 : ∀ b, 109≤b → b<111 → R 11 4 b := by
  apply checked_chunk cut (L:=109) (n:=2) [(12,57,55,16,15),(11,1,1,143,138)]
  decide +kernel


include far in
private theorem run_11_4 : ∀ b, 0<b → R 11 4 b := by
  intro b hb
  by_cases h : 111≤b
  · exact far 11 4 111 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (part_11_4_1 cut) (part_11_4_13 cut)) (join_chunks (part_11_4_25 cut) (part_11_4_37 cut))) (join_chunks (join_chunks (part_11_4_49 cut) (part_11_4_61 cut)) (join_chunks (part_11_4_73 cut) (part_11_4_85 cut)))) (join_chunks (part_11_4_97 cut) (part_11_4_109 cut))) b hb (by omega)


private theorem part_13_1_1 : ∀ b, 1≤b → b<13 → R 13 1 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(80,94,55,53,31),(37,31,22,17,12),(27,9,7,22,17),(23,82,67,16,13),(20,13,11,32,27),(19,15,13,7,6),(18,17,15,8,7),(17,10,9,9,8),(17,21,19,9,8),(16,12,11,11,10),(16,13,12,11,10),(15,14,13,67,62)]
  decide +kernel


private theorem part_13_1_13 : ∀ b, 13≤b → b<25 → R 13 1 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(15,15,14,14,13),(15,16,15,14,13),(15,17,16,14,13),(15,18,17,14,13),(15,37,35,14,13),(14,20,19,19,18),(14,21,20,19,18),(14,22,21,19,18),(14,23,22,19,18),(14,24,23,19,18),(14,25,24,19,18),(14,26,25,19,18)]
  decide +kernel


private theorem part_13_1_25 : ∀ b, 25≤b → b<35 → R 13 1 b := by
  apply checked_chunk cut (L:=25) (n:=10) [(14,27,26,19,18),(14,28,27,19,18),(14,29,28,19,18),(14,30,29,19,18),(14,31,30,19,18),(14,32,31,19,18),(14,33,32,19,18),(14,34,33,19,18),(14,35,34,19,18),(14,71,69,19,18)]
  decide +kernel


include far in
private theorem run_13_1 : ∀ b, 0<b → R 13 1 b := by
  intro b hb
  by_cases h : 35≤b
  · exact far 13 1 35 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (part_13_1_1 cut) (part_13_1_13 cut)) (part_13_1_25 cut)) b hb (by omega)


private theorem part_13_2_1 : ∀ b, 1≤b → b<13 → R 13 2 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(483,665,276,147,61),(105,49,27,149,82),(57,41,26,30,19),(40,13,9,97,67),(33,15,11,26,19),(28,13,10,21,16),(25,19,15,33,26),(23,16,13,26,21),(22,23,19,11,9),(21,19,16,6,5),(20,27,23,13,11),(19,15,13,7,6)]
  decide +kernel


private theorem part_13_2_13 : ∀ b, 13≤b → b<25 → R 13 2 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(19,31,27,7,6),(18,17,15,8,7),(18,35,31,8,7),(17,10,9,9,8),(17,10,9,9,8),(17,21,19,9,8),(16,11,10,32,29),(16,12,11,11,10),(16,12,11,11,10),(16,13,12,11,10),(16,13,12,11,10),(16,40,37,11,10)]
  decide +kernel


private theorem part_13_2_25 : ∀ b, 25≤b → b<37 → R 13 2 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(15,14,13,27,25),(15,15,14,14,13),(15,15,14,14,13),(15,16,15,14,13),(15,16,15,14,13),(15,17,16,14,13),(15,17,16,14,13),(15,18,17,14,13),(15,18,17,14,13),(15,37,35,14,13),(15,75,71,14,13),(14,20,19,19,18)]
  decide +kernel


private theorem part_13_2_37 : ∀ b, 37≤b → b<49 → R 13 2 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(14,20,19,19,18),(14,21,20,19,18),(14,21,20,19,18),(14,22,21,19,18),(14,22,21,19,18),(14,23,22,19,18),(14,23,22,19,18),(14,24,23,19,18),(14,24,23,19,18),(14,25,24,19,18),(14,25,24,19,18),(14,26,25,19,18)]
  decide +kernel


private theorem part_13_2_49 : ∀ b, 49≤b → b<61 → R 13 2 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(14,26,25,19,18),(14,27,26,19,18),(14,27,26,19,18),(14,28,27,19,18),(14,28,27,19,18),(14,29,28,19,18),(14,29,28,19,18),(14,30,29,19,18),(14,30,29,19,18),(14,31,30,19,18),(14,31,30,19,18),(14,32,31,19,18)]
  decide +kernel


private theorem part_13_2_61 : ∀ b, 61≤b → b<70 → R 13 2 b := by
  apply checked_chunk cut (L:=61) (n:=9) [(14,32,31,19,18),(14,33,32,19,18),(14,33,32,19,18),(14,34,33,19,18),(14,34,33,19,18),(14,35,34,19,18),(14,35,34,19,18),(14,71,69,19,18),(13,1,1,107,104)]
  decide +kernel


include far in
private theorem run_13_2 : ∀ b, 0<b → R 13 2 b := by
  intro b hb
  by_cases h : 70≤b
  · exact far 13 2 70 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (part_13_2_1 cut) (part_13_2_13 cut)) (join_chunks (part_13_2_25 cut) (part_13_2_37 cut))) (join_chunks (part_13_2_49 cut) (part_13_2_61 cut))) b hb (by omega)


private theorem part_13_3_1 : ∀ b, 1≤b → b<13 → R 13 3 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(2885,497,160,789,254),(300,149,67,89,40),(119,41,22,293,157),(72,127,76,97,58),(53,517,334,31,20),(42,19,13,41,28),(36,7,5,38,27),(32,23,17,19,14),(29,25,19,29,22),(27,9,7,22,17),(25,29,23,19,15),(24,31,25,5,4)]
  decide +kernel


private theorem part_13_3_13 : ∀ b, 13≤b → b<25 → R 13 3 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(22,11,9,632,517),(22,35,29,11,9),(21,19,16,6,5),(20,13,11,32,27),(20,41,35,13,11),(19,15,13,7,6),(19,15,13,7,6),(18,8,7,39,34),(18,17,15,8,7),(18,17,15,8,7),(18,53,47,8,7),(17,10,9,9,8)]
  decide +kernel


private theorem part_13_3_25 : ∀ b, 25≤b → b<37 → R 13 3 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(17,10,9,9,8),(17,10,9,9,8),(17,21,19,9,8),(17,21,19,9,8),(16,11,10,32,29),(16,12,11,11,10),(16,12,11,11,10),(16,12,11,11,10),(16,13,12,11,10),(16,13,12,11,10),(16,13,12,11,10),(16,40,37,11,10)]
  decide +kernel


private theorem part_13_3_37 : ∀ b, 37≤b → b<49 → R 13 3 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(15,14,13,67,62),(15,14,13,27,25),(15,15,14,14,13),(15,15,14,14,13),(15,15,14,14,13),(15,16,15,14,13),(15,16,15,14,13),(15,16,15,14,13),(15,17,16,14,13),(15,17,16,14,13),(15,17,16,14,13),(15,18,17,14,13)]
  decide +kernel


private theorem part_13_3_49 : ∀ b, 49≤b → b<61 → R 13 3 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(15,18,17,14,13),(15,18,17,14,13),(15,37,35,14,13),(15,37,35,14,13),(15,113,107,14,13),(14,20,19,19,18),(14,20,19,19,18),(14,20,19,19,18),(14,21,20,19,18),(14,21,20,19,18),(14,21,20,19,18),(14,22,21,19,18)]
  decide +kernel


private theorem part_13_3_61 : ∀ b, 61≤b → b<73 → R 13 3 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(14,22,21,19,18),(14,22,21,19,18),(14,23,22,19,18),(14,23,22,19,18),(14,23,22,19,18),(14,24,23,19,18),(14,24,23,19,18),(14,24,23,19,18),(14,25,24,19,18),(14,25,24,19,18),(14,25,24,19,18),(14,26,25,19,18)]
  decide +kernel


private theorem part_13_3_73 : ∀ b, 73≤b → b<85 → R 13 3 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(14,26,25,19,18),(14,26,25,19,18),(14,27,26,19,18),(14,27,26,19,18),(14,27,26,19,18),(14,28,27,19,18),(14,28,27,19,18),(14,28,27,19,18),(14,29,28,19,18),(14,29,28,19,18),(14,29,28,19,18),(14,30,29,19,18)]
  decide +kernel


private theorem part_13_3_85 : ∀ b, 85≤b → b<97 → R 13 3 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(14,30,29,19,18),(14,30,29,19,18),(14,31,30,19,18),(14,31,30,19,18),(14,31,30,19,18),(14,32,31,19,18),(14,32,31,19,18),(14,32,31,19,18),(14,33,32,19,18),(14,33,32,19,18),(14,33,32,19,18),(14,34,33,19,18)]
  decide +kernel


private theorem part_13_3_97 : ∀ b, 97≤b → b<104 → R 13 3 b := by
  apply checked_chunk cut (L:=97) (n:=7) [(14,34,33,19,18),(14,34,33,19,18),(14,35,34,19,18),(14,35,34,19,18),(14,35,34,19,18),(14,71,69,19,18),(14,71,69,19,18)]
  decide +kernel


include far in
private theorem run_13_3 : ∀ b, 0<b → R 13 3 b := by
  intro b hb
  by_cases h : 104≤b
  · exact far 13 3 104 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (part_13_3_1 cut) (part_13_3_13 cut)) (join_chunks (part_13_3_25 cut) (part_13_3_37 cut))) (join_chunks (join_chunks (part_13_3_49 cut) (part_13_3_61 cut)) (join_chunks (part_13_3_73 cut) (part_13_3_85 cut)))) (part_13_3_97 cut)) b hb (by omega)


private theorem part_13_4_1 : ∀ b, 1≤b → b<13 → R 13 4 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(17177,863,227,9801,2578),(851,313,119,121,46),(251,293,136,97,45),(128,53,28,485,256),(84,64,37,45,26),(63,21,13,34,21),(51,23,15,20,13),(43,22,15,28,19),(38,27,19,37,26),(34,11,8,18,13),(31,31,23,27,20),(29,25,19,37,28)]
  decide +kernel


private theorem part_13_4_13 : ∀ b, 13≤b → b<25 → R 13 4 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(27,9,7,48,37),(26,14,11,23,18),(25,39,31,19,15),(24,31,25,5,4),(23,27,22,16,13),(22,17,14,11,9),(22,47,39,11,9),(21,19,16,6,5),(20,13,11,70,59),(20,20,17,13,11),(20,55,47,13,11),(19,15,13,7,6)]
  decide +kernel


private theorem part_13_4_25 : ∀ b, 25≤b → b<37 → R 13 4 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(19,15,13,7,6),(19,23,20,7,6),(18,8,7,39,34),(18,17,15,8,7),(18,17,15,8,7),(18,26,23,8,7),(18,71,63,8,7),(17,10,9,9,8),(17,10,9,9,8),(17,10,9,9,8),(17,10,9,9,8),(17,21,19,9,8)]
  decide +kernel


private theorem part_13_4_37 : ∀ b, 37≤b → b<49 → R 13 4 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(17,21,19,9,8),(16,11,10,53,48),(16,11,10,32,29),(16,12,11,11,10),(16,12,11,11,10),(16,12,11,11,10),(16,12,11,11,10),(16,13,12,11,10),(16,13,12,11,10),(16,13,12,11,10),(16,13,12,11,10),(16,40,37,11,10)]
  decide +kernel


private theorem part_13_4_49 : ∀ b, 49≤b → b<61 → R 13 4 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(15,14,13,147,136),(15,14,13,27,25),(15,14,13,27,25),(15,15,14,14,13),(15,15,14,14,13),(15,15,14,14,13),(15,15,14,14,13),(15,16,15,14,13),(15,16,15,14,13),(15,16,15,14,13),(15,16,15,14,13),(15,17,16,14,13)]
  decide +kernel


private theorem part_13_4_61 : ∀ b, 61≤b → b<73 → R 13 4 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(15,17,16,14,13),(15,17,16,14,13),(15,17,16,14,13),(15,18,17,14,13),(15,18,17,14,13),(15,18,17,14,13),(15,18,17,14,13),(15,37,35,14,13),(15,37,35,14,13),(15,56,53,14,13),(15,151,143,14,13),(14,20,19,19,18)]
  decide +kernel


private theorem part_13_4_73 : ∀ b, 73≤b → b<85 → R 13 4 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(14,20,19,19,18),(14,20,19,19,18),(14,20,19,19,18),(14,21,20,19,18),(14,21,20,19,18),(14,21,20,19,18),(14,21,20,19,18),(14,22,21,19,18),(14,22,21,19,18),(14,22,21,19,18),(14,22,21,19,18),(14,23,22,19,18)]
  decide +kernel


private theorem part_13_4_85 : ∀ b, 85≤b → b<97 → R 13 4 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(14,23,22,19,18),(14,23,22,19,18),(14,23,22,19,18),(14,24,23,19,18),(14,24,23,19,18),(14,24,23,19,18),(14,24,23,19,18),(14,25,24,19,18),(14,25,24,19,18),(14,25,24,19,18),(14,25,24,19,18),(14,26,25,19,18)]
  decide +kernel


private theorem part_13_4_97 : ∀ b, 97≤b → b<109 → R 13 4 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(14,26,25,19,18),(14,26,25,19,18),(14,26,25,19,18),(14,27,26,19,18),(14,27,26,19,18),(14,27,26,19,18),(14,27,26,19,18),(14,28,27,19,18),(14,28,27,19,18),(14,28,27,19,18),(14,28,27,19,18),(14,29,28,19,18)]
  decide +kernel


private theorem part_13_4_109 : ∀ b, 109≤b → b<121 → R 13 4 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(14,29,28,19,18),(14,29,28,19,18),(14,29,28,19,18),(14,30,29,19,18),(14,30,29,19,18),(14,30,29,19,18),(14,30,29,19,18),(14,31,30,19,18),(14,31,30,19,18),(14,31,30,19,18),(14,31,30,19,18),(14,32,31,19,18)]
  decide +kernel


private theorem part_13_4_121 : ∀ b, 121≤b → b<133 → R 13 4 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(14,32,31,19,18),(14,32,31,19,18),(14,32,31,19,18),(14,33,32,19,18),(14,33,32,19,18),(14,33,32,19,18),(14,33,32,19,18),(14,34,33,19,18),(14,34,33,19,18),(14,34,33,19,18),(14,34,33,19,18),(14,35,34,19,18)]
  decide +kernel


private theorem part_13_4_133 : ∀ b, 133≤b → b<139 → R 13 4 b := by
  apply checked_chunk cut (L:=133) (n:=6) [(14,35,34,19,18),(14,35,34,19,18),(14,35,34,19,18),(14,71,69,19,18),(14,71,69,19,18),(13,1,1,463,450)]
  decide +kernel


include far in
private theorem run_13_4 : ∀ b, 0<b → R 13 4 b := by
  intro b hb
  by_cases h : 139≤b
  · exact far 13 4 139 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (part_13_4_1 cut) (part_13_4_13 cut)) (join_chunks (part_13_4_25 cut) (part_13_4_37 cut))) (join_chunks (join_chunks (part_13_4_49 cut) (part_13_4_61 cut)) (join_chunks (part_13_4_73 cut) (part_13_4_85 cut)))) (join_chunks (join_chunks (part_13_4_97 cut) (part_13_4_109 cut)) (join_chunks (part_13_4_121 cut) (part_13_4_133 cut)))) b hb (by omega)


private theorem part_17_1_1 : ∀ b, 1≤b → b<13 → R 17 1 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(126,41,24,53,31),(54,31,22,24,17),(38,9,7,31,24),(32,82,67,16,13),(28,13,11,19,16),(26,15,13,22,19),(24,9,8,42,37),(23,10,9,28,25),(22,11,10,52,47),(22,23,21,11,10),(21,13,12,12,11),(21,14,13,12,11)]
  decide +kernel


private theorem part_17_1_13 : ∀ b, 13≤b → b<25 → R 17 1 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(20,15,14,101,94),(20,16,15,15,14),(20,17,16,15,14),(20,18,17,15,14),(19,19,18,166,157),(19,20,19,19,18),(19,21,20,19,18),(19,22,21,19,18),(19,23,22,19,18),(19,24,23,19,18),(19,25,24,19,18),(19,26,25,19,18)]
  decide +kernel


private theorem part_17_1_25 : ∀ b, 25≤b → b<37 → R 17 1 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(18,27,26,503,484),(18,28,27,27,26),(18,29,28,27,26),(18,30,29,27,26),(18,31,30,27,26),(18,32,31,27,26),(18,33,32,27,26),(18,34,33,27,26),(18,35,34,27,26),(18,36,35,27,26),(18,37,36,27,26),(18,38,37,27,26)]
  decide +kernel


private theorem part_17_1_37 : ∀ b, 37≤b → b<49 → R 17 1 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(18,39,38,27,26),(18,40,39,27,26),(18,41,40,27,26),(18,42,41,27,26),(18,43,42,27,26),(18,44,43,27,26),(18,45,44,27,26),(18,46,45,27,26),(18,47,46,27,26),(18,48,47,27,26),(18,49,48,27,26),(18,50,49,27,26)]
  decide +kernel


private theorem part_17_1_49 : ∀ b, 49≤b → b<50 → R 17 1 b := by
  apply checked_chunk cut (L:=49) (n:=1) [(18,101,99,27,26)]
  decide +kernel


include far in
private theorem run_17_1 : ∀ b, 0<b → R 17 1 b := by
  intro b hb
  by_cases h : 50≤b
  · exact far 17 1 50 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (part_17_1_1 cut) (part_17_1_13 cut)) (join_chunks (part_17_1_25 cut) (part_17_1_37 cut))) (part_17_1_49 cut)) b hb (by omega)


private theorem part_17_2_1 : ∀ b, 1≤b → b<13 → R 17 2 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(921,53,22,306,127),(172,129,71,20,11),(87,41,26,30,19),(60,55,38,29,20),(47,15,11,56,41),(40,17,13,38,29),(36,19,15,14,11),(33,21,17,26,21),(30,23,19,63,52),(29,25,21,6,5),(27,7,6,47,40),(26,15,13,36,31)]
  decide +kernel


private theorem part_17_2_13 : ∀ b, 13≤b → b<25 → R 17 2 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(25,8,7,54,47),(25,25,22,8,7),(24,9,8,17,15),(23,10,9,83,74),(23,10,9,19,17),(23,31,28,10,9),(22,11,10,21,19),(22,23,21,11,10),(22,47,43,11,10),(21,13,12,12,11),(21,13,12,12,11),(21,14,13,12,11)]
  decide +kernel


private theorem part_17_2_25 : ∀ b, 25≤b → b<37 → R 17 2 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(21,14,13,12,11),(21,43,40,12,11),(20,15,14,29,27),(20,16,15,15,14),(20,16,15,15,14),(20,17,16,15,14),(20,17,16,15,14),(20,18,17,15,14),(20,18,17,15,14),(20,55,52,15,14),(19,19,18,37,35),(19,20,19,19,18)]
  decide +kernel


private theorem part_17_2_37 : ∀ b, 37≤b → b<49 → R 17 2 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(19,20,19,19,18),(19,21,20,19,18),(19,21,20,19,18),(19,22,21,19,18),(19,22,21,19,18),(19,23,22,19,18),(19,23,22,19,18),(19,24,23,19,18),(19,24,23,19,18),(19,25,24,19,18),(19,25,24,19,18),(19,26,25,19,18)]
  decide +kernel


private theorem part_17_2_49 : ∀ b, 49≤b → b<61 → R 17 2 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(19,26,25,19,18),(19,79,76,19,18),(18,27,26,53,51),(18,28,27,27,26),(18,28,27,27,26),(18,29,28,27,26),(18,29,28,27,26),(18,30,29,27,26),(18,30,29,27,26),(18,31,30,27,26),(18,31,30,27,26),(18,32,31,27,26)]
  decide +kernel


private theorem part_17_2_61 : ∀ b, 61≤b → b<73 → R 17 2 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(18,32,31,27,26),(18,33,32,27,26),(18,33,32,27,26),(18,34,33,27,26),(18,34,33,27,26),(18,35,34,27,26),(18,35,34,27,26),(18,36,35,27,26),(18,36,35,27,26),(18,37,36,27,26),(18,37,36,27,26),(18,38,37,27,26)]
  decide +kernel


private theorem part_17_2_73 : ∀ b, 73≤b → b<85 → R 17 2 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(18,38,37,27,26),(18,39,38,27,26),(18,39,38,27,26),(18,40,39,27,26),(18,40,39,27,26),(18,41,40,27,26),(18,41,40,27,26),(18,42,41,27,26),(18,42,41,27,26),(18,43,42,27,26),(18,43,42,27,26),(18,44,43,27,26)]
  decide +kernel


private theorem part_17_2_85 : ∀ b, 85≤b → b<97 → R 17 2 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(18,44,43,27,26),(18,45,44,27,26),(18,45,44,27,26),(18,46,45,27,26),(18,46,45,27,26),(18,47,46,27,26),(18,47,46,27,26),(18,48,47,27,26),(18,48,47,27,26),(18,49,48,27,26),(18,49,48,27,26),(18,50,49,27,26)]
  decide +kernel


private theorem part_17_2_97 : ∀ b, 97≤b → b<100 → R 17 2 b := by
  apply checked_chunk cut (L:=97) (n:=3) [(18,50,49,27,26),(18,101,99,27,26),(17,1,1,152,149)]
  decide +kernel


include far in
private theorem run_17_2 : ∀ b, 0<b → R 17 2 b := by
  intro b hb
  by_cases h : 100≤b
  · exact far 17 2 100 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (part_17_2_1 cut) (part_17_2_13 cut)) (join_chunks (part_17_2_25 cut) (part_17_2_37 cut))) (join_chunks (join_chunks (part_17_2_49 cut) (part_17_2_61 cut)) (join_chunks (part_17_2_73 cut) (part_17_2_85 cut)))) (part_17_2_97 cut)) b hb (by omega)


private theorem part_17_3_1 : ∀ b, 1≤b → b<13 → R 17 3 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(6639,643,207,789,254),(545,19577,8803,109,49),(197,69,37,293,157),(113,127,76,112,67),(80,65,42,31,20),(63,79,54,22,15),(52,7,5,213,152),(46,23,17,19,14),(41,21,16,29,22),(38,9,7,31,24),(35,29,23,24,19),(33,21,17,36,29)]
  decide +kernel


private theorem part_17_3_13 : ∀ b, 13≤b → b<25 → R 17 3 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(31,11,9,137,112),(30,35,29,23,19),(29,25,21,6,5),(28,13,11,19,16),(27,7,6,27,23),(26,15,13,50,43),(26,15,13,22,19),(25,8,7,31,27),(25,25,22,8,7),(24,9,8,42,37),(24,9,8,17,15),(24,46,41,9,8)]
  decide +kernel


private theorem part_17_3_25 : ∀ b, 25≤b → b<37 → R 17 3 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(23,10,9,28,25),(23,10,9,19,17),(23,31,28,10,9),(22,11,10,52,47),(22,11,10,21,19),(22,23,21,11,10),(22,23,21,11,10),(22,71,65,11,10),(21,13,12,12,11),(21,13,12,12,11),(21,13,12,12,11),(21,14,13,12,11)]
  decide +kernel


private theorem part_17_3_37 : ∀ b, 37≤b → b<49 → R 17 3 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(21,14,13,12,11),(21,14,13,12,11),(21,43,40,12,11),(20,15,14,101,94),(20,15,14,29,27),(20,16,15,15,14),(20,16,15,15,14),(20,16,15,15,14),(20,17,16,15,14),(20,17,16,15,14),(20,17,16,15,14),(20,18,17,15,14)]
  decide +kernel


private theorem part_17_3_49 : ∀ b, 49≤b → b<61 → R 17 3 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(20,18,17,15,14),(20,18,17,15,14),(20,55,52,15,14),(19,19,18,166,157),(19,19,18,37,35),(19,20,19,19,18),(19,20,19,19,18),(19,20,19,19,18),(19,21,20,19,18),(19,21,20,19,18),(19,21,20,19,18),(19,22,21,19,18)]
  decide +kernel


private theorem part_17_3_61 : ∀ b, 61≤b → b<73 → R 17 3 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(19,22,21,19,18),(19,22,21,19,18),(19,23,22,19,18),(19,23,22,19,18),(19,23,22,19,18),(19,24,23,19,18),(19,24,23,19,18),(19,24,23,19,18),(19,25,24,19,18),(19,25,24,19,18),(19,25,24,19,18),(19,26,25,19,18)]
  decide +kernel


private theorem part_17_3_73 : ∀ b, 73≤b → b<85 → R 17 3 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(19,26,25,19,18),(19,26,25,19,18),(19,79,76,19,18),(18,27,26,503,484),(18,27,26,53,51),(18,28,27,27,26),(18,28,27,27,26),(18,28,27,27,26),(18,29,28,27,26),(18,29,28,27,26),(18,29,28,27,26),(18,30,29,27,26)]
  decide +kernel


private theorem part_17_3_85 : ∀ b, 85≤b → b<97 → R 17 3 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(18,30,29,27,26),(18,30,29,27,26),(18,31,30,27,26),(18,31,30,27,26),(18,31,30,27,26),(18,32,31,27,26),(18,32,31,27,26),(18,32,31,27,26),(18,33,32,27,26),(18,33,32,27,26),(18,33,32,27,26),(18,34,33,27,26)]
  decide +kernel


private theorem part_17_3_97 : ∀ b, 97≤b → b<109 → R 17 3 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(18,34,33,27,26),(18,34,33,27,26),(18,35,34,27,26),(18,35,34,27,26),(18,35,34,27,26),(18,36,35,27,26),(18,36,35,27,26),(18,36,35,27,26),(18,37,36,27,26),(18,37,36,27,26),(18,37,36,27,26),(18,38,37,27,26)]
  decide +kernel


private theorem part_17_3_109 : ∀ b, 109≤b → b<121 → R 17 3 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(18,38,37,27,26),(18,38,37,27,26),(18,39,38,27,26),(18,39,38,27,26),(18,39,38,27,26),(18,40,39,27,26),(18,40,39,27,26),(18,40,39,27,26),(18,41,40,27,26),(18,41,40,27,26),(18,41,40,27,26),(18,42,41,27,26)]
  decide +kernel


private theorem part_17_3_121 : ∀ b, 121≤b → b<133 → R 17 3 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(18,42,41,27,26),(18,42,41,27,26),(18,43,42,27,26),(18,43,42,27,26),(18,43,42,27,26),(18,44,43,27,26),(18,44,43,27,26),(18,44,43,27,26),(18,45,44,27,26),(18,45,44,27,26),(18,45,44,27,26),(18,46,45,27,26)]
  decide +kernel


private theorem part_17_3_133 : ∀ b, 133≤b → b<145 → R 17 3 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(18,46,45,27,26),(18,46,45,27,26),(18,47,46,27,26),(18,47,46,27,26),(18,47,46,27,26),(18,48,47,27,26),(18,48,47,27,26),(18,48,47,27,26),(18,49,48,27,26),(18,49,48,27,26),(18,49,48,27,26),(18,50,49,27,26)]
  decide +kernel


private theorem part_17_3_145 : ∀ b, 145≤b → b<149 → R 17 3 b := by
  apply checked_chunk cut (L:=145) (n:=4) [(18,50,49,27,26),(18,50,49,27,26),(18,101,99,27,26),(18,101,99,27,26)]
  decide +kernel


include far in
private theorem run_17_3 : ∀ b, 0<b → R 17 3 b := by
  intro b hb
  by_cases h : 149≤b
  · exact far 17 3 149 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (part_17_3_1 cut) (part_17_3_13 cut)) (join_chunks (part_17_3_25 cut) (part_17_3_37 cut))) (join_chunks (join_chunks (part_17_3_49 cut) (part_17_3_61 cut)) (join_chunks (part_17_3_73 cut) (part_17_3_85 cut)))) (join_chunks (join_chunks (join_chunks (part_17_3_97 cut) (part_17_3_109 cut)) (join_chunks (part_17_3_121 cut) (part_17_3_133 cut))) (part_17_3_145 cut))) b hb (by omega)


private theorem part_17_4_1 : ∀ b, 1≤b → b<13 → R 17 4 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(47632,3836,1009,2129,560),(1723,313,119,555,211),(447,293,136,209,97),(214,161,85,36,19),(134,64,37,45,26),(97,21,13,55,34),(77,23,15,43,28),(64,25,17,53,36),(56,27,19,37,26),(50,29,21,18,13),(45,31,23,27,20),(42,33,25,37,28)]
  decide +kernel


private theorem part_17_4_13 : ∀ b, 13≤b → b<25 → R 17 4 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(39,22,17,13,10),(37,37,29,23,18),(35,39,31,24,19),(33,21,17,46,37),(32,27,22,16,13),(31,17,14,11,9),(30,47,39,23,19),(29,25,21,6,5),(28,13,11,19,16),(28,20,17,13,11),(27,7,6,27,23),(27,577,496,7,6)]
  decide +kernel


private theorem part_17_4_25 : ∀ b, 25≤b → b<37 → R 17 4 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(26,15,13,22,19),(26,23,20,15,13),(25,8,7,31,27),(25,25,22,8,7),(24,9,8,92,81),(24,9,8,17,15),(24,9,8,17,15),(24,46,41,9,8),(23,10,9,28,25),(23,10,9,19,17),(23,10,9,19,17),(23,31,28,10,9)]
  decide +kernel


private theorem part_17_4_37 : ∀ b, 37≤b → b<49 → R 17 4 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(22,11,10,612,553),(22,11,10,21,19),(22,11,10,21,19),(22,23,21,11,10),(22,23,21,11,10),(22,35,32,11,10),(22,95,87,11,10),(21,13,12,12,11),(21,13,12,12,11),(21,13,12,12,11),(21,13,12,12,11),(21,14,13,12,11)]
  decide +kernel


private theorem part_17_4_49 : ∀ b, 49≤b → b<61 → R 17 4 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(21,14,13,12,11),(21,14,13,12,11),(21,14,13,12,11),(21,43,40,12,11),(21,72,67,12,11),(20,15,14,29,27),(20,15,14,29,27),(20,16,15,15,14),(20,16,15,15,14),(20,16,15,15,14),(20,16,15,15,14),(20,17,16,15,14)]
  decide +kernel


private theorem part_17_4_61 : ∀ b, 61≤b → b<73 → R 17 4 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(20,17,16,15,14),(20,17,16,15,14),(20,17,16,15,14),(20,18,17,15,14),(20,18,17,15,14),(20,18,17,15,14),(20,18,17,15,14),(20,55,52,15,14),(20,92,87,15,14),(19,19,18,37,35),(19,19,18,37,35),(19,20,19,19,18)]
  decide +kernel


private theorem part_17_4_73 : ∀ b, 73≤b → b<85 → R 17 4 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(19,20,19,19,18),(19,20,19,19,18),(19,20,19,19,18),(19,21,20,19,18),(19,21,20,19,18),(19,21,20,19,18),(19,21,20,19,18),(19,22,21,19,18),(19,22,21,19,18),(19,22,21,19,18),(19,22,21,19,18),(19,23,22,19,18)]
  decide +kernel


private theorem part_17_4_85 : ∀ b, 85≤b → b<97 → R 17 4 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(19,23,22,19,18),(19,23,22,19,18),(19,23,22,19,18),(19,24,23,19,18),(19,24,23,19,18),(19,24,23,19,18),(19,24,23,19,18),(19,25,24,19,18),(19,25,24,19,18),(19,25,24,19,18),(19,25,24,19,18),(19,26,25,19,18)]
  decide +kernel


private theorem part_17_4_97 : ∀ b, 97≤b → b<109 → R 17 4 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(19,26,25,19,18),(19,26,25,19,18),(19,26,25,19,18),(19,79,76,19,18),(19,132,127,19,18),(18,27,26,53,51),(18,27,26,53,51),(18,28,27,27,26),(18,28,27,27,26),(18,28,27,27,26),(18,28,27,27,26),(18,29,28,27,26)]
  decide +kernel


private theorem part_17_4_109 : ∀ b, 109≤b → b<121 → R 17 4 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(18,29,28,27,26),(18,29,28,27,26),(18,29,28,27,26),(18,30,29,27,26),(18,30,29,27,26),(18,30,29,27,26),(18,30,29,27,26),(18,31,30,27,26),(18,31,30,27,26),(18,31,30,27,26),(18,31,30,27,26),(18,32,31,27,26)]
  decide +kernel


private theorem part_17_4_121 : ∀ b, 121≤b → b<133 → R 17 4 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(18,32,31,27,26),(18,32,31,27,26),(18,32,31,27,26),(18,33,32,27,26),(18,33,32,27,26),(18,33,32,27,26),(18,33,32,27,26),(18,34,33,27,26),(18,34,33,27,26),(18,34,33,27,26),(18,34,33,27,26),(18,35,34,27,26)]
  decide +kernel


private theorem part_17_4_133 : ∀ b, 133≤b → b<145 → R 17 4 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(18,35,34,27,26),(18,35,34,27,26),(18,35,34,27,26),(18,36,35,27,26),(18,36,35,27,26),(18,36,35,27,26),(18,36,35,27,26),(18,37,36,27,26),(18,37,36,27,26),(18,37,36,27,26),(18,37,36,27,26),(18,38,37,27,26)]
  decide +kernel


private theorem part_17_4_145 : ∀ b, 145≤b → b<157 → R 17 4 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(18,38,37,27,26),(18,38,37,27,26),(18,38,37,27,26),(18,39,38,27,26),(18,39,38,27,26),(18,39,38,27,26),(18,39,38,27,26),(18,40,39,27,26),(18,40,39,27,26),(18,40,39,27,26),(18,40,39,27,26),(18,41,40,27,26)]
  decide +kernel


private theorem part_17_4_157 : ∀ b, 157≤b → b<169 → R 17 4 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(18,41,40,27,26),(18,41,40,27,26),(18,41,40,27,26),(18,42,41,27,26),(18,42,41,27,26),(18,42,41,27,26),(18,42,41,27,26),(18,43,42,27,26),(18,43,42,27,26),(18,43,42,27,26),(18,43,42,27,26),(18,44,43,27,26)]
  decide +kernel


private theorem part_17_4_169 : ∀ b, 169≤b → b<181 → R 17 4 b := by
  apply checked_chunk cut (L:=169) (n:=12) [(18,44,43,27,26),(18,44,43,27,26),(18,44,43,27,26),(18,45,44,27,26),(18,45,44,27,26),(18,45,44,27,26),(18,45,44,27,26),(18,46,45,27,26),(18,46,45,27,26),(18,46,45,27,26),(18,46,45,27,26),(18,47,46,27,26)]
  decide +kernel


private theorem part_17_4_181 : ∀ b, 181≤b → b<193 → R 17 4 b := by
  apply checked_chunk cut (L:=181) (n:=12) [(18,47,46,27,26),(18,47,46,27,26),(18,47,46,27,26),(18,48,47,27,26),(18,48,47,27,26),(18,48,47,27,26),(18,48,47,27,26),(18,49,48,27,26),(18,49,48,27,26),(18,49,48,27,26),(18,49,48,27,26),(18,50,49,27,26)]
  decide +kernel


private theorem part_17_4_193 : ∀ b, 193≤b → b<199 → R 17 4 b := by
  apply checked_chunk cut (L:=193) (n:=6) [(18,50,49,27,26),(18,50,49,27,26),(18,50,49,27,26),(18,101,99,27,26),(18,101,99,27,26),(17,1,1,253,248)]
  decide +kernel


include far in
private theorem run_17_4 : ∀ b, 0<b → R 17 4 b := by
  intro b hb
  by_cases h : 199≤b
  · exact far 17 4 199 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (part_17_4_1 cut) (part_17_4_13 cut)) (join_chunks (part_17_4_25 cut) (part_17_4_37 cut))) (join_chunks (join_chunks (part_17_4_49 cut) (part_17_4_61 cut)) (join_chunks (part_17_4_73 cut) (part_17_4_85 cut)))) (join_chunks (join_chunks (join_chunks (part_17_4_97 cut) (part_17_4_109 cut)) (join_chunks (part_17_4_121 cut) (part_17_4_133 cut))) (join_chunks (join_chunks (part_17_4_145 cut) (part_17_4_157 cut)) (join_chunks (part_17_4_169 cut) (part_17_4_181 cut))))) (part_17_4_193 cut)) b hb (by omega)


private theorem part_19_1_1 : ∀ b, 1≤b → b<13 → R 19 1 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(153,94,55,53,31),(63,31,22,24,17),(44,9,7,31,24),(36,11,9,38,31),(32,13,11,32,27),(29,15,13,82,71),(28,17,15,8,7),(26,10,9,47,42),(25,11,10,52,47),(25,23,21,11,10),(24,13,12,12,11),(24,27,25,12,11)]
  decide +kernel


private theorem part_19_1_13 : ∀ b, 13≤b → b<25 → R 19 1 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(23,15,14,14,13),(23,16,15,14,13),(22,17,16,115,108),(22,18,17,17,16),(22,19,18,17,16),(22,20,19,17,16),(22,21,20,17,16),(21,22,21,64,61),(21,23,22,22,21),(21,24,23,22,21),(21,25,24,22,21),(21,26,25,22,21)]
  decide +kernel


private theorem part_19_1_25 : ∀ b, 25≤b → b<37 → R 19 1 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(21,27,26,22,21),(21,28,27,22,21),(21,29,28,22,21),(21,30,29,22,21),(20,31,30,213,206),(20,32,31,31,30),(20,33,32,31,30),(20,34,33,31,30),(20,35,34,31,30),(20,36,35,31,30),(20,37,36,31,30),(20,38,37,31,30)]
  decide +kernel


private theorem part_19_1_37 : ∀ b, 37≤b → b<49 → R 19 1 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(20,39,38,31,30),(20,40,39,31,30),(20,41,40,31,30),(20,42,41,31,30),(20,43,42,31,30),(20,44,43,31,30),(20,45,44,31,30),(20,46,45,31,30),(20,47,46,31,30),(20,48,47,31,30),(20,49,48,31,30),(20,50,49,31,30)]
  decide +kernel


private theorem part_19_1_49 : ∀ b, 49≤b → b<58 → R 19 1 b := by
  apply checked_chunk cut (L:=49) (n:=9) [(20,51,50,31,30),(20,52,51,31,30),(20,53,52,31,30),(20,54,53,31,30),(20,55,54,31,30),(20,56,55,31,30),(20,57,56,31,30),(20,58,57,31,30),(19,1,1,409,402)]
  decide +kernel


include far in
private theorem run_19_1 : ∀ b, 0<b → R 19 1 b := by
  intro b hb
  by_cases h : 58≤b
  · exact far 19 1 58 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (part_19_1_1 cut) (part_19_1_13 cut)) (join_chunks (part_19_1_25 cut) (part_19_1_37 cut))) (part_19_1_49 cut)) b hb (by omega)


private theorem part_19_2_1 : ∀ b, 1≤b → b<13 → R 19 2 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(1205,359,149,200,83),(210,89,49,149,82),(104,71,45,30,19),(70,13,9,152,105),(55,15,11,41,30),(47,17,13,21,16),(41,19,15,33,26),(38,152,123,26,21),(35,23,19,17,14),(33,19,16,31,26),(31,7,6,20,17),(30,22,19,36,31)]
  decide +kernel


private theorem part_19_2_13 : ∀ b, 13≤b → b<25 → R 19 2 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(29,31,27,15,13),(28,17,15,8,7),(27,9,8,26,23),(27,28,25,9,8),(26,10,9,19,17),(26,31,28,10,9),(25,11,10,21,19),(25,23,21,11,10),(24,12,11,176,161),(24,13,12,12,11),(24,13,12,12,11),(24,27,25,12,11)]
  decide +kernel


private theorem part_19_2_25 : ∀ b, 25≤b → b<37 → R 19 2 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(23,14,13,41,38),(23,15,14,14,13),(23,15,14,14,13),(23,16,15,14,13),(23,16,15,14,13),(23,49,46,14,13),(22,17,16,33,31),(22,18,17,17,16),(22,18,17,17,16),(22,19,18,17,16),(22,19,18,17,16),(22,20,19,17,16)]
  decide +kernel


private theorem part_19_2_37 : ∀ b, 37≤b → b<49 → R 19 2 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(22,20,19,17,16),(22,21,20,17,16),(22,21,20,17,16),(21,22,21,106,101),(21,22,21,43,41),(21,23,22,22,21),(21,23,22,22,21),(21,24,23,22,21),(21,24,23,22,21),(21,25,24,22,21),(21,25,24,22,21),(21,26,25,22,21)]
  decide +kernel


private theorem part_19_2_49 : ∀ b, 49≤b → b<61 → R 19 2 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(21,26,25,22,21),(21,27,26,22,21),(21,27,26,22,21),(21,28,27,22,21),(21,28,27,22,21),(21,29,28,22,21),(21,29,28,22,21),(21,30,29,22,21),(21,30,29,22,21),(21,91,88,22,21),(20,31,30,61,59),(20,32,31,31,30)]
  decide +kernel


private theorem part_19_2_61 : ∀ b, 61≤b → b<73 → R 19 2 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(20,32,31,31,30),(20,33,32,31,30),(20,33,32,31,30),(20,34,33,31,30),(20,34,33,31,30),(20,35,34,31,30),(20,35,34,31,30),(20,36,35,31,30),(20,36,35,31,30),(20,37,36,31,30),(20,37,36,31,30),(20,38,37,31,30)]
  decide +kernel


private theorem part_19_2_73 : ∀ b, 73≤b → b<85 → R 19 2 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(20,38,37,31,30),(20,39,38,31,30),(20,39,38,31,30),(20,40,39,31,30),(20,40,39,31,30),(20,41,40,31,30),(20,41,40,31,30),(20,42,41,31,30),(20,42,41,31,30),(20,43,42,31,30),(20,43,42,31,30),(20,44,43,31,30)]
  decide +kernel


private theorem part_19_2_85 : ∀ b, 85≤b → b<97 → R 19 2 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(20,44,43,31,30),(20,45,44,31,30),(20,45,44,31,30),(20,46,45,31,30),(20,46,45,31,30),(20,47,46,31,30),(20,47,46,31,30),(20,48,47,31,30),(20,48,47,31,30),(20,49,48,31,30),(20,49,48,31,30),(20,50,49,31,30)]
  decide +kernel


private theorem part_19_2_97 : ∀ b, 97≤b → b<109 → R 19 2 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(20,50,49,31,30),(20,51,50,31,30),(20,51,50,31,30),(20,52,51,31,30),(20,52,51,31,30),(20,53,52,31,30),(20,53,52,31,30),(20,54,53,31,30),(20,54,53,31,30),(20,55,54,31,30),(20,55,54,31,30),(20,56,55,31,30)]
  decide +kernel


private theorem part_19_2_109 : ∀ b, 109≤b → b<115 → R 19 2 b := by
  apply checked_chunk cut (L:=109) (n:=6) [(20,56,55,31,30),(20,57,56,31,30),(20,57,56,31,30),(20,58,57,31,30),(20,58,57,31,30),(20,175,172,31,30)]
  decide +kernel


include far in
private theorem run_19_2 : ∀ b, 0<b → R 19 2 b := by
  intro b hb
  by_cases h : 115≤b
  · exact far 19 2 115 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (part_19_2_1 cut) (part_19_2_13 cut)) (join_chunks (part_19_2_25 cut) (part_19_2_37 cut))) (join_chunks (join_chunks (part_19_2_49 cut) (part_19_2_61 cut)) (join_chunks (part_19_2_73 cut) (part_19_2_85 cut)))) (join_chunks (part_19_2_97 cut) (part_19_2_109 cut))) b hb (by omega)


private theorem part_19_3_1 : ∀ b, 1≤b → b<13 → R 19 3 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(9379,643,207,789,254),(697,149,67,725,326),(243,125,67,28,15),(137,127,76,87,52),(95,65,42,31,20),(74,79,54,41,28),(61,7,5,171,122),(53,23,17,65,48),(48,25,19,29,22),(44,9,7,31,24),(40,29,23,169,134),(38,26,21,36,29)]
  decide +kernel


private theorem part_19_3_13 : ∀ b, 13≤b → b<25 → R 19 3 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(36,11,9,38,31),(34,6,5,99,82),(33,19,16,43,36),(32,13,11,32,27),(31,7,6,20,17),(30,22,19,50,43),(29,15,13,82,71),(29,47,41,15,13),(28,17,15,8,7),(28,17,15,8,7),(27,9,8,26,23),(27,28,25,9,8)]
  decide +kernel


private theorem part_19_3_25 : ∀ b, 25≤b → b<37 → R 19 3 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(26,10,9,47,42),(26,10,9,19,17),(26,31,28,10,9),(25,11,10,52,47),(25,11,10,21,19),(25,23,21,11,10),(25,23,21,11,10),(24,12,11,47,43),(24,13,12,12,11),(24,13,12,12,11),(24,13,12,12,11),(24,27,25,12,11)]
  decide +kernel


private theorem part_19_3_37 : ∀ b, 37≤b → b<49 → R 19 3 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(24,27,25,12,11),(23,14,13,41,38),(23,15,14,14,13),(23,15,14,14,13),(23,15,14,14,13),(23,16,15,14,13),(23,16,15,14,13),(23,16,15,14,13),(23,49,46,14,13),(22,17,16,115,108),(22,17,16,33,31),(22,18,17,17,16)]
  decide +kernel


private theorem part_19_3_49 : ∀ b, 49≤b → b<61 → R 19 3 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(22,18,17,17,16),(22,18,17,17,16),(22,19,18,17,16),(22,19,18,17,16),(22,19,18,17,16),(22,20,19,17,16),(22,20,19,17,16),(22,20,19,17,16),(22,21,20,17,16),(22,21,20,17,16),(22,21,20,17,16),(21,22,21,148,141)]
  decide +kernel


private theorem part_19_3_61 : ∀ b, 61≤b → b<73 → R 19 3 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(21,22,21,64,61),(21,22,21,43,41),(21,23,22,22,21),(21,23,22,22,21),(21,23,22,22,21),(21,24,23,22,21),(21,24,23,22,21),(21,24,23,22,21),(21,25,24,22,21),(21,25,24,22,21),(21,25,24,22,21),(21,26,25,22,21)]
  decide +kernel


private theorem part_19_3_73 : ∀ b, 73≤b → b<85 → R 19 3 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(21,26,25,22,21),(21,26,25,22,21),(21,27,26,22,21),(21,27,26,22,21),(21,27,26,22,21),(21,28,27,22,21),(21,28,27,22,21),(21,28,27,22,21),(21,29,28,22,21),(21,29,28,22,21),(21,29,28,22,21),(21,30,29,22,21)]
  decide +kernel


private theorem part_19_3_85 : ∀ b, 85≤b → b<97 → R 19 3 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(21,30,29,22,21),(21,30,29,22,21),(21,91,88,22,21),(20,31,30,213,206),(20,31,30,61,59),(20,32,31,31,30),(20,32,31,31,30),(20,32,31,31,30),(20,33,32,31,30),(20,33,32,31,30),(20,33,32,31,30),(20,34,33,31,30)]
  decide +kernel


private theorem part_19_3_97 : ∀ b, 97≤b → b<109 → R 19 3 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(20,34,33,31,30),(20,34,33,31,30),(20,35,34,31,30),(20,35,34,31,30),(20,35,34,31,30),(20,36,35,31,30),(20,36,35,31,30),(20,36,35,31,30),(20,37,36,31,30),(20,37,36,31,30),(20,37,36,31,30),(20,38,37,31,30)]
  decide +kernel


private theorem part_19_3_109 : ∀ b, 109≤b → b<121 → R 19 3 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(20,38,37,31,30),(20,38,37,31,30),(20,39,38,31,30),(20,39,38,31,30),(20,39,38,31,30),(20,40,39,31,30),(20,40,39,31,30),(20,40,39,31,30),(20,41,40,31,30),(20,41,40,31,30),(20,41,40,31,30),(20,42,41,31,30)]
  decide +kernel


private theorem part_19_3_121 : ∀ b, 121≤b → b<133 → R 19 3 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(20,42,41,31,30),(20,42,41,31,30),(20,43,42,31,30),(20,43,42,31,30),(20,43,42,31,30),(20,44,43,31,30),(20,44,43,31,30),(20,44,43,31,30),(20,45,44,31,30),(20,45,44,31,30),(20,45,44,31,30),(20,46,45,31,30)]
  decide +kernel


private theorem part_19_3_133 : ∀ b, 133≤b → b<145 → R 19 3 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(20,46,45,31,30),(20,46,45,31,30),(20,47,46,31,30),(20,47,46,31,30),(20,47,46,31,30),(20,48,47,31,30),(20,48,47,31,30),(20,48,47,31,30),(20,49,48,31,30),(20,49,48,31,30),(20,49,48,31,30),(20,50,49,31,30)]
  decide +kernel


private theorem part_19_3_145 : ∀ b, 145≤b → b<157 → R 19 3 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(20,50,49,31,30),(20,50,49,31,30),(20,51,50,31,30),(20,51,50,31,30),(20,51,50,31,30),(20,52,51,31,30),(20,52,51,31,30),(20,52,51,31,30),(20,53,52,31,30),(20,53,52,31,30),(20,53,52,31,30),(20,54,53,31,30)]
  decide +kernel


private theorem part_19_3_157 : ∀ b, 157≤b → b<169 → R 19 3 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(20,54,53,31,30),(20,54,53,31,30),(20,55,54,31,30),(20,55,54,31,30),(20,55,54,31,30),(20,56,55,31,30),(20,56,55,31,30),(20,56,55,31,30),(20,57,56,31,30),(20,57,56,31,30),(20,57,56,31,30),(20,58,57,31,30)]
  decide +kernel


private theorem part_19_3_169 : ∀ b, 169≤b → b<173 → R 19 3 b := by
  apply checked_chunk cut (L:=169) (n:=4) [(20,58,57,31,30),(20,58,57,31,30),(20,175,172,31,30),(19,1,1,409,402)]
  decide +kernel


include far in
private theorem run_19_3 : ∀ b, 0<b → R 19 3 b := by
  intro b hb
  by_cases h : 173≤b
  · exact far 19 3 173 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (part_19_3_1 cut) (part_19_3_13 cut)) (join_chunks (part_19_3_25 cut) (part_19_3_37 cut))) (join_chunks (join_chunks (part_19_3_49 cut) (part_19_3_61 cut)) (join_chunks (part_19_3_73 cut) (part_19_3_85 cut)))) (join_chunks (join_chunks (join_chunks (part_19_3_97 cut) (part_19_3_109 cut)) (join_chunks (part_19_3_121 cut) (part_19_3_133 cut))) (join_chunks (join_chunks (part_19_3_145 cut) (part_19_3_157 cut)) (part_19_3_169 cut)))) b hb (by omega)


private theorem part_19_4_1 : ∀ b, 1≤b → b<13 → R 19 4 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(72701,1707,449,5965,1569),(2309,313,119,555,211),(568,293,136,265,123),(264,125,66,36,19),(163,109,63,45,26),(117,317,196,34,21),(91,23,15,66,43),(76,103,70,28,19),(65,27,19,64,45),(58,29,21,18,13),(52,31,23,120,89),(48,25,19,37,28)]
  decide +kernel


private theorem part_19_4_13 : ∀ b, 13≤b → b<25 → R 19 4 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(45,22,17,13,10),(42,14,11,60,47),(40,39,31,29,23),(38,26,21,46,37),(37,27,22,16,13),(35,17,14,73,60),(34,6,5,35,29),(33,19,16,55,46),(32,13,11,70,59),(32,53,45,13,11),(31,7,6,20,17),(30,22,19,64,55)]
  decide +kernel


private theorem part_19_4_25 : ∀ b, 25≤b → b<37 → R 19 4 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(30,37,32,22,19),(29,23,20,15,13),(29,63,55,15,13),(28,17,15,8,7),(28,17,15,8,7),(27,9,8,43,38),(27,9,8,26,23),(27,28,25,9,8),(27,75,67,9,8),(26,10,9,19,17),(26,10,9,19,17),(26,31,28,10,9)]
  decide +kernel


private theorem part_19_4_37 : ∀ b, 37≤b → b<49 → R 19 4 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(26,83,75,10,9),(25,11,10,21,19),(25,11,10,21,19),(25,23,21,11,10),(25,23,21,11,10),(25,35,32,11,10),(24,12,11,47,43),(24,13,12,12,11),(24,13,12,12,11),(24,13,12,12,11),(24,13,12,12,11),(24,27,25,12,11)]
  decide +kernel


private theorem part_19_4_49 : ∀ b, 49≤b → b<61 → R 19 4 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(24,27,25,12,11),(23,14,13,177,164),(23,14,13,41,38),(23,15,14,14,13),(23,15,14,14,13),(23,15,14,14,13),(23,15,14,14,13),(23,16,15,14,13),(23,16,15,14,13),(23,16,15,14,13),(23,16,15,14,13),(23,49,46,14,13)]
  decide +kernel


private theorem part_19_4_61 : ∀ b, 61≤b → b<73 → R 19 4 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(23,82,77,14,13),(22,17,16,33,31),(22,17,16,33,31),(22,18,17,17,16),(22,18,17,17,16),(22,18,17,17,16),(22,18,17,17,16),(22,19,18,17,16),(22,19,18,17,16),(22,19,18,17,16),(22,19,18,17,16),(22,20,19,17,16)]
  decide +kernel


private theorem part_19_4_73 : ∀ b, 73≤b → b<85 → R 19 4 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(22,20,19,17,16),(22,20,19,17,16),(22,20,19,17,16),(22,21,20,17,16),(22,21,20,17,16),(22,21,20,17,16),(22,21,20,17,16),(21,22,21,190,181),(21,22,21,64,61),(21,22,21,43,41),(21,22,21,43,41),(21,23,22,22,21)]
  decide +kernel


private theorem part_19_4_85 : ∀ b, 85≤b → b<97 → R 19 4 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(21,23,22,22,21),(21,23,22,22,21),(21,23,22,22,21),(21,24,23,22,21),(21,24,23,22,21),(21,24,23,22,21),(21,24,23,22,21),(21,25,24,22,21),(21,25,24,22,21),(21,25,24,22,21),(21,25,24,22,21),(21,26,25,22,21)]
  decide +kernel


private theorem part_19_4_97 : ∀ b, 97≤b → b<109 → R 19 4 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(21,26,25,22,21),(21,26,25,22,21),(21,26,25,22,21),(21,27,26,22,21),(21,27,26,22,21),(21,27,26,22,21),(21,27,26,22,21),(21,28,27,22,21),(21,28,27,22,21),(21,28,27,22,21),(21,28,27,22,21),(21,29,28,22,21)]
  decide +kernel


private theorem part_19_4_109 : ∀ b, 109≤b → b<121 → R 19 4 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(21,29,28,22,21),(21,29,28,22,21),(21,29,28,22,21),(21,30,29,22,21),(21,30,29,22,21),(21,30,29,22,21),(21,30,29,22,21),(21,91,88,22,21),(21,152,147,22,21),(20,31,30,61,59),(20,31,30,61,59),(20,32,31,31,30)]
  decide +kernel


private theorem part_19_4_121 : ∀ b, 121≤b → b<133 → R 19 4 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(20,32,31,31,30),(20,32,31,31,30),(20,32,31,31,30),(20,33,32,31,30),(20,33,32,31,30),(20,33,32,31,30),(20,33,32,31,30),(20,34,33,31,30),(20,34,33,31,30),(20,34,33,31,30),(20,34,33,31,30),(20,35,34,31,30)]
  decide +kernel


private theorem part_19_4_133 : ∀ b, 133≤b → b<145 → R 19 4 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(20,35,34,31,30),(20,35,34,31,30),(20,35,34,31,30),(20,36,35,31,30),(20,36,35,31,30),(20,36,35,31,30),(20,36,35,31,30),(20,37,36,31,30),(20,37,36,31,30),(20,37,36,31,30),(20,37,36,31,30),(20,38,37,31,30)]
  decide +kernel


private theorem part_19_4_145 : ∀ b, 145≤b → b<157 → R 19 4 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(20,38,37,31,30),(20,38,37,31,30),(20,38,37,31,30),(20,39,38,31,30),(20,39,38,31,30),(20,39,38,31,30),(20,39,38,31,30),(20,40,39,31,30),(20,40,39,31,30),(20,40,39,31,30),(20,40,39,31,30),(20,41,40,31,30)]
  decide +kernel


private theorem part_19_4_157 : ∀ b, 157≤b → b<169 → R 19 4 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(20,41,40,31,30),(20,41,40,31,30),(20,41,40,31,30),(20,42,41,31,30),(20,42,41,31,30),(20,42,41,31,30),(20,42,41,31,30),(20,43,42,31,30),(20,43,42,31,30),(20,43,42,31,30),(20,43,42,31,30),(20,44,43,31,30)]
  decide +kernel


private theorem part_19_4_169 : ∀ b, 169≤b → b<181 → R 19 4 b := by
  apply checked_chunk cut (L:=169) (n:=12) [(20,44,43,31,30),(20,44,43,31,30),(20,44,43,31,30),(20,45,44,31,30),(20,45,44,31,30),(20,45,44,31,30),(20,45,44,31,30),(20,46,45,31,30),(20,46,45,31,30),(20,46,45,31,30),(20,46,45,31,30),(20,47,46,31,30)]
  decide +kernel


private theorem part_19_4_181 : ∀ b, 181≤b → b<193 → R 19 4 b := by
  apply checked_chunk cut (L:=181) (n:=12) [(20,47,46,31,30),(20,47,46,31,30),(20,47,46,31,30),(20,48,47,31,30),(20,48,47,31,30),(20,48,47,31,30),(20,48,47,31,30),(20,49,48,31,30),(20,49,48,31,30),(20,49,48,31,30),(20,49,48,31,30),(20,50,49,31,30)]
  decide +kernel


private theorem part_19_4_193 : ∀ b, 193≤b → b<205 → R 19 4 b := by
  apply checked_chunk cut (L:=193) (n:=12) [(20,50,49,31,30),(20,50,49,31,30),(20,50,49,31,30),(20,51,50,31,30),(20,51,50,31,30),(20,51,50,31,30),(20,51,50,31,30),(20,52,51,31,30),(20,52,51,31,30),(20,52,51,31,30),(20,52,51,31,30),(20,53,52,31,30)]
  decide +kernel


private theorem part_19_4_205 : ∀ b, 205≤b → b<217 → R 19 4 b := by
  apply checked_chunk cut (L:=205) (n:=12) [(20,53,52,31,30),(20,53,52,31,30),(20,53,52,31,30),(20,54,53,31,30),(20,54,53,31,30),(20,54,53,31,30),(20,54,53,31,30),(20,55,54,31,30),(20,55,54,31,30),(20,55,54,31,30),(20,55,54,31,30),(20,56,55,31,30)]
  decide +kernel


private theorem part_19_4_217 : ∀ b, 217≤b → b<229 → R 19 4 b := by
  apply checked_chunk cut (L:=217) (n:=12) [(20,56,55,31,30),(20,56,55,31,30),(20,56,55,31,30),(20,57,56,31,30),(20,57,56,31,30),(20,57,56,31,30),(20,57,56,31,30),(20,58,57,31,30),(20,58,57,31,30),(20,58,57,31,30),(20,58,57,31,30),(20,175,172,31,30)]
  decide +kernel


private theorem part_19_4_229 : ∀ b, 229≤b → b<230 → R 19 4 b := by
  apply checked_chunk cut (L:=229) (n:=1) [(20,292,287,31,30)]
  decide +kernel


include far in
private theorem run_19_4 : ∀ b, 0<b → R 19 4 b := by
  intro b hb
  by_cases h : 230≤b
  · exact far 19 4 230 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (part_19_4_1 cut) (part_19_4_13 cut)) (join_chunks (part_19_4_25 cut) (part_19_4_37 cut))) (join_chunks (join_chunks (part_19_4_49 cut) (part_19_4_61 cut)) (join_chunks (part_19_4_73 cut) (part_19_4_85 cut)))) (join_chunks (join_chunks (join_chunks (part_19_4_97 cut) (part_19_4_109 cut)) (join_chunks (part_19_4_121 cut) (part_19_4_133 cut))) (join_chunks (join_chunks (part_19_4_145 cut) (part_19_4_157 cut)) (join_chunks (part_19_4_169 cut) (part_19_4_181 cut))))) (join_chunks (join_chunks (part_19_4_193 cut) (part_19_4_205 cut)) (join_chunks (part_19_4_217 cut) (part_19_4_229 cut)))) b hb (by omega)


private theorem part_23_1_1 : ∀ b, 1≤b → b<13 → R 23 1 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(212,94,55,53,31),(83,210,149,24,17),(56,9,7,156,121),(46,11,9,27,22),(40,13,11,45,38),(37,15,13,22,19),(34,9,8,144,127),(33,19,17,28,25),(32,325,294,10,9),(31,23,21,11,10),(30,25,23,12,11),(29,14,13,13,12)]
  decide +kernel


private theorem part_23_1_13 : ∀ b, 13≤b → b<25 → R 23 1 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(29,29,27,13,12),(28,16,15,15,14),(28,33,31,15,14),(27,18,17,17,16),(27,19,18,17,16),(27,20,19,17,16),(27,41,39,17,16),(26,22,21,21,20),(26,23,22,21,20),(26,24,23,21,20),(26,25,24,21,20),(26,26,25,21,20)]
  decide +kernel


private theorem part_23_1_25 : ∀ b, 25≤b → b<37 → R 23 1 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(26,53,51,21,20),(25,28,27,27,26),(25,29,28,27,26),(25,30,29,27,26),(25,31,30,27,26),(25,32,31,27,26),(25,33,32,27,26),(25,34,33,27,26),(25,35,34,27,26),(25,36,35,27,26),(25,37,36,27,26),(25,38,37,27,26)]
  decide +kernel


private theorem part_23_1_37 : ∀ b, 37≤b → b<49 → R 23 1 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(25,77,75,27,26),(24,40,39,39,38),(24,41,40,39,38),(24,42,41,39,38),(24,43,42,39,38),(24,44,43,39,38),(24,45,44,39,38),(24,46,45,39,38),(24,47,46,39,38),(24,48,47,39,38),(24,49,48,39,38),(24,50,49,39,38)]
  decide +kernel


private theorem part_23_1_49 : ∀ b, 49≤b → b<61 → R 23 1 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(24,51,50,39,38),(24,52,51,39,38),(24,53,52,39,38),(24,54,53,39,38),(24,55,54,39,38),(24,56,55,39,38),(24,57,56,39,38),(24,58,57,39,38),(24,59,58,39,38),(24,60,59,39,38),(24,61,60,39,38),(24,62,61,39,38)]
  decide +kernel


private theorem part_23_1_61 : ∀ b, 61≤b → b<73 → R 23 1 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(24,63,62,39,38),(24,64,63,39,38),(24,65,64,39,38),(24,66,65,39,38),(24,67,66,39,38),(24,68,67,39,38),(24,69,68,39,38),(24,70,69,39,38),(24,71,70,39,38),(24,72,71,39,38),(24,73,72,39,38),(24,74,73,39,38)]
  decide +kernel


private theorem part_23_1_73 : ∀ b, 73≤b → b<74 → R 23 1 b := by
  apply checked_chunk cut (L:=73) (n:=1) [(24,149,147,39,38)]
  decide +kernel


include far in
private theorem run_23_1 : ∀ b, 0<b → R 23 1 b := by
  intro b hb
  by_cases h : 74≤b
  · exact far 23 1 74 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (part_23_1_1 cut) (part_23_1_13 cut)) (join_chunks (part_23_1_25 cut) (part_23_1_37 cut))) (join_chunks (join_chunks (part_23_1_49 cut) (part_23_1_61 cut)) (part_23_1_73 cut))) b hb (by omega)


private theorem part_23_2_1 : ∀ b, 1≤b → b<13 → R 23 2 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(1909,359,149,306,127),(298,278,153,149,82),(140,41,26,101,64),(93,55,38,42,29),(72,86,63,41,30),(60,17,13,38,29),(53,19,15,33,26),(48,21,17,26,21),(44,23,19,40,33),(41,19,16,56,47),(39,27,23,20,17),(38,297,256,7,6)]
  decide +kernel


private theorem part_23_2_13 : ∀ b, 13≤b → b<25 → R 23 2 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(36,31,27,23,20),(35,25,22,8,7),(34,9,8,17,15),(33,19,17,46,41),(32,10,9,68,61),(32,31,28,10,9),(31,11,10,21,19),(31,23,21,11,10),(30,12,11,35,32),(30,25,23,12,11),(30,51,47,12,11),(29,14,13,13,12)]
  decide +kernel


private theorem part_23_2_25 : ∀ b, 25≤b → b<37 → R 23 2 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(29,14,13,13,12),(29,29,27,13,12),(28,15,14,44,41),(28,16,15,15,14),(28,16,15,15,14),(28,33,31,15,14),(28,67,63,15,14),(27,18,17,17,16),(27,18,17,17,16),(27,19,18,17,16),(27,19,18,17,16),(27,20,19,17,16)]
  decide +kernel


private theorem part_23_2_37 : ∀ b, 37≤b → b<49 → R 23 2 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(27,20,19,17,16),(27,41,39,17,16),(26,21,20,62,59),(26,22,21,21,20),(26,22,21,21,20),(26,23,22,21,20),(26,23,22,21,20),(26,24,23,21,20),(26,24,23,21,20),(26,25,24,21,20),(26,25,24,21,20),(26,26,25,21,20)]
  decide +kernel


private theorem part_23_2_49 : ∀ b, 49≤b → b<61 → R 23 2 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(26,26,25,21,20),(26,53,51,21,20),(25,27,26,80,77),(25,28,27,27,26),(25,28,27,27,26),(25,29,28,27,26),(25,29,28,27,26),(25,30,29,27,26),(25,30,29,27,26),(25,31,30,27,26),(25,31,30,27,26),(25,32,31,27,26)]
  decide +kernel


private theorem part_23_2_61 : ∀ b, 61≤b → b<73 → R 23 2 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(25,32,31,27,26),(25,33,32,27,26),(25,33,32,27,26),(25,34,33,27,26),(25,34,33,27,26),(25,35,34,27,26),(25,35,34,27,26),(25,36,35,27,26),(25,36,35,27,26),(25,37,36,27,26),(25,37,36,27,26),(25,38,37,27,26)]
  decide +kernel


private theorem part_23_2_73 : ∀ b, 73≤b → b<85 → R 23 2 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(25,38,37,27,26),(25,77,75,27,26),(24,39,38,116,113),(24,40,39,39,38),(24,40,39,39,38),(24,41,40,39,38),(24,41,40,39,38),(24,42,41,39,38),(24,42,41,39,38),(24,43,42,39,38),(24,43,42,39,38),(24,44,43,39,38)]
  decide +kernel


private theorem part_23_2_85 : ∀ b, 85≤b → b<97 → R 23 2 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(24,44,43,39,38),(24,45,44,39,38),(24,45,44,39,38),(24,46,45,39,38),(24,46,45,39,38),(24,47,46,39,38),(24,47,46,39,38),(24,48,47,39,38),(24,48,47,39,38),(24,49,48,39,38),(24,49,48,39,38),(24,50,49,39,38)]
  decide +kernel


private theorem part_23_2_97 : ∀ b, 97≤b → b<109 → R 23 2 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(24,50,49,39,38),(24,51,50,39,38),(24,51,50,39,38),(24,52,51,39,38),(24,52,51,39,38),(24,53,52,39,38),(24,53,52,39,38),(24,54,53,39,38),(24,54,53,39,38),(24,55,54,39,38),(24,55,54,39,38),(24,56,55,39,38)]
  decide +kernel


private theorem part_23_2_109 : ∀ b, 109≤b → b<121 → R 23 2 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(24,56,55,39,38),(24,57,56,39,38),(24,57,56,39,38),(24,58,57,39,38),(24,58,57,39,38),(24,59,58,39,38),(24,59,58,39,38),(24,60,59,39,38),(24,60,59,39,38),(24,61,60,39,38),(24,61,60,39,38),(24,62,61,39,38)]
  decide +kernel


private theorem part_23_2_121 : ∀ b, 121≤b → b<133 → R 23 2 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(24,62,61,39,38),(24,63,62,39,38),(24,63,62,39,38),(24,64,63,39,38),(24,64,63,39,38),(24,65,64,39,38),(24,65,64,39,38),(24,66,65,39,38),(24,66,65,39,38),(24,67,66,39,38),(24,67,66,39,38),(24,68,67,39,38)]
  decide +kernel


private theorem part_23_2_133 : ∀ b, 133≤b → b<145 → R 23 2 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(24,68,67,39,38),(24,69,68,39,38),(24,69,68,39,38),(24,70,69,39,38),(24,70,69,39,38),(24,71,70,39,38),(24,71,70,39,38),(24,72,71,39,38),(24,72,71,39,38),(24,73,72,39,38),(24,73,72,39,38),(24,74,73,39,38)]
  decide +kernel


private theorem part_23_2_145 : ∀ b, 145≤b → b<148 → R 23 2 b := by
  apply checked_chunk cut (L:=145) (n:=3) [(24,74,73,39,38),(24,149,147,39,38),(23,1,1,523,516)]
  decide +kernel


include far in
private theorem run_23_2 : ∀ b, 0<b → R 23 2 b := by
  intro b hb
  by_cases h : 148≤b
  · exact far 23 2 148 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (part_23_2_1 cut) (part_23_2_13 cut)) (join_chunks (part_23_2_25 cut) (part_23_2_37 cut))) (join_chunks (join_chunks (part_23_2_49 cut) (part_23_2_61 cut)) (join_chunks (part_23_2_73 cut) (part_23_2_85 cut)))) (join_chunks (join_chunks (join_chunks (part_23_2_97 cut) (part_23_2_109 cut)) (join_chunks (part_23_2_121 cut) (part_23_2_133 cut))) (part_23_2_145 cut))) b hb (by omega)


private theorem part_23_3_1 : ∀ b, 1≤b → b<13 → R 23 3 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(16979,4647,1496,789,254),(1067,149,67,278,125),(347,125,67,293,157),(188,127,76,112,67),(128,65,42,48,31),(98,79,54,41,28),(80,7,5,185,132),(69,23,17,42,31),(62,283,215,29,22),(56,9,7,58,45),(52,29,23,24,19),(48,21,17,67,54)]
  decide +kernel


private theorem part_23_3_13 : ∀ b, 13≤b → b<25 → R 23 3 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(46,11,9,27,22),(44,35,29,23,19),(42,31,26,43,36),(40,13,11,45,38),(39,41,35,20,17),(38,36,31,7,6),(37,15,13,22,19),(36,47,41,23,20),(35,25,22,8,7),(34,9,8,144,127),(34,9,8,17,15),(33,19,17,64,57)]
  decide +kernel


private theorem part_23_3_25 : ∀ b, 25≤b → b<37 → R 23 3 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(33,19,17,28,25),(32,10,9,39,35),(32,31,28,10,9),(31,11,10,976,883),(31,11,10,21,19),(31,23,21,11,10),(31,23,21,11,10),(30,12,11,35,32),(30,25,23,12,11),(30,25,23,12,11),(29,13,12,141,130),(29,14,13,13,12)]
  decide +kernel


private theorem part_23_3_37 : ∀ b, 37≤b → b<49 → R 23 3 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(29,14,13,13,12),(29,14,13,13,12),(29,29,27,13,12),(29,29,27,13,12),(28,15,14,44,41),(28,16,15,15,14),(28,16,15,15,14),(28,16,15,15,14),(28,33,31,15,14),(28,33,31,15,14),(28,101,95,15,14),(27,18,17,17,16)]
  decide +kernel


private theorem part_23_3_49 : ∀ b, 49≤b → b<61 → R 23 3 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(27,18,17,17,16),(27,18,17,17,16),(27,19,18,17,16),(27,19,18,17,16),(27,19,18,17,16),(27,20,19,17,16),(27,20,19,17,16),(27,20,19,17,16),(27,41,39,17,16),(27,41,39,17,16),(26,21,20,62,59),(26,22,21,21,20)]
  decide +kernel


private theorem part_23_3_61 : ∀ b, 61≤b → b<73 → R 23 3 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(26,22,21,21,20),(26,22,21,21,20),(26,23,22,21,20),(26,23,22,21,20),(26,23,22,21,20),(26,24,23,21,20),(26,24,23,21,20),(26,24,23,21,20),(26,25,24,21,20),(26,25,24,21,20),(26,25,24,21,20),(26,26,25,21,20)]
  decide +kernel


private theorem part_23_3_73 : ∀ b, 73≤b → b<85 → R 23 3 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(26,26,25,21,20),(26,26,25,21,20),(26,53,51,21,20),(26,53,51,21,20),(25,27,26,80,77),(25,28,27,27,26),(25,28,27,27,26),(25,28,27,27,26),(25,29,28,27,26),(25,29,28,27,26),(25,29,28,27,26),(25,30,29,27,26)]
  decide +kernel


private theorem part_23_3_85 : ∀ b, 85≤b → b<97 → R 23 3 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(25,30,29,27,26),(25,30,29,27,26),(25,31,30,27,26),(25,31,30,27,26),(25,31,30,27,26),(25,32,31,27,26),(25,32,31,27,26),(25,32,31,27,26),(25,33,32,27,26),(25,33,32,27,26),(25,33,32,27,26),(25,34,33,27,26)]
  decide +kernel


private theorem part_23_3_97 : ∀ b, 97≤b → b<109 → R 23 3 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(25,34,33,27,26),(25,34,33,27,26),(25,35,34,27,26),(25,35,34,27,26),(25,35,34,27,26),(25,36,35,27,26),(25,36,35,27,26),(25,36,35,27,26),(25,37,36,27,26),(25,37,36,27,26),(25,37,36,27,26),(25,38,37,27,26)]
  decide +kernel


private theorem part_23_3_109 : ∀ b, 109≤b → b<121 → R 23 3 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(25,38,37,27,26),(25,38,37,27,26),(25,77,75,27,26),(25,77,75,27,26),(24,39,38,116,113),(24,40,39,39,38),(24,40,39,39,38),(24,40,39,39,38),(24,41,40,39,38),(24,41,40,39,38),(24,41,40,39,38),(24,42,41,39,38)]
  decide +kernel


private theorem part_23_3_121 : ∀ b, 121≤b → b<133 → R 23 3 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(24,42,41,39,38),(24,42,41,39,38),(24,43,42,39,38),(24,43,42,39,38),(24,43,42,39,38),(24,44,43,39,38),(24,44,43,39,38),(24,44,43,39,38),(24,45,44,39,38),(24,45,44,39,38),(24,45,44,39,38),(24,46,45,39,38)]
  decide +kernel


private theorem part_23_3_133 : ∀ b, 133≤b → b<145 → R 23 3 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(24,46,45,39,38),(24,46,45,39,38),(24,47,46,39,38),(24,47,46,39,38),(24,47,46,39,38),(24,48,47,39,38),(24,48,47,39,38),(24,48,47,39,38),(24,49,48,39,38),(24,49,48,39,38),(24,49,48,39,38),(24,50,49,39,38)]
  decide +kernel


private theorem part_23_3_145 : ∀ b, 145≤b → b<157 → R 23 3 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(24,50,49,39,38),(24,50,49,39,38),(24,51,50,39,38),(24,51,50,39,38),(24,51,50,39,38),(24,52,51,39,38),(24,52,51,39,38),(24,52,51,39,38),(24,53,52,39,38),(24,53,52,39,38),(24,53,52,39,38),(24,54,53,39,38)]
  decide +kernel


private theorem part_23_3_157 : ∀ b, 157≤b → b<169 → R 23 3 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(24,54,53,39,38),(24,54,53,39,38),(24,55,54,39,38),(24,55,54,39,38),(24,55,54,39,38),(24,56,55,39,38),(24,56,55,39,38),(24,56,55,39,38),(24,57,56,39,38),(24,57,56,39,38),(24,57,56,39,38),(24,58,57,39,38)]
  decide +kernel


private theorem part_23_3_169 : ∀ b, 169≤b → b<181 → R 23 3 b := by
  apply checked_chunk cut (L:=169) (n:=12) [(24,58,57,39,38),(24,58,57,39,38),(24,59,58,39,38),(24,59,58,39,38),(24,59,58,39,38),(24,60,59,39,38),(24,60,59,39,38),(24,60,59,39,38),(24,61,60,39,38),(24,61,60,39,38),(24,61,60,39,38),(24,62,61,39,38)]
  decide +kernel


private theorem part_23_3_181 : ∀ b, 181≤b → b<193 → R 23 3 b := by
  apply checked_chunk cut (L:=181) (n:=12) [(24,62,61,39,38),(24,62,61,39,38),(24,63,62,39,38),(24,63,62,39,38),(24,63,62,39,38),(24,64,63,39,38),(24,64,63,39,38),(24,64,63,39,38),(24,65,64,39,38),(24,65,64,39,38),(24,65,64,39,38),(24,66,65,39,38)]
  decide +kernel


private theorem part_23_3_193 : ∀ b, 193≤b → b<205 → R 23 3 b := by
  apply checked_chunk cut (L:=193) (n:=12) [(24,66,65,39,38),(24,66,65,39,38),(24,67,66,39,38),(24,67,66,39,38),(24,67,66,39,38),(24,68,67,39,38),(24,68,67,39,38),(24,68,67,39,38),(24,69,68,39,38),(24,69,68,39,38),(24,69,68,39,38),(24,70,69,39,38)]
  decide +kernel


private theorem part_23_3_205 : ∀ b, 205≤b → b<217 → R 23 3 b := by
  apply checked_chunk cut (L:=205) (n:=12) [(24,70,69,39,38),(24,70,69,39,38),(24,71,70,39,38),(24,71,70,39,38),(24,71,70,39,38),(24,72,71,39,38),(24,72,71,39,38),(24,72,71,39,38),(24,73,72,39,38),(24,73,72,39,38),(24,73,72,39,38),(24,74,73,39,38)]
  decide +kernel


private theorem part_23_3_217 : ∀ b, 217≤b → b<222 → R 23 3 b := by
  apply checked_chunk cut (L:=217) (n:=5) [(24,74,73,39,38),(24,74,73,39,38),(24,149,147,39,38),(24,149,147,39,38),(23,1,1,299,295)]
  decide +kernel


include far in
private theorem run_23_3 : ∀ b, 0<b → R 23 3 b := by
  intro b hb
  by_cases h : 222≤b
  · exact far 23 3 222 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (part_23_3_1 cut) (part_23_3_13 cut)) (join_chunks (part_23_3_25 cut) (part_23_3_37 cut))) (join_chunks (join_chunks (part_23_3_49 cut) (part_23_3_61 cut)) (join_chunks (part_23_3_73 cut) (part_23_3_85 cut)))) (join_chunks (join_chunks (join_chunks (part_23_3_97 cut) (part_23_3_109 cut)) (join_chunks (part_23_3_121 cut) (part_23_3_133 cut))) (join_chunks (join_chunks (part_23_3_145 cut) (part_23_3_157 cut)) (join_chunks (part_23_3_169 cut) (part_23_3_181 cut))))) (join_chunks (join_chunks (part_23_3_193 cut) (part_23_3_205 cut)) (part_23_3_217 cut))) b hb (by omega)


private theorem part_23_4_1 : ∀ b, 1≤b → b<13 → R 23 4 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(150312,3836,1009,5965,1569),(3817,434,165,555,211),(858,293,136,237,110),(380,413,218,36,19),(227,154,89,45,26),(159,76,47,55,34),(122,23,15,155,101),(100,25,17,78,53),(86,27,19,37,26),(76,134,97,18,13),(68,31,23,27,20),(62,29,22,70,53)]
  decide +kernel


private theorem part_23_4_13 : ∀ b, 13≤b → b<25 → R 23 4 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(58,35,27,13,10),(54,14,11,23,18),(51,39,31,34,27),(49,36,29,46,37),(47,43,35,16,13),(45,17,14,28,23),(43,6,5,41,34),(42,31,26,55,46),(41,32,27,19,16),(40,53,45,13,11),(39,55,47,20,17),(38,36,31,7,6)]
  decide +kernel


private theorem part_23_4_25 : ∀ b, 25≤b → b<37 → R 23 4 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(37,15,13,22,19),(36,23,20,38,33),(36,63,55,23,20),(35,25,22,8,7),(35,42,37,8,7),(34,9,8,17,15),(34,9,8,17,15),(33,19,17,82,73),(33,19,17,28,25),(33,29,26,19,17),(32,10,9,39,35),(32,31,28,10,9)]
  decide +kernel


private theorem part_23_4_37 : ∀ b, 37≤b → b<49 → R 23 4 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(32,52,47,10,9),(31,11,10,21,19),(31,11,10,21,19),(31,23,21,11,10),(31,23,21,11,10),(30,12,11,58,53),(30,12,11,35,32),(30,25,23,12,11),(30,25,23,12,11),(30,38,35,12,11),(29,13,12,77,71),(29,14,13,13,12)]
  decide +kernel


private theorem part_23_4_49 : ∀ b, 49≤b → b<61 → R 23 4 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(29,14,13,13,12),(29,14,13,13,12),(29,14,13,13,12),(29,29,27,13,12),(29,29,27,13,12),(28,15,14,73,68),(28,15,14,44,41),(28,16,15,15,14),(28,16,15,15,14),(28,16,15,15,14),(28,16,15,15,14),(28,33,31,15,14)]
  decide +kernel


private theorem part_23_4_61 : ∀ b, 61≤b → b<73 → R 23 4 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(28,33,31,15,14),(28,50,47,15,14),(28,135,127,15,14),(27,18,17,17,16),(27,18,17,17,16),(27,18,17,17,16),(27,18,17,17,16),(27,19,18,17,16),(27,19,18,17,16),(27,19,18,17,16),(27,19,18,17,16),(27,20,19,17,16)]
  decide +kernel


private theorem part_23_4_73 : ∀ b, 73≤b → b<85 → R 23 4 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(27,20,19,17,16),(27,20,19,17,16),(27,20,19,17,16),(27,41,39,17,16),(27,41,39,17,16),(26,21,20,103,98),(26,21,20,62,59),(26,22,21,21,20),(26,22,21,21,20),(26,22,21,21,20),(26,22,21,21,20),(26,23,22,21,20)]
  decide +kernel


private theorem part_23_4_85 : ∀ b, 85≤b → b<97 → R 23 4 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(26,23,22,21,20),(26,23,22,21,20),(26,23,22,21,20),(26,24,23,21,20),(26,24,23,21,20),(26,24,23,21,20),(26,24,23,21,20),(26,25,24,21,20),(26,25,24,21,20),(26,25,24,21,20),(26,25,24,21,20),(26,26,25,21,20)]
  decide +kernel


private theorem part_23_4_97 : ∀ b, 97≤b → b<109 → R 23 4 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(26,26,25,21,20),(26,26,25,21,20),(26,26,25,21,20),(26,53,51,21,20),(26,53,51,21,20),(25,27,26,133,128),(25,27,26,80,77),(25,28,27,27,26),(25,28,27,27,26),(25,28,27,27,26),(25,28,27,27,26),(25,29,28,27,26)]
  decide +kernel


private theorem part_23_4_109 : ∀ b, 109≤b → b<121 → R 23 4 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(25,29,28,27,26),(25,29,28,27,26),(25,29,28,27,26),(25,30,29,27,26),(25,30,29,27,26),(25,30,29,27,26),(25,30,29,27,26),(25,31,30,27,26),(25,31,30,27,26),(25,31,30,27,26),(25,31,30,27,26),(25,32,31,27,26)]
  decide +kernel


private theorem part_23_4_121 : ∀ b, 121≤b → b<133 → R 23 4 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(25,32,31,27,26),(25,32,31,27,26),(25,32,31,27,26),(25,33,32,27,26),(25,33,32,27,26),(25,33,32,27,26),(25,33,32,27,26),(25,34,33,27,26),(25,34,33,27,26),(25,34,33,27,26),(25,34,33,27,26),(25,35,34,27,26)]
  decide +kernel


private theorem part_23_4_133 : ∀ b, 133≤b → b<145 → R 23 4 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(25,35,34,27,26),(25,35,34,27,26),(25,35,34,27,26),(25,36,35,27,26),(25,36,35,27,26),(25,36,35,27,26),(25,36,35,27,26),(25,37,36,27,26),(25,37,36,27,26),(25,37,36,27,26),(25,37,36,27,26),(25,38,37,27,26)]
  decide +kernel


private theorem part_23_4_145 : ∀ b, 145≤b → b<157 → R 23 4 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(25,38,37,27,26),(25,38,37,27,26),(25,38,37,27,26),(25,77,75,27,26),(25,77,75,27,26),(24,39,38,502,489),(24,39,38,116,113),(24,40,39,39,38),(24,40,39,39,38),(24,40,39,39,38),(24,40,39,39,38),(24,41,40,39,38)]
  decide +kernel


private theorem part_23_4_157 : ∀ b, 157≤b → b<169 → R 23 4 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(24,41,40,39,38),(24,41,40,39,38),(24,41,40,39,38),(24,42,41,39,38),(24,42,41,39,38),(24,42,41,39,38),(24,42,41,39,38),(24,43,42,39,38),(24,43,42,39,38),(24,43,42,39,38),(24,43,42,39,38),(24,44,43,39,38)]
  decide +kernel


private theorem part_23_4_169 : ∀ b, 169≤b → b<181 → R 23 4 b := by
  apply checked_chunk cut (L:=169) (n:=12) [(24,44,43,39,38),(24,44,43,39,38),(24,44,43,39,38),(24,45,44,39,38),(24,45,44,39,38),(24,45,44,39,38),(24,45,44,39,38),(24,46,45,39,38),(24,46,45,39,38),(24,46,45,39,38),(24,46,45,39,38),(24,47,46,39,38)]
  decide +kernel


private theorem part_23_4_181 : ∀ b, 181≤b → b<193 → R 23 4 b := by
  apply checked_chunk cut (L:=181) (n:=12) [(24,47,46,39,38),(24,47,46,39,38),(24,47,46,39,38),(24,48,47,39,38),(24,48,47,39,38),(24,48,47,39,38),(24,48,47,39,38),(24,49,48,39,38),(24,49,48,39,38),(24,49,48,39,38),(24,49,48,39,38),(24,50,49,39,38)]
  decide +kernel


private theorem part_23_4_193 : ∀ b, 193≤b → b<205 → R 23 4 b := by
  apply checked_chunk cut (L:=193) (n:=12) [(24,50,49,39,38),(24,50,49,39,38),(24,50,49,39,38),(24,51,50,39,38),(24,51,50,39,38),(24,51,50,39,38),(24,51,50,39,38),(24,52,51,39,38),(24,52,51,39,38),(24,52,51,39,38),(24,52,51,39,38),(24,53,52,39,38)]
  decide +kernel


private theorem part_23_4_205 : ∀ b, 205≤b → b<217 → R 23 4 b := by
  apply checked_chunk cut (L:=205) (n:=12) [(24,53,52,39,38),(24,53,52,39,38),(24,53,52,39,38),(24,54,53,39,38),(24,54,53,39,38),(24,54,53,39,38),(24,54,53,39,38),(24,55,54,39,38),(24,55,54,39,38),(24,55,54,39,38),(24,55,54,39,38),(24,56,55,39,38)]
  decide +kernel


private theorem part_23_4_217 : ∀ b, 217≤b → b<229 → R 23 4 b := by
  apply checked_chunk cut (L:=217) (n:=12) [(24,56,55,39,38),(24,56,55,39,38),(24,56,55,39,38),(24,57,56,39,38),(24,57,56,39,38),(24,57,56,39,38),(24,57,56,39,38),(24,58,57,39,38),(24,58,57,39,38),(24,58,57,39,38),(24,58,57,39,38),(24,59,58,39,38)]
  decide +kernel


private theorem part_23_4_229 : ∀ b, 229≤b → b<241 → R 23 4 b := by
  apply checked_chunk cut (L:=229) (n:=12) [(24,59,58,39,38),(24,59,58,39,38),(24,59,58,39,38),(24,60,59,39,38),(24,60,59,39,38),(24,60,59,39,38),(24,60,59,39,38),(24,61,60,39,38),(24,61,60,39,38),(24,61,60,39,38),(24,61,60,39,38),(24,62,61,39,38)]
  decide +kernel


private theorem part_23_4_241 : ∀ b, 241≤b → b<253 → R 23 4 b := by
  apply checked_chunk cut (L:=241) (n:=12) [(24,62,61,39,38),(24,62,61,39,38),(24,62,61,39,38),(24,63,62,39,38),(24,63,62,39,38),(24,63,62,39,38),(24,63,62,39,38),(24,64,63,39,38),(24,64,63,39,38),(24,64,63,39,38),(24,64,63,39,38),(24,65,64,39,38)]
  decide +kernel


private theorem part_23_4_253 : ∀ b, 253≤b → b<265 → R 23 4 b := by
  apply checked_chunk cut (L:=253) (n:=12) [(24,65,64,39,38),(24,65,64,39,38),(24,65,64,39,38),(24,66,65,39,38),(24,66,65,39,38),(24,66,65,39,38),(24,66,65,39,38),(24,67,66,39,38),(24,67,66,39,38),(24,67,66,39,38),(24,67,66,39,38),(24,68,67,39,38)]
  decide +kernel


private theorem part_23_4_265 : ∀ b, 265≤b → b<277 → R 23 4 b := by
  apply checked_chunk cut (L:=265) (n:=12) [(24,68,67,39,38),(24,68,67,39,38),(24,68,67,39,38),(24,69,68,39,38),(24,69,68,39,38),(24,69,68,39,38),(24,69,68,39,38),(24,70,69,39,38),(24,70,69,39,38),(24,70,69,39,38),(24,70,69,39,38),(24,71,70,39,38)]
  decide +kernel


private theorem part_23_4_277 : ∀ b, 277≤b → b<289 → R 23 4 b := by
  apply checked_chunk cut (L:=277) (n:=12) [(24,71,70,39,38),(24,71,70,39,38),(24,71,70,39,38),(24,72,71,39,38),(24,72,71,39,38),(24,72,71,39,38),(24,72,71,39,38),(24,73,72,39,38),(24,73,72,39,38),(24,73,72,39,38),(24,73,72,39,38),(24,74,73,39,38)]
  decide +kernel


private theorem part_23_4_289 : ∀ b, 289≤b → b<295 → R 23 4 b := by
  apply checked_chunk cut (L:=289) (n:=6) [(24,74,73,39,38),(24,74,73,39,38),(24,74,73,39,38),(24,149,147,39,38),(24,149,147,39,38),(24,224,221,39,38)]
  decide +kernel


include far in
private theorem run_23_4 : ∀ b, 0<b → R 23 4 b := by
  intro b hb
  by_cases h : 295≤b
  · exact far 23 4 295 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (part_23_4_1 cut) (part_23_4_13 cut)) (join_chunks (part_23_4_25 cut) (part_23_4_37 cut))) (join_chunks (join_chunks (part_23_4_49 cut) (part_23_4_61 cut)) (join_chunks (part_23_4_73 cut) (part_23_4_85 cut)))) (join_chunks (join_chunks (join_chunks (part_23_4_97 cut) (part_23_4_109 cut)) (join_chunks (part_23_4_121 cut) (part_23_4_133 cut))) (join_chunks (join_chunks (part_23_4_145 cut) (part_23_4_157 cut)) (join_chunks (part_23_4_169 cut) (part_23_4_181 cut))))) (join_chunks (join_chunks (join_chunks (join_chunks (part_23_4_193 cut) (part_23_4_205 cut)) (join_chunks (part_23_4_217 cut) (part_23_4_229 cut))) (join_chunks (join_chunks (part_23_4_241 cut) (part_23_4_253 cut)) (join_chunks (part_23_4_265 cut) (part_23_4_277 cut)))) (part_23_4_289 cut))) b hb (by omega)


private theorem part_29_1_1 : ∀ b, 1≤b → b<13 → R 29 1 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(316,200,117,53,31),(115,210,149,55,39),(76,58,45,49,38),(61,11,9,49,40),(53,13,11,45,38),(48,15,13,52,45),(45,17,15,25,22),(43,19,17,28,25),(41,21,19,31,28),(39,12,11,218,199),(38,13,12,62,57),(37,14,13,175,162)]
  decide +kernel


private theorem part_29_1_13 : ∀ b, 13≤b → b<25 → R 29 1 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(37,29,27,14,13),(36,16,15,15,14),(36,33,31,15,14),(35,18,17,17,16),(35,37,35,17,16),(34,20,19,19,18),(34,21,20,19,18),(34,22,21,19,18),(33,23,22,67,64),(33,24,23,23,22),(33,25,24,23,22),(33,26,25,23,22)]
  decide +kernel


private theorem part_29_1_25 : ∀ b, 25≤b → b<37 → R 29 1 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(33,27,26,23,22),(32,28,27,82,79),(32,29,28,28,27),(32,30,29,28,27),(32,31,30,28,27),(32,32,31,28,27),(32,33,32,28,27),(32,34,33,28,27),(32,35,34,28,27),(31,36,35,106,103),(31,37,36,36,35),(31,38,37,36,35)]
  decide +kernel


private theorem part_29_1_37 : ∀ b, 37≤b → b<49 → R 29 1 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(31,39,38,36,35),(31,40,39,36,35),(31,41,40,36,35),(31,42,41,36,35),(31,43,42,36,35),(31,44,43,36,35),(31,45,44,36,35),(31,46,45,36,35),(31,47,46,36,35),(31,48,47,36,35),(31,49,48,36,35),(31,50,49,36,35)]
  decide +kernel


private theorem part_29_1_49 : ∀ b, 49≤b → b<61 → R 29 1 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(31,51,50,36,35),(30,52,51,2832,2777),(30,53,52,52,51),(30,54,53,52,51),(30,55,54,52,51),(30,56,55,52,51),(30,57,56,52,51),(30,58,57,52,51),(30,59,58,52,51),(30,60,59,52,51),(30,61,60,52,51),(30,62,61,52,51)]
  decide +kernel


private theorem part_29_1_61 : ∀ b, 61≤b → b<73 → R 29 1 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(30,63,62,52,51),(30,64,63,52,51),(30,65,64,52,51),(30,66,65,52,51),(30,67,66,52,51),(30,68,67,52,51),(30,69,68,52,51),(30,70,69,52,51),(30,71,70,52,51),(30,72,71,52,51),(30,73,72,52,51),(30,74,73,52,51)]
  decide +kernel


private theorem part_29_1_73 : ∀ b, 73≤b → b<85 → R 29 1 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(30,75,74,52,51),(30,76,75,52,51),(30,77,76,52,51),(30,78,77,52,51),(30,79,78,52,51),(30,80,79,52,51),(30,81,80,52,51),(30,82,81,52,51),(30,83,82,52,51),(30,84,83,52,51),(30,85,84,52,51),(30,86,85,52,51)]
  decide +kernel


private theorem part_29_1_85 : ∀ b, 85≤b → b<97 → R 29 1 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(30,87,86,52,51),(30,88,87,52,51),(30,89,88,52,51),(30,90,89,52,51),(30,91,90,52,51),(30,92,91,52,51),(30,93,92,52,51),(30,94,93,52,51),(30,95,94,52,51),(30,96,95,52,51),(30,97,96,52,51),(30,98,97,52,51)]
  decide +kernel


private theorem part_29_1_97 : ∀ b, 97≤b → b<100 → R 29 1 b := by
  apply checked_chunk cut (L:=97) (n:=3) [(30,99,98,52,51),(30,100,99,52,51),(29,1,1,301,298)]
  decide +kernel


include far in
private theorem run_29_1 : ∀ b, 0<b → R 29 1 b := by
  intro b hb
  by_cases h : 100≤b
  · exact far 29 1 100 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (part_29_1_1 cut) (part_29_1_13 cut)) (join_chunks (part_29_1_25 cut) (part_29_1_37 cut))) (join_chunks (join_chunks (part_29_1_49 cut) (part_29_1_61 cut)) (join_chunks (part_29_1_73 cut) (part_29_1_85 cut)))) (part_29_1_97 cut)) b hb (by omega)


private theorem part_29_2_1 : ∀ b, 1≤b → b<13 → R 29 2 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(3338,359,149,306,127),(454,278,153,149,82),(202,41,26,1327,841),(130,55,38,97,67),(99,86,63,41,30),(82,195,149,38,29),(71,19,15,33,26),(64,21,17,26,21),(58,23,19,178,147),(55,25,21,31,26),(52,27,23,20,17),(49,22,19,36,31)]
  decide +kernel


private theorem part_29_2_13 : ∀ b, 13≤b → b<25 → R 29 2 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(47,31,27,54,47),(46,33,29,8,7),(44,9,8,26,23),(43,19,17,46,41),(42,10,9,29,26),(41,21,19,51,46),(40,11,10,118,107),(40,34,31,11,10),(39,12,11,23,21),(39,37,34,12,11),(38,13,12,25,23),(38,40,37,13,12)]
  decide +kernel


private theorem part_29_2_25 : ∀ b, 25≤b → b<37 → R 29 2 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(37,14,13,27,25),(37,29,27,14,13),(37,59,55,14,13),(36,16,15,15,14),(36,16,15,15,14),(36,33,31,15,14),(35,17,16,50,47),(35,18,17,17,16),(35,18,17,17,16),(35,37,35,17,16),(35,75,71,17,16),(34,20,19,19,18)]
  decide +kernel


private theorem part_29_2_37 : ∀ b, 37≤b → b<49 → R 29 2 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(34,20,19,19,18),(34,21,20,19,18),(34,21,20,19,18),(34,22,21,19,18),(34,22,21,19,18),(33,23,22,111,106),(33,23,22,45,43),(33,24,23,23,22),(33,24,23,23,22),(33,25,24,23,22),(33,25,24,23,22),(33,26,25,23,22)]
  decide +kernel


private theorem part_29_2_49 : ∀ b, 49≤b → b<61 → R 29 2 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(33,26,25,23,22),(33,27,26,23,22),(33,27,26,23,22),(32,28,27,136,131),(32,28,27,55,53),(32,29,28,28,27),(32,29,28,28,27),(32,30,29,28,27),(32,30,29,28,27),(32,31,30,28,27),(32,31,30,28,27),(32,32,31,28,27)]
  decide +kernel


private theorem part_29_2_61 : ∀ b, 61≤b → b<73 → R 29 2 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(32,32,31,28,27),(32,33,32,28,27),(32,33,32,28,27),(32,34,33,28,27),(32,34,33,28,27),(32,35,34,28,27),(32,35,34,28,27),(31,36,35,317,308),(31,36,35,71,69),(31,37,36,36,35),(31,37,36,36,35),(31,38,37,36,35)]
  decide +kernel


private theorem part_29_2_73 : ∀ b, 73≤b → b<85 → R 29 2 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(31,38,37,36,35),(31,39,38,36,35),(31,39,38,36,35),(31,40,39,36,35),(31,40,39,36,35),(31,41,40,36,35),(31,41,40,36,35),(31,42,41,36,35),(31,42,41,36,35),(31,43,42,36,35),(31,43,42,36,35),(31,44,43,36,35)]
  decide +kernel


private theorem part_29_2_85 : ∀ b, 85≤b → b<97 → R 29 2 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(31,44,43,36,35),(31,45,44,36,35),(31,45,44,36,35),(31,46,45,36,35),(31,46,45,36,35),(31,47,46,36,35),(31,47,46,36,35),(31,48,47,36,35),(31,48,47,36,35),(31,49,48,36,35),(31,49,48,36,35),(31,50,49,36,35)]
  decide +kernel


private theorem part_29_2_97 : ∀ b, 97≤b → b<109 → R 29 2 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(31,50,49,36,35),(31,51,50,36,35),(31,51,50,36,35),(31,154,151,36,35),(30,52,51,103,101),(30,53,52,52,51),(30,53,52,52,51),(30,54,53,52,51),(30,54,53,52,51),(30,55,54,52,51),(30,55,54,52,51),(30,56,55,52,51)]
  decide +kernel


private theorem part_29_2_109 : ∀ b, 109≤b → b<121 → R 29 2 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(30,56,55,52,51),(30,57,56,52,51),(30,57,56,52,51),(30,58,57,52,51),(30,58,57,52,51),(30,59,58,52,51),(30,59,58,52,51),(30,60,59,52,51),(30,60,59,52,51),(30,61,60,52,51),(30,61,60,52,51),(30,62,61,52,51)]
  decide +kernel


private theorem part_29_2_121 : ∀ b, 121≤b → b<133 → R 29 2 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(30,62,61,52,51),(30,63,62,52,51),(30,63,62,52,51),(30,64,63,52,51),(30,64,63,52,51),(30,65,64,52,51),(30,65,64,52,51),(30,66,65,52,51),(30,66,65,52,51),(30,67,66,52,51),(30,67,66,52,51),(30,68,67,52,51)]
  decide +kernel


private theorem part_29_2_133 : ∀ b, 133≤b → b<145 → R 29 2 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(30,68,67,52,51),(30,69,68,52,51),(30,69,68,52,51),(30,70,69,52,51),(30,70,69,52,51),(30,71,70,52,51),(30,71,70,52,51),(30,72,71,52,51),(30,72,71,52,51),(30,73,72,52,51),(30,73,72,52,51),(30,74,73,52,51)]
  decide +kernel


private theorem part_29_2_145 : ∀ b, 145≤b → b<157 → R 29 2 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(30,74,73,52,51),(30,75,74,52,51),(30,75,74,52,51),(30,76,75,52,51),(30,76,75,52,51),(30,77,76,52,51),(30,77,76,52,51),(30,78,77,52,51),(30,78,77,52,51),(30,79,78,52,51),(30,79,78,52,51),(30,80,79,52,51)]
  decide +kernel


private theorem part_29_2_157 : ∀ b, 157≤b → b<169 → R 29 2 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(30,80,79,52,51),(30,81,80,52,51),(30,81,80,52,51),(30,82,81,52,51),(30,82,81,52,51),(30,83,82,52,51),(30,83,82,52,51),(30,84,83,52,51),(30,84,83,52,51),(30,85,84,52,51),(30,85,84,52,51),(30,86,85,52,51)]
  decide +kernel


private theorem part_29_2_169 : ∀ b, 169≤b → b<181 → R 29 2 b := by
  apply checked_chunk cut (L:=169) (n:=12) [(30,86,85,52,51),(30,87,86,52,51),(30,87,86,52,51),(30,88,87,52,51),(30,88,87,52,51),(30,89,88,52,51),(30,89,88,52,51),(30,90,89,52,51),(30,90,89,52,51),(30,91,90,52,51),(30,91,90,52,51),(30,92,91,52,51)]
  decide +kernel


private theorem part_29_2_181 : ∀ b, 181≤b → b<193 → R 29 2 b := by
  apply checked_chunk cut (L:=181) (n:=12) [(30,92,91,52,51),(30,93,92,52,51),(30,93,92,52,51),(30,94,93,52,51),(30,94,93,52,51),(30,95,94,52,51),(30,95,94,52,51),(30,96,95,52,51),(30,96,95,52,51),(30,97,96,52,51),(30,97,96,52,51),(30,98,97,52,51)]
  decide +kernel


private theorem part_29_2_193 : ∀ b, 193≤b → b<199 → R 29 2 b := by
  apply checked_chunk cut (L:=193) (n:=6) [(30,98,97,52,51),(30,99,98,52,51),(30,99,98,52,51),(30,100,99,52,51),(30,100,99,52,51),(30,401,397,52,51)]
  decide +kernel


include far in
private theorem run_29_2 : ∀ b, 0<b → R 29 2 b := by
  intro b hb
  by_cases h : 199≤b
  · exact far 29 2 199 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (part_29_2_1 cut) (part_29_2_13 cut)) (join_chunks (part_29_2_25 cut) (part_29_2_37 cut))) (join_chunks (join_chunks (part_29_2_49 cut) (part_29_2_61 cut)) (join_chunks (part_29_2_73 cut) (part_29_2_85 cut)))) (join_chunks (join_chunks (join_chunks (part_29_2_97 cut) (part_29_2_109 cut)) (join_chunks (part_29_2_121 cut) (part_29_2_133 cut))) (join_chunks (join_chunks (part_29_2_145 cut) (part_29_2_157 cut)) (join_chunks (part_29_2_169 cut) (part_29_2_181 cut))))) (part_29_2_193 cut)) b hb (by omega)


private theorem part_29_3_1 : ∀ b, 1≤b → b<13 → R 29 3 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(34883,643,207,2718,875),(1787,149,67,427,192),(536,851,456,28,15),(277,127,76,122,73),(183,65,42,48,31),(137,19,13,139,95),(111,7,5,227,162),(95,23,17,42,31),(84,154,117,29,22),(75,9,7,463,360),(69,29,23,82,65),(65,31,25,36,29)]
  decide +kernel


private theorem part_29_3_13 : ∀ b, 13≤b → b<25 → R 29 3 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(61,11,9,49,40),(58,35,29,23,19),(55,25,21,43,36),(53,13,11,45,38),(51,41,35,34,29),(50,43,37,7,6),(48,15,13,52,45),(47,47,41,31,27),(46,33,29,8,7),(45,17,15,25,22),(44,9,8,26,23),(43,19,17,64,57)]
  decide +kernel


private theorem part_29_3_25 : ∀ b, 25≤b → b<37 → R 29 3 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(43,19,17,28,25),(42,10,9,29,26),(41,21,19,71,64),(41,21,19,31,28),(40,11,10,43,39),(40,34,31,11,10),(39,12,11,218,199),(39,12,11,23,21),(39,37,34,12,11),(38,13,12,62,57),(38,13,12,25,23),(38,40,37,13,12)]
  decide +kernel


private theorem part_29_3_37 : ∀ b, 37≤b → b<49 → R 29 3 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(37,14,13,175,162),(37,14,13,27,25),(37,29,27,14,13),(37,29,27,14,13),(36,15,14,252,235),(36,16,15,15,14),(36,16,15,15,14),(36,16,15,15,14),(36,33,31,15,14),(36,33,31,15,14),(35,17,16,50,47),(35,18,17,17,16)]
  decide +kernel


private theorem part_29_3_49 : ∀ b, 49≤b → b<61 → R 29 3 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(35,18,17,17,16),(35,18,17,17,16),(35,37,35,17,16),(35,37,35,17,16),(35,113,107,17,16),(34,20,19,19,18),(34,20,19,19,18),(34,20,19,19,18),(34,21,20,19,18),(34,21,20,19,18),(34,21,20,19,18),(34,22,21,19,18)]
  decide +kernel


private theorem part_29_3_61 : ∀ b, 61≤b → b<73 → R 29 3 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(34,22,21,19,18),(34,22,21,19,18),(34,133,127,19,18),(33,23,22,67,64),(33,23,22,45,43),(33,24,23,23,22),(33,24,23,23,22),(33,24,23,23,22),(33,25,24,23,22),(33,25,24,23,22),(33,25,24,23,22),(33,26,25,23,22)]
  decide +kernel


private theorem part_29_3_73 : ∀ b, 73≤b → b<85 → R 29 3 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(33,26,25,23,22),(33,26,25,23,22),(33,27,26,23,22),(33,27,26,23,22),(33,27,26,23,22),(32,28,27,190,183),(32,28,27,82,79),(32,28,27,55,53),(32,29,28,28,27),(32,29,28,28,27),(32,29,28,28,27),(32,30,29,28,27)]
  decide +kernel


private theorem part_29_3_85 : ∀ b, 85≤b → b<97 → R 29 3 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(32,30,29,28,27),(32,30,29,28,27),(32,31,30,28,27),(32,31,30,28,27),(32,31,30,28,27),(32,32,31,28,27),(32,32,31,28,27),(32,32,31,28,27),(32,33,32,28,27),(32,33,32,28,27),(32,33,32,28,27),(32,34,33,28,27)]
  decide +kernel


private theorem part_29_3_97 : ∀ b, 97≤b → b<109 → R 29 3 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(32,34,33,28,27),(32,34,33,28,27),(32,35,34,28,27),(32,35,34,28,27),(32,35,34,28,27),(32,176,171,28,27),(31,36,35,106,103),(31,36,35,71,69),(31,37,36,36,35),(31,37,36,36,35),(31,37,36,36,35),(31,38,37,36,35)]
  decide +kernel


private theorem part_29_3_109 : ∀ b, 109≤b → b<121 → R 29 3 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(31,38,37,36,35),(31,38,37,36,35),(31,39,38,36,35),(31,39,38,36,35),(31,39,38,36,35),(31,40,39,36,35),(31,40,39,36,35),(31,40,39,36,35),(31,41,40,36,35),(31,41,40,36,35),(31,41,40,36,35),(31,42,41,36,35)]
  decide +kernel


private theorem part_29_3_121 : ∀ b, 121≤b → b<133 → R 29 3 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(31,42,41,36,35),(31,42,41,36,35),(31,43,42,36,35),(31,43,42,36,35),(31,43,42,36,35),(31,44,43,36,35),(31,44,43,36,35),(31,44,43,36,35),(31,45,44,36,35),(31,45,44,36,35),(31,45,44,36,35),(31,46,45,36,35)]
  decide +kernel


private theorem part_29_3_133 : ∀ b, 133≤b → b<145 → R 29 3 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(31,46,45,36,35),(31,46,45,36,35),(31,47,46,36,35),(31,47,46,36,35),(31,47,46,36,35),(31,48,47,36,35),(31,48,47,36,35),(31,48,47,36,35),(31,49,48,36,35),(31,49,48,36,35),(31,49,48,36,35),(31,50,49,36,35)]
  decide +kernel


private theorem part_29_3_145 : ∀ b, 145≤b → b<157 → R 29 3 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(31,50,49,36,35),(31,50,49,36,35),(31,51,50,36,35),(31,51,50,36,35),(31,51,50,36,35),(31,154,151,36,35),(30,52,51,2832,2777),(30,52,51,103,101),(30,53,52,52,51),(30,53,52,52,51),(30,53,52,52,51),(30,54,53,52,51)]
  decide +kernel


private theorem part_29_3_157 : ∀ b, 157≤b → b<169 → R 29 3 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(30,54,53,52,51),(30,54,53,52,51),(30,55,54,52,51),(30,55,54,52,51),(30,55,54,52,51),(30,56,55,52,51),(30,56,55,52,51),(30,56,55,52,51),(30,57,56,52,51),(30,57,56,52,51),(30,57,56,52,51),(30,58,57,52,51)]
  decide +kernel


private theorem part_29_3_169 : ∀ b, 169≤b → b<181 → R 29 3 b := by
  apply checked_chunk cut (L:=169) (n:=12) [(30,58,57,52,51),(30,58,57,52,51),(30,59,58,52,51),(30,59,58,52,51),(30,59,58,52,51),(30,60,59,52,51),(30,60,59,52,51),(30,60,59,52,51),(30,61,60,52,51),(30,61,60,52,51),(30,61,60,52,51),(30,62,61,52,51)]
  decide +kernel


private theorem part_29_3_181 : ∀ b, 181≤b → b<193 → R 29 3 b := by
  apply checked_chunk cut (L:=181) (n:=12) [(30,62,61,52,51),(30,62,61,52,51),(30,63,62,52,51),(30,63,62,52,51),(30,63,62,52,51),(30,64,63,52,51),(30,64,63,52,51),(30,64,63,52,51),(30,65,64,52,51),(30,65,64,52,51),(30,65,64,52,51),(30,66,65,52,51)]
  decide +kernel


private theorem part_29_3_193 : ∀ b, 193≤b → b<205 → R 29 3 b := by
  apply checked_chunk cut (L:=193) (n:=12) [(30,66,65,52,51),(30,66,65,52,51),(30,67,66,52,51),(30,67,66,52,51),(30,67,66,52,51),(30,68,67,52,51),(30,68,67,52,51),(30,68,67,52,51),(30,69,68,52,51),(30,69,68,52,51),(30,69,68,52,51),(30,70,69,52,51)]
  decide +kernel


private theorem part_29_3_205 : ∀ b, 205≤b → b<217 → R 29 3 b := by
  apply checked_chunk cut (L:=205) (n:=12) [(30,70,69,52,51),(30,70,69,52,51),(30,71,70,52,51),(30,71,70,52,51),(30,71,70,52,51),(30,72,71,52,51),(30,72,71,52,51),(30,72,71,52,51),(30,73,72,52,51),(30,73,72,52,51),(30,73,72,52,51),(30,74,73,52,51)]
  decide +kernel


private theorem part_29_3_217 : ∀ b, 217≤b → b<229 → R 29 3 b := by
  apply checked_chunk cut (L:=217) (n:=12) [(30,74,73,52,51),(30,74,73,52,51),(30,75,74,52,51),(30,75,74,52,51),(30,75,74,52,51),(30,76,75,52,51),(30,76,75,52,51),(30,76,75,52,51),(30,77,76,52,51),(30,77,76,52,51),(30,77,76,52,51),(30,78,77,52,51)]
  decide +kernel


private theorem part_29_3_229 : ∀ b, 229≤b → b<241 → R 29 3 b := by
  apply checked_chunk cut (L:=229) (n:=12) [(30,78,77,52,51),(30,78,77,52,51),(30,79,78,52,51),(30,79,78,52,51),(30,79,78,52,51),(30,80,79,52,51),(30,80,79,52,51),(30,80,79,52,51),(30,81,80,52,51),(30,81,80,52,51),(30,81,80,52,51),(30,82,81,52,51)]
  decide +kernel


private theorem part_29_3_241 : ∀ b, 241≤b → b<253 → R 29 3 b := by
  apply checked_chunk cut (L:=241) (n:=12) [(30,82,81,52,51),(30,82,81,52,51),(30,83,82,52,51),(30,83,82,52,51),(30,83,82,52,51),(30,84,83,52,51),(30,84,83,52,51),(30,84,83,52,51),(30,85,84,52,51),(30,85,84,52,51),(30,85,84,52,51),(30,86,85,52,51)]
  decide +kernel


private theorem part_29_3_253 : ∀ b, 253≤b → b<265 → R 29 3 b := by
  apply checked_chunk cut (L:=253) (n:=12) [(30,86,85,52,51),(30,86,85,52,51),(30,87,86,52,51),(30,87,86,52,51),(30,87,86,52,51),(30,88,87,52,51),(30,88,87,52,51),(30,88,87,52,51),(30,89,88,52,51),(30,89,88,52,51),(30,89,88,52,51),(30,90,89,52,51)]
  decide +kernel


private theorem part_29_3_265 : ∀ b, 265≤b → b<277 → R 29 3 b := by
  apply checked_chunk cut (L:=265) (n:=12) [(30,90,89,52,51),(30,90,89,52,51),(30,91,90,52,51),(30,91,90,52,51),(30,91,90,52,51),(30,92,91,52,51),(30,92,91,52,51),(30,92,91,52,51),(30,93,92,52,51),(30,93,92,52,51),(30,93,92,52,51),(30,94,93,52,51)]
  decide +kernel


private theorem part_29_3_277 : ∀ b, 277≤b → b<289 → R 29 3 b := by
  apply checked_chunk cut (L:=277) (n:=12) [(30,94,93,52,51),(30,94,93,52,51),(30,95,94,52,51),(30,95,94,52,51),(30,95,94,52,51),(30,96,95,52,51),(30,96,95,52,51),(30,96,95,52,51),(30,97,96,52,51),(30,97,96,52,51),(30,97,96,52,51),(30,98,97,52,51)]
  decide +kernel


private theorem part_29_3_289 : ∀ b, 289≤b → b<298 → R 29 3 b := by
  apply checked_chunk cut (L:=289) (n:=9) [(30,98,97,52,51),(30,98,97,52,51),(30,99,98,52,51),(30,99,98,52,51),(30,99,98,52,51),(30,100,99,52,51),(30,100,99,52,51),(30,100,99,52,51),(30,401,397,52,51)]
  decide +kernel


include far in
private theorem run_29_3 : ∀ b, 0<b → R 29 3 b := by
  intro b hb
  by_cases h : 298≤b
  · exact far 29 3 298 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (part_29_3_1 cut) (part_29_3_13 cut)) (join_chunks (part_29_3_25 cut) (part_29_3_37 cut))) (join_chunks (join_chunks (part_29_3_49 cut) (part_29_3_61 cut)) (join_chunks (part_29_3_73 cut) (part_29_3_85 cut)))) (join_chunks (join_chunks (join_chunks (part_29_3_97 cut) (part_29_3_109 cut)) (join_chunks (part_29_3_121 cut) (part_29_3_133 cut))) (join_chunks (join_chunks (part_29_3_145 cut) (part_29_3_157 cut)) (join_chunks (part_29_3_169 cut) (part_29_3_181 cut))))) (join_chunks (join_chunks (join_chunks (join_chunks (part_29_3_193 cut) (part_29_3_205 cut)) (join_chunks (part_29_3_217 cut) (part_29_3_229 cut))) (join_chunks (join_chunks (part_29_3_241 cut) (part_29_3_253 cut)) (join_chunks (part_29_3_265 cut) (part_29_3_277 cut)))) (part_29_3_289 cut))) b hb (by omega)


private theorem part_29_4_1 : ∀ b, 1≤b → b<13 → R 29 4 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(362845,3836,1009,5965,1569),(7023,434,165,989,376),(1414,293,136,265,123),(589,197,104,485,256),(339,154,89,45,26),(231,76,47,186,115),(175,89,58,66,43),(141,25,17,78,53),(119,27,19,327,230),(104,29,21,76,55),(93,31,23,58,43),(85,33,25,37,28)]
  decide +kernel


private theorem part_29_4_13 : ∀ b, 13≤b → b<25 → R 29 4 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(78,22,17,48,37),(73,37,29,23,18),(69,39,31,29,23),(65,31,25,46,37),(62,27,22,59,48),(60,45,37,28,23),(57,47,39,88,73),(55,25,21,104,87),(54,32,27,19,16),(52,20,17,33,28),(51,55,47,34,29),(50,43,37,7,6)]
  decide +kernel


private theorem part_29_4_25 : ∀ b, 25≤b → b<37 → R 29 4 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(49,37,32,22,19),(48,23,20,15,13),(47,63,55,31,27),(46,33,29,8,7),(45,17,15,25,22),(45,69,61,17,15),(44,9,8,26,23),(43,19,17,82,73),(43,19,17,28,25),(42,10,9,48,43),(42,10,9,29,26),(41,21,19,91,82)]
  decide +kernel


private theorem part_29_4_37 : ∀ b, 37≤b → b<49 → R 29 4 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(41,21,19,31,28),(41,32,29,21,19),(40,11,10,43,39),(40,34,31,11,10),(40,57,52,11,10),(39,12,11,23,21),(39,12,11,23,21),(39,37,34,12,11),(38,13,12,235,216),(38,13,12,25,23),(38,13,12,25,23),(38,40,37,13,12)]
  decide +kernel


private theorem part_29_4_49 : ∀ b, 49≤b → b<61 → R 29 4 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(38,67,62,13,12),(37,14,13,27,25),(37,14,13,27,25),(37,29,27,14,13),(37,29,27,14,13),(37,44,41,14,13),(36,15,14,89,83),(36,16,15,15,14),(36,16,15,15,14),(36,16,15,15,14),(36,16,15,15,14),(36,33,31,15,14)]
  decide +kernel


private theorem part_29_4_61 : ∀ b, 61≤b → b<73 → R 29 4 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(36,33,31,15,14),(35,17,16,83,78),(35,17,16,50,47),(35,18,17,17,16),(35,18,17,17,16),(35,18,17,17,16),(35,18,17,17,16),(35,37,35,17,16),(35,37,35,17,16),(35,56,53,17,16),(35,151,143,17,16),(34,20,19,19,18)]
  decide +kernel


private theorem part_29_4_73 : ∀ b, 73≤b → b<85 → R 29 4 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(34,20,19,19,18),(34,20,19,19,18),(34,20,19,19,18),(34,21,20,19,18),(34,21,20,19,18),(34,21,20,19,18),(34,21,20,19,18),(34,22,21,19,18),(34,22,21,19,18),(34,22,21,19,18),(34,22,21,19,18),(34,133,127,19,18)]
  decide +kernel


private theorem part_29_4_85 : ∀ b, 85≤b → b<97 → R 29 4 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(33,23,22,67,64),(33,23,22,45,43),(33,23,22,45,43),(33,24,23,23,22),(33,24,23,23,22),(33,24,23,23,22),(33,24,23,23,22),(33,25,24,23,22),(33,25,24,23,22),(33,25,24,23,22),(33,25,24,23,22),(33,26,25,23,22)]
  decide +kernel


private theorem part_29_4_97 : ∀ b, 97≤b → b<109 → R 29 4 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(33,26,25,23,22),(33,26,25,23,22),(33,26,25,23,22),(33,27,26,23,22),(33,27,26,23,22),(33,27,26,23,22),(33,27,26,23,22),(32,28,27,244,235),(32,28,27,82,79),(32,28,27,55,53),(32,28,27,55,53),(32,29,28,28,27)]
  decide +kernel


private theorem part_29_4_109 : ∀ b, 109≤b → b<121 → R 29 4 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(32,29,28,28,27),(32,29,28,28,27),(32,29,28,28,27),(32,30,29,28,27),(32,30,29,28,27),(32,30,29,28,27),(32,30,29,28,27),(32,31,30,28,27),(32,31,30,28,27),(32,31,30,28,27),(32,31,30,28,27),(32,32,31,28,27)]
  decide +kernel


private theorem part_29_4_121 : ∀ b, 121≤b → b<133 → R 29 4 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(32,32,31,28,27),(32,32,31,28,27),(32,32,31,28,27),(32,33,32,28,27),(32,33,32,28,27),(32,33,32,28,27),(32,33,32,28,27),(32,34,33,28,27),(32,34,33,28,27),(32,34,33,28,27),(32,34,33,28,27),(32,35,34,28,27)]
  decide +kernel


private theorem part_29_4_133 : ∀ b, 133≤b → b<145 → R 29 4 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(32,35,34,28,27),(32,35,34,28,27),(32,35,34,28,27),(32,176,171,28,27),(31,36,35,106,103),(31,36,35,71,69),(31,36,35,71,69),(31,37,36,36,35),(31,37,36,36,35),(31,37,36,36,35),(31,37,36,36,35),(31,38,37,36,35)]
  decide +kernel


private theorem part_29_4_145 : ∀ b, 145≤b → b<157 → R 29 4 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(31,38,37,36,35),(31,38,37,36,35),(31,38,37,36,35),(31,39,38,36,35),(31,39,38,36,35),(31,39,38,36,35),(31,39,38,36,35),(31,40,39,36,35),(31,40,39,36,35),(31,40,39,36,35),(31,40,39,36,35),(31,41,40,36,35)]
  decide +kernel


private theorem part_29_4_157 : ∀ b, 157≤b → b<169 → R 29 4 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(31,41,40,36,35),(31,41,40,36,35),(31,41,40,36,35),(31,42,41,36,35),(31,42,41,36,35),(31,42,41,36,35),(31,42,41,36,35),(31,43,42,36,35),(31,43,42,36,35),(31,43,42,36,35),(31,43,42,36,35),(31,44,43,36,35)]
  decide +kernel


private theorem part_29_4_169 : ∀ b, 169≤b → b<181 → R 29 4 b := by
  apply checked_chunk cut (L:=169) (n:=12) [(31,44,43,36,35),(31,44,43,36,35),(31,44,43,36,35),(31,45,44,36,35),(31,45,44,36,35),(31,45,44,36,35),(31,45,44,36,35),(31,46,45,36,35),(31,46,45,36,35),(31,46,45,36,35),(31,46,45,36,35),(31,47,46,36,35)]
  decide +kernel


private theorem part_29_4_181 : ∀ b, 181≤b → b<193 → R 29 4 b := by
  apply checked_chunk cut (L:=181) (n:=12) [(31,47,46,36,35),(31,47,46,36,35),(31,47,46,36,35),(31,48,47,36,35),(31,48,47,36,35),(31,48,47,36,35),(31,48,47,36,35),(31,49,48,36,35),(31,49,48,36,35),(31,49,48,36,35),(31,49,48,36,35),(31,50,49,36,35)]
  decide +kernel


private theorem part_29_4_193 : ∀ b, 193≤b → b<205 → R 29 4 b := by
  apply checked_chunk cut (L:=193) (n:=12) [(31,50,49,36,35),(31,50,49,36,35),(31,50,49,36,35),(31,51,50,36,35),(31,51,50,36,35),(31,51,50,36,35),(31,51,50,36,35),(31,154,151,36,35),(31,257,252,36,35),(30,52,51,103,101),(30,52,51,103,101),(30,53,52,52,51)]
  decide +kernel


private theorem part_29_4_205 : ∀ b, 205≤b → b<217 → R 29 4 b := by
  apply checked_chunk cut (L:=205) (n:=12) [(30,53,52,52,51),(30,53,52,52,51),(30,53,52,52,51),(30,54,53,52,51),(30,54,53,52,51),(30,54,53,52,51),(30,54,53,52,51),(30,55,54,52,51),(30,55,54,52,51),(30,55,54,52,51),(30,55,54,52,51),(30,56,55,52,51)]
  decide +kernel


private theorem part_29_4_217 : ∀ b, 217≤b → b<229 → R 29 4 b := by
  apply checked_chunk cut (L:=217) (n:=12) [(30,56,55,52,51),(30,56,55,52,51),(30,56,55,52,51),(30,57,56,52,51),(30,57,56,52,51),(30,57,56,52,51),(30,57,56,52,51),(30,58,57,52,51),(30,58,57,52,51),(30,58,57,52,51),(30,58,57,52,51),(30,59,58,52,51)]
  decide +kernel


private theorem part_29_4_229 : ∀ b, 229≤b → b<241 → R 29 4 b := by
  apply checked_chunk cut (L:=229) (n:=12) [(30,59,58,52,51),(30,59,58,52,51),(30,59,58,52,51),(30,60,59,52,51),(30,60,59,52,51),(30,60,59,52,51),(30,60,59,52,51),(30,61,60,52,51),(30,61,60,52,51),(30,61,60,52,51),(30,61,60,52,51),(30,62,61,52,51)]
  decide +kernel


private theorem part_29_4_241 : ∀ b, 241≤b → b<253 → R 29 4 b := by
  apply checked_chunk cut (L:=241) (n:=12) [(30,62,61,52,51),(30,62,61,52,51),(30,62,61,52,51),(30,63,62,52,51),(30,63,62,52,51),(30,63,62,52,51),(30,63,62,52,51),(30,64,63,52,51),(30,64,63,52,51),(30,64,63,52,51),(30,64,63,52,51),(30,65,64,52,51)]
  decide +kernel


private theorem part_29_4_253 : ∀ b, 253≤b → b<265 → R 29 4 b := by
  apply checked_chunk cut (L:=253) (n:=12) [(30,65,64,52,51),(30,65,64,52,51),(30,65,64,52,51),(30,66,65,52,51),(30,66,65,52,51),(30,66,65,52,51),(30,66,65,52,51),(30,67,66,52,51),(30,67,66,52,51),(30,67,66,52,51),(30,67,66,52,51),(30,68,67,52,51)]
  decide +kernel


private theorem part_29_4_265 : ∀ b, 265≤b → b<277 → R 29 4 b := by
  apply checked_chunk cut (L:=265) (n:=12) [(30,68,67,52,51),(30,68,67,52,51),(30,68,67,52,51),(30,69,68,52,51),(30,69,68,52,51),(30,69,68,52,51),(30,69,68,52,51),(30,70,69,52,51),(30,70,69,52,51),(30,70,69,52,51),(30,70,69,52,51),(30,71,70,52,51)]
  decide +kernel


private theorem part_29_4_277 : ∀ b, 277≤b → b<289 → R 29 4 b := by
  apply checked_chunk cut (L:=277) (n:=12) [(30,71,70,52,51),(30,71,70,52,51),(30,71,70,52,51),(30,72,71,52,51),(30,72,71,52,51),(30,72,71,52,51),(30,72,71,52,51),(30,73,72,52,51),(30,73,72,52,51),(30,73,72,52,51),(30,73,72,52,51),(30,74,73,52,51)]
  decide +kernel


private theorem part_29_4_289 : ∀ b, 289≤b → b<301 → R 29 4 b := by
  apply checked_chunk cut (L:=289) (n:=12) [(30,74,73,52,51),(30,74,73,52,51),(30,74,73,52,51),(30,75,74,52,51),(30,75,74,52,51),(30,75,74,52,51),(30,75,74,52,51),(30,76,75,52,51),(30,76,75,52,51),(30,76,75,52,51),(30,76,75,52,51),(30,77,76,52,51)]
  decide +kernel


private theorem part_29_4_301 : ∀ b, 301≤b → b<313 → R 29 4 b := by
  apply checked_chunk cut (L:=301) (n:=12) [(30,77,76,52,51),(30,77,76,52,51),(30,77,76,52,51),(30,78,77,52,51),(30,78,77,52,51),(30,78,77,52,51),(30,78,77,52,51),(30,79,78,52,51),(30,79,78,52,51),(30,79,78,52,51),(30,79,78,52,51),(30,80,79,52,51)]
  decide +kernel


private theorem part_29_4_313 : ∀ b, 313≤b → b<325 → R 29 4 b := by
  apply checked_chunk cut (L:=313) (n:=12) [(30,80,79,52,51),(30,80,79,52,51),(30,80,79,52,51),(30,81,80,52,51),(30,81,80,52,51),(30,81,80,52,51),(30,81,80,52,51),(30,82,81,52,51),(30,82,81,52,51),(30,82,81,52,51),(30,82,81,52,51),(30,83,82,52,51)]
  decide +kernel


private theorem part_29_4_325 : ∀ b, 325≤b → b<337 → R 29 4 b := by
  apply checked_chunk cut (L:=325) (n:=12) [(30,83,82,52,51),(30,83,82,52,51),(30,83,82,52,51),(30,84,83,52,51),(30,84,83,52,51),(30,84,83,52,51),(30,84,83,52,51),(30,85,84,52,51),(30,85,84,52,51),(30,85,84,52,51),(30,85,84,52,51),(30,86,85,52,51)]
  decide +kernel


private theorem part_29_4_337 : ∀ b, 337≤b → b<349 → R 29 4 b := by
  apply checked_chunk cut (L:=337) (n:=12) [(30,86,85,52,51),(30,86,85,52,51),(30,86,85,52,51),(30,87,86,52,51),(30,87,86,52,51),(30,87,86,52,51),(30,87,86,52,51),(30,88,87,52,51),(30,88,87,52,51),(30,88,87,52,51),(30,88,87,52,51),(30,89,88,52,51)]
  decide +kernel


private theorem part_29_4_349 : ∀ b, 349≤b → b<361 → R 29 4 b := by
  apply checked_chunk cut (L:=349) (n:=12) [(30,89,88,52,51),(30,89,88,52,51),(30,89,88,52,51),(30,90,89,52,51),(30,90,89,52,51),(30,90,89,52,51),(30,90,89,52,51),(30,91,90,52,51),(30,91,90,52,51),(30,91,90,52,51),(30,91,90,52,51),(30,92,91,52,51)]
  decide +kernel


private theorem part_29_4_361 : ∀ b, 361≤b → b<373 → R 29 4 b := by
  apply checked_chunk cut (L:=361) (n:=12) [(30,92,91,52,51),(30,92,91,52,51),(30,92,91,52,51),(30,93,92,52,51),(30,93,92,52,51),(30,93,92,52,51),(30,93,92,52,51),(30,94,93,52,51),(30,94,93,52,51),(30,94,93,52,51),(30,94,93,52,51),(30,95,94,52,51)]
  decide +kernel


private theorem part_29_4_373 : ∀ b, 373≤b → b<385 → R 29 4 b := by
  apply checked_chunk cut (L:=373) (n:=12) [(30,95,94,52,51),(30,95,94,52,51),(30,95,94,52,51),(30,96,95,52,51),(30,96,95,52,51),(30,96,95,52,51),(30,96,95,52,51),(30,97,96,52,51),(30,97,96,52,51),(30,97,96,52,51),(30,97,96,52,51),(30,98,97,52,51)]
  decide +kernel


private theorem part_29_4_385 : ∀ b, 385≤b → b<397 → R 29 4 b := by
  apply checked_chunk cut (L:=385) (n:=12) [(30,98,97,52,51),(30,98,97,52,51),(30,98,97,52,51),(30,99,98,52,51),(30,99,98,52,51),(30,99,98,52,51),(30,99,98,52,51),(30,100,99,52,51),(30,100,99,52,51),(30,100,99,52,51),(30,100,99,52,51),(30,401,397,52,51)]
  decide +kernel


private theorem part_29_4_397 : ∀ b, 397≤b → b<398 → R 29 4 b := by
  apply checked_chunk cut (L:=397) (n:=1) [(29,1,1,301,298)]
  decide +kernel


include far in
private theorem run_29_4 : ∀ b, 0<b → R 29 4 b := by
  intro b hb
  by_cases h : 398≤b
  · exact far 29 4 398 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (part_29_4_1 cut) (part_29_4_13 cut)) (join_chunks (part_29_4_25 cut) (part_29_4_37 cut))) (join_chunks (join_chunks (part_29_4_49 cut) (part_29_4_61 cut)) (join_chunks (part_29_4_73 cut) (part_29_4_85 cut)))) (join_chunks (join_chunks (join_chunks (part_29_4_97 cut) (part_29_4_109 cut)) (join_chunks (part_29_4_121 cut) (part_29_4_133 cut))) (join_chunks (join_chunks (part_29_4_145 cut) (part_29_4_157 cut)) (join_chunks (part_29_4_169 cut) (part_29_4_181 cut))))) (join_chunks (join_chunks (join_chunks (join_chunks (part_29_4_193 cut) (part_29_4_205 cut)) (join_chunks (part_29_4_217 cut) (part_29_4_229 cut))) (join_chunks (join_chunks (part_29_4_241 cut) (part_29_4_253 cut)) (join_chunks (part_29_4_265 cut) (part_29_4_277 cut)))) (join_chunks (join_chunks (join_chunks (part_29_4_289 cut) (part_29_4_301 cut)) (join_chunks (part_29_4_313 cut) (part_29_4_325 cut))) (join_chunks (join_chunks (part_29_4_337 cut) (part_29_4_349 cut)) (join_chunks (part_29_4_361 cut) (part_29_4_373 cut)))))) (join_chunks (part_29_4_385 cut) (part_29_4_397 cut))) b hb (by omega)


private theorem part_31_1_1 : ∀ b, 1≤b → b<13 → R 31 1 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(354,147,86,53,31),(126,31,22,55,39),(83,58,45,49,38),(66,11,9,71,58),(58,123,104,32,27),(52,15,13,52,45),(49,17,15,25,22),(46,19,17,28,25),(44,21,19,31,28),(43,379,346,11,10),(41,13,12,37,34),(40,14,13,40,37)]
  decide +kernel


private theorem part_31_1_13 : ∀ b, 13≤b → b<25 → R 31 1 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(39,15,14,275,256),(39,31,29,15,14),(38,17,16,16,15),(38,35,33,16,15),(37,19,18,18,17),(37,20,19,18,17),(36,21,20,143,136),(36,22,21,21,20),(36,23,22,21,20),(36,47,45,21,20),(35,25,24,24,23),(35,26,25,24,23)]
  decide +kernel


private theorem part_31_1_25 : ∀ b, 25≤b → b<37 → R 31 1 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(35,27,26,24,23),(35,28,27,24,23),(35,29,28,24,23),(34,30,29,88,85),(34,31,30,30,29),(34,32,31,30,29),(34,33,32,30,29),(34,34,33,30,29),(34,35,34,30,29),(34,36,35,30,29),(34,37,36,30,29),(34,38,37,30,29)]
  decide +kernel


private theorem part_31_1_37 : ∀ b, 37≤b → b<49 → R 31 1 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(33,39,38,115,112),(33,40,39,39,38),(33,41,40,39,38),(33,42,41,39,38),(33,43,42,39,38),(33,44,43,39,38),(33,45,44,39,38),(33,46,45,39,38),(33,47,46,39,38),(33,48,47,39,38),(33,49,48,39,38),(33,50,49,39,38)]
  decide +kernel


private theorem part_31_1_49 : ∀ b, 49≤b → b<61 → R 31 1 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(33,51,50,39,38),(33,52,51,39,38),(33,53,52,39,38),(33,54,53,39,38),(33,55,54,39,38),(33,111,109,39,38),(32,57,56,56,55),(32,58,57,56,55),(32,59,58,56,55),(32,60,59,56,55),(32,61,60,56,55),(32,62,61,56,55)]
  decide +kernel


private theorem part_31_1_61 : ∀ b, 61≤b → b<73 → R 31 1 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(32,63,62,56,55),(32,64,63,56,55),(32,65,64,56,55),(32,66,65,56,55),(32,67,66,56,55),(32,68,67,56,55),(32,69,68,56,55),(32,70,69,56,55),(32,71,70,56,55),(32,72,71,56,55),(32,73,72,56,55),(32,74,73,56,55)]
  decide +kernel


private theorem part_31_1_73 : ∀ b, 73≤b → b<85 → R 31 1 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(32,75,74,56,55),(32,76,75,56,55),(32,77,76,56,55),(32,78,77,56,55),(32,79,78,56,55),(32,80,79,56,55),(32,81,80,56,55),(32,82,81,56,55),(32,83,82,56,55),(32,84,83,56,55),(32,85,84,56,55),(32,86,85,56,55)]
  decide +kernel


private theorem part_31_1_85 : ∀ b, 85≤b → b<97 → R 31 1 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(32,87,86,56,55),(32,88,87,56,55),(32,89,88,56,55),(32,90,89,56,55),(32,91,90,56,55),(32,92,91,56,55),(32,93,92,56,55),(32,94,93,56,55),(32,95,94,56,55),(32,96,95,56,55),(32,97,96,56,55),(32,98,97,56,55)]
  decide +kernel


private theorem part_31_1_97 : ∀ b, 97≤b → b<109 → R 31 1 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(32,99,98,56,55),(32,100,99,56,55),(32,101,100,56,55),(32,102,101,56,55),(32,103,102,56,55),(32,104,103,56,55),(32,105,104,56,55),(32,106,105,56,55),(32,107,106,56,55),(32,108,107,56,55),(32,109,108,56,55),(31,1,1,328,325)]
  decide +kernel


include far in
private theorem run_31_1 : ∀ b, 0<b → R 31 1 b := by
  intro b hb
  by_cases h : 109≤b
  · exact far 31 1 109 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (part_31_1_1 cut) (part_31_1_13 cut)) (join_chunks (part_31_1_25 cut) (part_31_1_37 cut))) (join_chunks (join_chunks (part_31_1_49 cut) (part_31_1_61 cut)) (join_chunks (part_31_1_73 cut) (part_31_1_85 cut)))) (part_31_1_97 cut)) b hb (by omega)


private theorem part_31_2_1 : ∀ b, 1≤b → b<13 → R 31 2 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(3920,665,276,306,127),(512,109,60,149,82),(225,71,45,101,64),(144,55,38,42,29),(108,15,11,56,41),(89,17,13,38,29),(77,19,15,52,41),(69,21,17,47,38),(63,23,19,132,109),(59,19,16,56,47),(56,27,23,20,17),(53,22,19,36,31)]
  decide +kernel


private theorem part_31_2_13 : ∀ b, 13≤b → b<25 → R 31 2 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(51,31,27,23,20),(49,17,15,41,36),(48,35,31,26,23),(47,37,33,9,8),(45,10,9,68,61),(44,21,19,92,83),(44,43,39,21,19),(43,34,31,11,10),(42,12,11,23,21),(42,49,45,12,11),(41,13,12,25,23),(41,53,49,13,12)]
  decide +kernel


private theorem part_31_2_25 : ∀ b, 25≤b → b<37 → R 31 2 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(40,14,13,27,25),(40,43,40,14,13),(39,15,14,29,27),(39,31,29,15,14),(39,63,59,15,14),(38,17,16,16,15),(38,17,16,16,15),(38,35,33,16,15),(38,71,67,16,15),(37,19,18,18,17),(37,19,18,18,17),(37,20,19,18,17)]
  decide +kernel


private theorem part_31_2_37 : ∀ b, 37≤b → b<49 → R 31 2 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(37,20,19,18,17),(37,61,58,18,17),(36,21,20,41,39),(36,22,21,21,20),(36,22,21,21,20),(36,23,22,21,20),(36,23,22,21,20),(36,47,45,21,20),(36,95,91,21,20),(35,25,24,24,23),(35,25,24,24,23),(35,26,25,24,23)]
  decide +kernel


private theorem part_31_2_49 : ∀ b, 49≤b → b<61 → R 31 2 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(35,26,25,24,23),(35,27,26,24,23),(35,27,26,24,23),(35,28,27,24,23),(35,28,27,24,23),(35,29,28,24,23),(35,29,28,24,23),(35,117,113,24,23),(34,30,29,59,57),(34,31,30,30,29),(34,31,30,30,29),(34,32,31,30,29)]
  decide +kernel


private theorem part_31_2_61 : ∀ b, 61≤b → b<73 → R 31 2 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(34,32,31,30,29),(34,33,32,30,29),(34,33,32,30,29),(34,34,33,30,29),(34,34,33,30,29),(34,35,34,30,29),(34,35,34,30,29),(34,36,35,30,29),(34,36,35,30,29),(34,37,36,30,29),(34,37,36,30,29),(34,38,37,30,29)]
  decide +kernel


private theorem part_31_2_73 : ∀ b, 73≤b → b<85 → R 31 2 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(34,38,37,30,29),(33,39,38,191,186),(33,39,38,77,75),(33,40,39,39,38),(33,40,39,39,38),(33,41,40,39,38),(33,41,40,39,38),(33,42,41,39,38),(33,42,41,39,38),(33,43,42,39,38),(33,43,42,39,38),(33,44,43,39,38)]
  decide +kernel


private theorem part_31_2_85 : ∀ b, 85≤b → b<97 → R 31 2 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(33,44,43,39,38),(33,45,44,39,38),(33,45,44,39,38),(33,46,45,39,38),(33,46,45,39,38),(33,47,46,39,38),(33,47,46,39,38),(33,48,47,39,38),(33,48,47,39,38),(33,49,48,39,38),(33,49,48,39,38),(33,50,49,39,38)]
  decide +kernel


private theorem part_31_2_97 : ∀ b, 97≤b → b<109 → R 31 2 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(33,50,49,39,38),(33,51,50,39,38),(33,51,50,39,38),(33,52,51,39,38),(33,52,51,39,38),(33,53,52,39,38),(33,53,52,39,38),(33,54,53,39,38),(33,54,53,39,38),(33,55,54,39,38),(33,55,54,39,38),(33,111,109,39,38)]
  decide +kernel


private theorem part_31_2_109 : ∀ b, 109≤b → b<121 → R 31 2 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(33,223,219,39,38),(32,57,56,56,55),(32,57,56,56,55),(32,58,57,56,55),(32,58,57,56,55),(32,59,58,56,55),(32,59,58,56,55),(32,60,59,56,55),(32,60,59,56,55),(32,61,60,56,55),(32,61,60,56,55),(32,62,61,56,55)]
  decide +kernel


private theorem part_31_2_121 : ∀ b, 121≤b → b<133 → R 31 2 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(32,62,61,56,55),(32,63,62,56,55),(32,63,62,56,55),(32,64,63,56,55),(32,64,63,56,55),(32,65,64,56,55),(32,65,64,56,55),(32,66,65,56,55),(32,66,65,56,55),(32,67,66,56,55),(32,67,66,56,55),(32,68,67,56,55)]
  decide +kernel


private theorem part_31_2_133 : ∀ b, 133≤b → b<145 → R 31 2 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(32,68,67,56,55),(32,69,68,56,55),(32,69,68,56,55),(32,70,69,56,55),(32,70,69,56,55),(32,71,70,56,55),(32,71,70,56,55),(32,72,71,56,55),(32,72,71,56,55),(32,73,72,56,55),(32,73,72,56,55),(32,74,73,56,55)]
  decide +kernel


private theorem part_31_2_145 : ∀ b, 145≤b → b<157 → R 31 2 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(32,74,73,56,55),(32,75,74,56,55),(32,75,74,56,55),(32,76,75,56,55),(32,76,75,56,55),(32,77,76,56,55),(32,77,76,56,55),(32,78,77,56,55),(32,78,77,56,55),(32,79,78,56,55),(32,79,78,56,55),(32,80,79,56,55)]
  decide +kernel


private theorem part_31_2_157 : ∀ b, 157≤b → b<169 → R 31 2 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(32,80,79,56,55),(32,81,80,56,55),(32,81,80,56,55),(32,82,81,56,55),(32,82,81,56,55),(32,83,82,56,55),(32,83,82,56,55),(32,84,83,56,55),(32,84,83,56,55),(32,85,84,56,55),(32,85,84,56,55),(32,86,85,56,55)]
  decide +kernel


private theorem part_31_2_169 : ∀ b, 169≤b → b<181 → R 31 2 b := by
  apply checked_chunk cut (L:=169) (n:=12) [(32,86,85,56,55),(32,87,86,56,55),(32,87,86,56,55),(32,88,87,56,55),(32,88,87,56,55),(32,89,88,56,55),(32,89,88,56,55),(32,90,89,56,55),(32,90,89,56,55),(32,91,90,56,55),(32,91,90,56,55),(32,92,91,56,55)]
  decide +kernel


private theorem part_31_2_181 : ∀ b, 181≤b → b<193 → R 31 2 b := by
  apply checked_chunk cut (L:=181) (n:=12) [(32,92,91,56,55),(32,93,92,56,55),(32,93,92,56,55),(32,94,93,56,55),(32,94,93,56,55),(32,95,94,56,55),(32,95,94,56,55),(32,96,95,56,55),(32,96,95,56,55),(32,97,96,56,55),(32,97,96,56,55),(32,98,97,56,55)]
  decide +kernel


private theorem part_31_2_193 : ∀ b, 193≤b → b<205 → R 31 2 b := by
  apply checked_chunk cut (L:=193) (n:=12) [(32,98,97,56,55),(32,99,98,56,55),(32,99,98,56,55),(32,100,99,56,55),(32,100,99,56,55),(32,101,100,56,55),(32,101,100,56,55),(32,102,101,56,55),(32,102,101,56,55),(32,103,102,56,55),(32,103,102,56,55),(32,104,103,56,55)]
  decide +kernel


private theorem part_31_2_205 : ∀ b, 205≤b → b<217 → R 31 2 b := by
  apply checked_chunk cut (L:=205) (n:=12) [(32,104,103,56,55),(32,105,104,56,55),(32,105,104,56,55),(32,106,105,56,55),(32,106,105,56,55),(32,107,106,56,55),(32,107,106,56,55),(32,108,107,56,55),(32,108,107,56,55),(32,109,108,56,55),(32,109,108,56,55),(31,1,1,546,541)]
  decide +kernel


include far in
private theorem run_31_2 : ∀ b, 0<b → R 31 2 b := by
  intro b hb
  by_cases h : 217≤b
  · exact far 31 2 217 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (part_31_2_1 cut) (part_31_2_13 cut)) (join_chunks (part_31_2_25 cut) (part_31_2_37 cut))) (join_chunks (join_chunks (part_31_2_49 cut) (part_31_2_61 cut)) (join_chunks (part_31_2_73 cut) (part_31_2_85 cut)))) (join_chunks (join_chunks (join_chunks (part_31_2_97 cut) (part_31_2_109 cut)) (join_chunks (part_31_2_121 cut) (part_31_2_133 cut))) (join_chunks (join_chunks (part_31_2_145 cut) (part_31_2_157 cut)) (join_chunks (part_31_2_169 cut) (part_31_2_181 cut))))) (join_chunks (part_31_2_193 cut) (part_31_2_205 cut))) b hb (by omega)


private theorem part_31_3_1 : ∀ b, 1≤b → b<13 → R 31 3 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(42913,4647,1496,2075,668),(2073,149,67,278,125),(607,558,299,28,15),(310,127,76,117,70),(203,65,42,48,31),(152,297,203,41,28),(122,7,5,213,152),(104,23,17,42,31),(91,25,19,79,60),(82,9,7,175,136),(76,198,157,24,19),(70,26,21,67,54)]
  decide +kernel


private theorem part_31_3_13 : ∀ b, 13≤b → b<25 → R 31 3 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(66,11,9,71,58),(63,35,29,23,19),(60,31,26,43,36),(57,13,11,188,159),(55,41,35,75,64),(54,43,37,7,6),(52,15,13,52,45),(51,47,41,23,20),(50,49,43,8,7),(49,17,15,25,22),(48,53,47,26,23),(47,37,33,9,8)]
  decide +kernel


private theorem part_31_3_25 : ∀ b, 25≤b → b<37 → R 31 3 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(46,19,17,28,25),(45,10,9,39,35),(45,51,46,10,9),(44,21,19,31,28),(43,11,10,119,108),(43,34,31,11,10),(42,12,11,1092,997),(42,12,11,23,21),(42,49,45,12,11),(41,13,12,37,34),(41,13,12,25,23),(41,53,49,13,12)]
  decide +kernel


private theorem part_31_3_37 : ∀ b, 37≤b → b<49 → R 31 3 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(40,14,13,40,37),(40,14,13,27,25),(40,43,40,14,13),(39,15,14,275,256),(39,15,14,29,27),(39,31,29,15,14),(39,31,29,15,14),(39,95,89,15,14),(38,17,16,16,15),(38,17,16,16,15),(38,17,16,16,15),(38,35,33,16,15)]
  decide +kernel


private theorem part_31_3_49 : ∀ b, 49≤b → b<61 → R 31 3 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(38,35,33,16,15),(38,107,101,16,15),(37,19,18,18,17),(37,19,18,18,17),(37,19,18,18,17),(37,20,19,18,17),(37,20,19,18,17),(37,20,19,18,17),(37,61,58,18,17),(36,21,20,143,136),(36,21,20,41,39),(36,22,21,21,20)]
  decide +kernel


private theorem part_31_3_61 : ∀ b, 61≤b → b<73 → R 31 3 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(36,22,21,21,20),(36,22,21,21,20),(36,23,22,21,20),(36,23,22,21,20),(36,23,22,21,20),(36,47,45,21,20),(36,47,45,21,20),(36,143,137,21,20),(35,25,24,24,23),(35,25,24,24,23),(35,25,24,24,23),(35,26,25,24,23)]
  decide +kernel


private theorem part_31_3_73 : ∀ b, 73≤b → b<85 → R 31 3 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(35,26,25,24,23),(35,26,25,24,23),(35,27,26,24,23),(35,27,26,24,23),(35,27,26,24,23),(35,28,27,24,23),(35,28,27,24,23),(35,28,27,24,23),(35,29,28,24,23),(35,29,28,24,23),(35,29,28,24,23),(35,117,113,24,23)]
  decide +kernel


private theorem part_31_3_85 : ∀ b, 85≤b → b<97 → R 31 3 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(34,30,29,88,85),(34,30,29,59,57),(34,31,30,30,29),(34,31,30,30,29),(34,31,30,30,29),(34,32,31,30,29),(34,32,31,30,29),(34,32,31,30,29),(34,33,32,30,29),(34,33,32,30,29),(34,33,32,30,29),(34,34,33,30,29)]
  decide +kernel


private theorem part_31_3_97 : ∀ b, 97≤b → b<109 → R 31 3 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(34,34,33,30,29),(34,34,33,30,29),(34,35,34,30,29),(34,35,34,30,29),(34,35,34,30,29),(34,36,35,30,29),(34,36,35,30,29),(34,36,35,30,29),(34,37,36,30,29),(34,37,36,30,29),(34,37,36,30,29),(34,38,37,30,29)]
  decide +kernel


private theorem part_31_3_109 : ∀ b, 109≤b → b<121 → R 31 3 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(34,38,37,30,29),(34,38,37,30,29),(34,229,223,30,29),(33,39,38,115,112),(33,39,38,77,75),(33,40,39,39,38),(33,40,39,39,38),(33,40,39,39,38),(33,41,40,39,38),(33,41,40,39,38),(33,41,40,39,38),(33,42,41,39,38)]
  decide +kernel


private theorem part_31_3_121 : ∀ b, 121≤b → b<133 → R 31 3 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(33,42,41,39,38),(33,42,41,39,38),(33,43,42,39,38),(33,43,42,39,38),(33,43,42,39,38),(33,44,43,39,38),(33,44,43,39,38),(33,44,43,39,38),(33,45,44,39,38),(33,45,44,39,38),(33,45,44,39,38),(33,46,45,39,38)]
  decide +kernel


private theorem part_31_3_133 : ∀ b, 133≤b → b<145 → R 31 3 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(33,46,45,39,38),(33,46,45,39,38),(33,47,46,39,38),(33,47,46,39,38),(33,47,46,39,38),(33,48,47,39,38),(33,48,47,39,38),(33,48,47,39,38),(33,49,48,39,38),(33,49,48,39,38),(33,49,48,39,38),(33,50,49,39,38)]
  decide +kernel


private theorem part_31_3_145 : ∀ b, 145≤b → b<157 → R 31 3 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(33,50,49,39,38),(33,50,49,39,38),(33,51,50,39,38),(33,51,50,39,38),(33,51,50,39,38),(33,52,51,39,38),(33,52,51,39,38),(33,52,51,39,38),(33,53,52,39,38),(33,53,52,39,38),(33,53,52,39,38),(33,54,53,39,38)]
  decide +kernel


private theorem part_31_3_157 : ∀ b, 157≤b → b<169 → R 31 3 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(33,54,53,39,38),(33,54,53,39,38),(33,55,54,39,38),(33,55,54,39,38),(33,55,54,39,38),(33,111,109,39,38),(33,111,109,39,38),(33,335,329,39,38),(32,57,56,56,55),(32,57,56,56,55),(32,57,56,56,55),(32,58,57,56,55)]
  decide +kernel


private theorem part_31_3_169 : ∀ b, 169≤b → b<181 → R 31 3 b := by
  apply checked_chunk cut (L:=169) (n:=12) [(32,58,57,56,55),(32,58,57,56,55),(32,59,58,56,55),(32,59,58,56,55),(32,59,58,56,55),(32,60,59,56,55),(32,60,59,56,55),(32,60,59,56,55),(32,61,60,56,55),(32,61,60,56,55),(32,61,60,56,55),(32,62,61,56,55)]
  decide +kernel


private theorem part_31_3_181 : ∀ b, 181≤b → b<193 → R 31 3 b := by
  apply checked_chunk cut (L:=181) (n:=12) [(32,62,61,56,55),(32,62,61,56,55),(32,63,62,56,55),(32,63,62,56,55),(32,63,62,56,55),(32,64,63,56,55),(32,64,63,56,55),(32,64,63,56,55),(32,65,64,56,55),(32,65,64,56,55),(32,65,64,56,55),(32,66,65,56,55)]
  decide +kernel


private theorem part_31_3_193 : ∀ b, 193≤b → b<205 → R 31 3 b := by
  apply checked_chunk cut (L:=193) (n:=12) [(32,66,65,56,55),(32,66,65,56,55),(32,67,66,56,55),(32,67,66,56,55),(32,67,66,56,55),(32,68,67,56,55),(32,68,67,56,55),(32,68,67,56,55),(32,69,68,56,55),(32,69,68,56,55),(32,69,68,56,55),(32,70,69,56,55)]
  decide +kernel


private theorem part_31_3_205 : ∀ b, 205≤b → b<217 → R 31 3 b := by
  apply checked_chunk cut (L:=205) (n:=12) [(32,70,69,56,55),(32,70,69,56,55),(32,71,70,56,55),(32,71,70,56,55),(32,71,70,56,55),(32,72,71,56,55),(32,72,71,56,55),(32,72,71,56,55),(32,73,72,56,55),(32,73,72,56,55),(32,73,72,56,55),(32,74,73,56,55)]
  decide +kernel


private theorem part_31_3_217 : ∀ b, 217≤b → b<229 → R 31 3 b := by
  apply checked_chunk cut (L:=217) (n:=12) [(32,74,73,56,55),(32,74,73,56,55),(32,75,74,56,55),(32,75,74,56,55),(32,75,74,56,55),(32,76,75,56,55),(32,76,75,56,55),(32,76,75,56,55),(32,77,76,56,55),(32,77,76,56,55),(32,77,76,56,55),(32,78,77,56,55)]
  decide +kernel


private theorem part_31_3_229 : ∀ b, 229≤b → b<241 → R 31 3 b := by
  apply checked_chunk cut (L:=229) (n:=12) [(32,78,77,56,55),(32,78,77,56,55),(32,79,78,56,55),(32,79,78,56,55),(32,79,78,56,55),(32,80,79,56,55),(32,80,79,56,55),(32,80,79,56,55),(32,81,80,56,55),(32,81,80,56,55),(32,81,80,56,55),(32,82,81,56,55)]
  decide +kernel


private theorem part_31_3_241 : ∀ b, 241≤b → b<253 → R 31 3 b := by
  apply checked_chunk cut (L:=241) (n:=12) [(32,82,81,56,55),(32,82,81,56,55),(32,83,82,56,55),(32,83,82,56,55),(32,83,82,56,55),(32,84,83,56,55),(32,84,83,56,55),(32,84,83,56,55),(32,85,84,56,55),(32,85,84,56,55),(32,85,84,56,55),(32,86,85,56,55)]
  decide +kernel


private theorem part_31_3_253 : ∀ b, 253≤b → b<265 → R 31 3 b := by
  apply checked_chunk cut (L:=253) (n:=12) [(32,86,85,56,55),(32,86,85,56,55),(32,87,86,56,55),(32,87,86,56,55),(32,87,86,56,55),(32,88,87,56,55),(32,88,87,56,55),(32,88,87,56,55),(32,89,88,56,55),(32,89,88,56,55),(32,89,88,56,55),(32,90,89,56,55)]
  decide +kernel


private theorem part_31_3_265 : ∀ b, 265≤b → b<277 → R 31 3 b := by
  apply checked_chunk cut (L:=265) (n:=12) [(32,90,89,56,55),(32,90,89,56,55),(32,91,90,56,55),(32,91,90,56,55),(32,91,90,56,55),(32,92,91,56,55),(32,92,91,56,55),(32,92,91,56,55),(32,93,92,56,55),(32,93,92,56,55),(32,93,92,56,55),(32,94,93,56,55)]
  decide +kernel


private theorem part_31_3_277 : ∀ b, 277≤b → b<289 → R 31 3 b := by
  apply checked_chunk cut (L:=277) (n:=12) [(32,94,93,56,55),(32,94,93,56,55),(32,95,94,56,55),(32,95,94,56,55),(32,95,94,56,55),(32,96,95,56,55),(32,96,95,56,55),(32,96,95,56,55),(32,97,96,56,55),(32,97,96,56,55),(32,97,96,56,55),(32,98,97,56,55)]
  decide +kernel


private theorem part_31_3_289 : ∀ b, 289≤b → b<301 → R 31 3 b := by
  apply checked_chunk cut (L:=289) (n:=12) [(32,98,97,56,55),(32,98,97,56,55),(32,99,98,56,55),(32,99,98,56,55),(32,99,98,56,55),(32,100,99,56,55),(32,100,99,56,55),(32,100,99,56,55),(32,101,100,56,55),(32,101,100,56,55),(32,101,100,56,55),(32,102,101,56,55)]
  decide +kernel


private theorem part_31_3_301 : ∀ b, 301≤b → b<313 → R 31 3 b := by
  apply checked_chunk cut (L:=301) (n:=12) [(32,102,101,56,55),(32,102,101,56,55),(32,103,102,56,55),(32,103,102,56,55),(32,103,102,56,55),(32,104,103,56,55),(32,104,103,56,55),(32,104,103,56,55),(32,105,104,56,55),(32,105,104,56,55),(32,105,104,56,55),(32,106,105,56,55)]
  decide +kernel


private theorem part_31_3_313 : ∀ b, 313≤b → b<325 → R 31 3 b := by
  apply checked_chunk cut (L:=313) (n:=12) [(32,106,105,56,55),(32,106,105,56,55),(32,107,106,56,55),(32,107,106,56,55),(32,107,106,56,55),(32,108,107,56,55),(32,108,107,56,55),(32,108,107,56,55),(32,109,108,56,55),(32,109,108,56,55),(32,109,108,56,55),(31,1,1,4039,4002)]
  decide +kernel


include far in
private theorem run_31_3 : ∀ b, 0<b → R 31 3 b := by
  intro b hb
  by_cases h : 325≤b
  · exact far 31 3 325 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (part_31_3_1 cut) (part_31_3_13 cut)) (join_chunks (part_31_3_25 cut) (part_31_3_37 cut))) (join_chunks (join_chunks (part_31_3_49 cut) (part_31_3_61 cut)) (join_chunks (part_31_3_73 cut) (part_31_3_85 cut)))) (join_chunks (join_chunks (join_chunks (part_31_3_97 cut) (part_31_3_109 cut)) (join_chunks (part_31_3_121 cut) (part_31_3_133 cut))) (join_chunks (join_chunks (part_31_3_145 cut) (part_31_3_157 cut)) (join_chunks (part_31_3_169 cut) (part_31_3_181 cut))))) (join_chunks (join_chunks (join_chunks (join_chunks (part_31_3_193 cut) (part_31_3_205 cut)) (join_chunks (part_31_3_217 cut) (part_31_3_229 cut))) (join_chunks (join_chunks (part_31_3_241 cut) (part_31_3_253 cut)) (join_chunks (part_31_3_265 cut) (part_31_3_277 cut)))) (join_chunks (join_chunks (part_31_3_289 cut) (part_31_3_301 cut)) (part_31_3_313 cut)))) b hb (by omega)


private theorem part_31_4_1 : ∀ b, 1≤b → b<13 → R 31 4 b := by
  apply checked_chunk cut (L:=1) (n:=12) [(467557,3836,1009,13637,3587),(8370,434,165,555,211),(1633,293,136,237,110),(669,2389,1261,36,19),(380,109,63,244,141),(258,131,81,55,34),(194,89,58,66,43),(156,25,17,53,36),(131,27,19,91,64),(114,29,21,105,76),(102,31,23,58,43),(93,33,25,37,28)]
  decide +kernel


private theorem part_31_4_13 : ∀ b, 13≤b → b<25 → R 31 4 b := by
  apply checked_chunk cut (L:=13) (n:=12) [(85,22,17,83,64),(79,14,11,208,163),(75,39,31,29,23),(71,36,29,46,37),(67,27,22,231,188),(65,45,37,28,23),(62,47,39,41,34),(60,31,26,55,46),(58,32,27,70,59),(57,53,45,13,11),(55,55,47,41,35),(54,43,37,7,6)]
  decide +kernel


private theorem part_31_4_25 : ∀ b, 25≤b → b<37 → R 31 4 b := by
  apply checked_chunk cut (L:=25) (n:=12) [(53,37,32,22,19),(52,61,53,15,13),(51,63,55,23,20),(50,49,43,8,7),(49,17,15,25,22),(48,26,23,43,38),(47,9,8,62,55),(47,37,33,9,8),(46,19,17,28,25),(46,29,26,19,17),(45,10,9,39,35),(45,51,46,10,9)]
  decide +kernel


private theorem part_31_4_37 : ∀ b, 37≤b → b<49 → R 31 4 b := by
  apply checked_chunk cut (L:=37) (n:=12) [(44,21,19,31,28),(44,32,29,21,19),(43,11,10,65,59),(43,34,31,11,10),(43,57,52,11,10),(42,12,11,23,21),(42,12,11,23,21),(42,49,45,12,11),(41,13,12,37,34),(41,13,12,25,23),(41,13,12,25,23),(41,53,49,13,12)]
  decide +kernel


private theorem part_31_4_49 : ∀ b, 49≤b → b<61 → R 31 4 b := by
  apply checked_chunk cut (L:=49) (n:=12) [(40,14,13,40,37),(40,14,13,27,25),(40,14,13,27,25),(40,43,40,14,13),(40,72,67,14,13),(39,15,14,29,27),(39,15,14,29,27),(39,31,29,15,14),(39,31,29,15,14),(39,47,44,15,14),(39,127,119,15,14),(38,17,16,16,15)]
  decide +kernel


private theorem part_31_4_61 : ∀ b, 61≤b → b<73 → R 31 4 b := by
  apply checked_chunk cut (L:=61) (n:=12) [(38,17,16,16,15),(38,17,16,16,15),(38,17,16,16,15),(38,35,33,16,15),(38,35,33,16,15),(38,53,50,16,15),(37,18,17,268,253),(37,19,18,18,17),(37,19,18,18,17),(37,19,18,18,17),(37,19,18,18,17),(37,20,19,18,17)]
  decide +kernel


private theorem part_31_4_73 : ∀ b, 73≤b → b<85 → R 31 4 b := by
  apply checked_chunk cut (L:=73) (n:=12) [(37,20,19,18,17),(37,20,19,18,17),(37,20,19,18,17),(37,61,58,18,17),(37,102,97,18,17),(36,21,20,41,39),(36,21,20,41,39),(36,22,21,21,20),(36,22,21,21,20),(36,22,21,21,20),(36,22,21,21,20),(36,23,22,21,20)]
  decide +kernel


private theorem part_31_4_85 : ∀ b, 85≤b → b<97 → R 31 4 b := by
  apply checked_chunk cut (L:=85) (n:=12) [(36,23,22,21,20),(36,23,22,21,20),(36,23,22,21,20),(36,47,45,21,20),(36,47,45,21,20),(36,71,68,21,20),(36,191,183,21,20),(35,25,24,24,23),(35,25,24,24,23),(35,25,24,24,23),(35,25,24,24,23),(35,26,25,24,23)]
  decide +kernel


private theorem part_31_4_97 : ∀ b, 97≤b → b<109 → R 31 4 b := by
  apply checked_chunk cut (L:=97) (n:=12) [(35,26,25,24,23),(35,26,25,24,23),(35,26,25,24,23),(35,27,26,24,23),(35,27,26,24,23),(35,27,26,24,23),(35,27,26,24,23),(35,28,27,24,23),(35,28,27,24,23),(35,28,27,24,23),(35,28,27,24,23),(35,29,28,24,23)]
  decide +kernel


private theorem part_31_4_109 : ∀ b, 109≤b → b<121 → R 31 4 b := by
  apply checked_chunk cut (L:=109) (n:=12) [(35,29,28,24,23),(35,29,28,24,23),(35,29,28,24,23),(35,117,113,24,23),(34,30,29,88,85),(34,30,29,59,57),(34,30,29,59,57),(34,31,30,30,29),(34,31,30,30,29),(34,31,30,30,29),(34,31,30,30,29),(34,32,31,30,29)]
  decide +kernel


private theorem part_31_4_121 : ∀ b, 121≤b → b<133 → R 31 4 b := by
  apply checked_chunk cut (L:=121) (n:=12) [(34,32,31,30,29),(34,32,31,30,29),(34,32,31,30,29),(34,33,32,30,29),(34,33,32,30,29),(34,33,32,30,29),(34,33,32,30,29),(34,34,33,30,29),(34,34,33,30,29),(34,34,33,30,29),(34,34,33,30,29),(34,35,34,30,29)]
  decide +kernel


private theorem part_31_4_133 : ∀ b, 133≤b → b<145 → R 31 4 b := by
  apply checked_chunk cut (L:=133) (n:=12) [(34,35,34,30,29),(34,35,34,30,29),(34,35,34,30,29),(34,36,35,30,29),(34,36,35,30,29),(34,36,35,30,29),(34,36,35,30,29),(34,37,36,30,29),(34,37,36,30,29),(34,37,36,30,29),(34,37,36,30,29),(34,38,37,30,29)]
  decide +kernel


private theorem part_31_4_145 : ∀ b, 145≤b → b<157 → R 31 4 b := by
  apply checked_chunk cut (L:=145) (n:=12) [(34,38,37,30,29),(34,38,37,30,29),(34,38,37,30,29),(34,229,223,30,29),(33,39,38,115,112),(33,39,38,77,75),(33,39,38,77,75),(33,40,39,39,38),(33,40,39,39,38),(33,40,39,39,38),(33,40,39,39,38),(33,41,40,39,38)]
  decide +kernel


private theorem part_31_4_157 : ∀ b, 157≤b → b<169 → R 31 4 b := by
  apply checked_chunk cut (L:=157) (n:=12) [(33,41,40,39,38),(33,41,40,39,38),(33,41,40,39,38),(33,42,41,39,38),(33,42,41,39,38),(33,42,41,39,38),(33,42,41,39,38),(33,43,42,39,38),(33,43,42,39,38),(33,43,42,39,38),(33,43,42,39,38),(33,44,43,39,38)]
  decide +kernel


private theorem part_31_4_169 : ∀ b, 169≤b → b<181 → R 31 4 b := by
  apply checked_chunk cut (L:=169) (n:=12) [(33,44,43,39,38),(33,44,43,39,38),(33,44,43,39,38),(33,45,44,39,38),(33,45,44,39,38),(33,45,44,39,38),(33,45,44,39,38),(33,46,45,39,38),(33,46,45,39,38),(33,46,45,39,38),(33,46,45,39,38),(33,47,46,39,38)]
  decide +kernel


private theorem part_31_4_181 : ∀ b, 181≤b → b<193 → R 31 4 b := by
  apply checked_chunk cut (L:=181) (n:=12) [(33,47,46,39,38),(33,47,46,39,38),(33,47,46,39,38),(33,48,47,39,38),(33,48,47,39,38),(33,48,47,39,38),(33,48,47,39,38),(33,49,48,39,38),(33,49,48,39,38),(33,49,48,39,38),(33,49,48,39,38),(33,50,49,39,38)]
  decide +kernel


private theorem part_31_4_193 : ∀ b, 193≤b → b<205 → R 31 4 b := by
  apply checked_chunk cut (L:=193) (n:=12) [(33,50,49,39,38),(33,50,49,39,38),(33,50,49,39,38),(33,51,50,39,38),(33,51,50,39,38),(33,51,50,39,38),(33,51,50,39,38),(33,52,51,39,38),(33,52,51,39,38),(33,52,51,39,38),(33,52,51,39,38),(33,53,52,39,38)]
  decide +kernel


private theorem part_31_4_205 : ∀ b, 205≤b → b<217 → R 31 4 b := by
  apply checked_chunk cut (L:=205) (n:=12) [(33,53,52,39,38),(33,53,52,39,38),(33,53,52,39,38),(33,54,53,39,38),(33,54,53,39,38),(33,54,53,39,38),(33,54,53,39,38),(33,55,54,39,38),(33,55,54,39,38),(33,55,54,39,38),(33,55,54,39,38),(33,111,109,39,38)]
  decide +kernel


private theorem part_31_4_217 : ∀ b, 217≤b → b<229 → R 31 4 b := by
  apply checked_chunk cut (L:=217) (n:=12) [(33,111,109,39,38),(33,167,164,39,38),(33,447,439,39,38),(32,57,56,56,55),(32,57,56,56,55),(32,57,56,56,55),(32,57,56,56,55),(32,58,57,56,55),(32,58,57,56,55),(32,58,57,56,55),(32,58,57,56,55),(32,59,58,56,55)]
  decide +kernel


private theorem part_31_4_229 : ∀ b, 229≤b → b<241 → R 31 4 b := by
  apply checked_chunk cut (L:=229) (n:=12) [(32,59,58,56,55),(32,59,58,56,55),(32,59,58,56,55),(32,60,59,56,55),(32,60,59,56,55),(32,60,59,56,55),(32,60,59,56,55),(32,61,60,56,55),(32,61,60,56,55),(32,61,60,56,55),(32,61,60,56,55),(32,62,61,56,55)]
  decide +kernel


private theorem part_31_4_241 : ∀ b, 241≤b → b<253 → R 31 4 b := by
  apply checked_chunk cut (L:=241) (n:=12) [(32,62,61,56,55),(32,62,61,56,55),(32,62,61,56,55),(32,63,62,56,55),(32,63,62,56,55),(32,63,62,56,55),(32,63,62,56,55),(32,64,63,56,55),(32,64,63,56,55),(32,64,63,56,55),(32,64,63,56,55),(32,65,64,56,55)]
  decide +kernel


private theorem part_31_4_253 : ∀ b, 253≤b → b<265 → R 31 4 b := by
  apply checked_chunk cut (L:=253) (n:=12) [(32,65,64,56,55),(32,65,64,56,55),(32,65,64,56,55),(32,66,65,56,55),(32,66,65,56,55),(32,66,65,56,55),(32,66,65,56,55),(32,67,66,56,55),(32,67,66,56,55),(32,67,66,56,55),(32,67,66,56,55),(32,68,67,56,55)]
  decide +kernel


private theorem part_31_4_265 : ∀ b, 265≤b → b<277 → R 31 4 b := by
  apply checked_chunk cut (L:=265) (n:=12) [(32,68,67,56,55),(32,68,67,56,55),(32,68,67,56,55),(32,69,68,56,55),(32,69,68,56,55),(32,69,68,56,55),(32,69,68,56,55),(32,70,69,56,55),(32,70,69,56,55),(32,70,69,56,55),(32,70,69,56,55),(32,71,70,56,55)]
  decide +kernel


private theorem part_31_4_277 : ∀ b, 277≤b → b<289 → R 31 4 b := by
  apply checked_chunk cut (L:=277) (n:=12) [(32,71,70,56,55),(32,71,70,56,55),(32,71,70,56,55),(32,72,71,56,55),(32,72,71,56,55),(32,72,71,56,55),(32,72,71,56,55),(32,73,72,56,55),(32,73,72,56,55),(32,73,72,56,55),(32,73,72,56,55),(32,74,73,56,55)]
  decide +kernel


private theorem part_31_4_289 : ∀ b, 289≤b → b<301 → R 31 4 b := by
  apply checked_chunk cut (L:=289) (n:=12) [(32,74,73,56,55),(32,74,73,56,55),(32,74,73,56,55),(32,75,74,56,55),(32,75,74,56,55),(32,75,74,56,55),(32,75,74,56,55),(32,76,75,56,55),(32,76,75,56,55),(32,76,75,56,55),(32,76,75,56,55),(32,77,76,56,55)]
  decide +kernel


private theorem part_31_4_301 : ∀ b, 301≤b → b<313 → R 31 4 b := by
  apply checked_chunk cut (L:=301) (n:=12) [(32,77,76,56,55),(32,77,76,56,55),(32,77,76,56,55),(32,78,77,56,55),(32,78,77,56,55),(32,78,77,56,55),(32,78,77,56,55),(32,79,78,56,55),(32,79,78,56,55),(32,79,78,56,55),(32,79,78,56,55),(32,80,79,56,55)]
  decide +kernel


private theorem part_31_4_313 : ∀ b, 313≤b → b<325 → R 31 4 b := by
  apply checked_chunk cut (L:=313) (n:=12) [(32,80,79,56,55),(32,80,79,56,55),(32,80,79,56,55),(32,81,80,56,55),(32,81,80,56,55),(32,81,80,56,55),(32,81,80,56,55),(32,82,81,56,55),(32,82,81,56,55),(32,82,81,56,55),(32,82,81,56,55),(32,83,82,56,55)]
  decide +kernel


private theorem part_31_4_325 : ∀ b, 325≤b → b<337 → R 31 4 b := by
  apply checked_chunk cut (L:=325) (n:=12) [(32,83,82,56,55),(32,83,82,56,55),(32,83,82,56,55),(32,84,83,56,55),(32,84,83,56,55),(32,84,83,56,55),(32,84,83,56,55),(32,85,84,56,55),(32,85,84,56,55),(32,85,84,56,55),(32,85,84,56,55),(32,86,85,56,55)]
  decide +kernel


private theorem part_31_4_337 : ∀ b, 337≤b → b<349 → R 31 4 b := by
  apply checked_chunk cut (L:=337) (n:=12) [(32,86,85,56,55),(32,86,85,56,55),(32,86,85,56,55),(32,87,86,56,55),(32,87,86,56,55),(32,87,86,56,55),(32,87,86,56,55),(32,88,87,56,55),(32,88,87,56,55),(32,88,87,56,55),(32,88,87,56,55),(32,89,88,56,55)]
  decide +kernel


private theorem part_31_4_349 : ∀ b, 349≤b → b<361 → R 31 4 b := by
  apply checked_chunk cut (L:=349) (n:=12) [(32,89,88,56,55),(32,89,88,56,55),(32,89,88,56,55),(32,90,89,56,55),(32,90,89,56,55),(32,90,89,56,55),(32,90,89,56,55),(32,91,90,56,55),(32,91,90,56,55),(32,91,90,56,55),(32,91,90,56,55),(32,92,91,56,55)]
  decide +kernel


private theorem part_31_4_361 : ∀ b, 361≤b → b<373 → R 31 4 b := by
  apply checked_chunk cut (L:=361) (n:=12) [(32,92,91,56,55),(32,92,91,56,55),(32,92,91,56,55),(32,93,92,56,55),(32,93,92,56,55),(32,93,92,56,55),(32,93,92,56,55),(32,94,93,56,55),(32,94,93,56,55),(32,94,93,56,55),(32,94,93,56,55),(32,95,94,56,55)]
  decide +kernel


private theorem part_31_4_373 : ∀ b, 373≤b → b<385 → R 31 4 b := by
  apply checked_chunk cut (L:=373) (n:=12) [(32,95,94,56,55),(32,95,94,56,55),(32,95,94,56,55),(32,96,95,56,55),(32,96,95,56,55),(32,96,95,56,55),(32,96,95,56,55),(32,97,96,56,55),(32,97,96,56,55),(32,97,96,56,55),(32,97,96,56,55),(32,98,97,56,55)]
  decide +kernel


private theorem part_31_4_385 : ∀ b, 385≤b → b<397 → R 31 4 b := by
  apply checked_chunk cut (L:=385) (n:=12) [(32,98,97,56,55),(32,98,97,56,55),(32,98,97,56,55),(32,99,98,56,55),(32,99,98,56,55),(32,99,98,56,55),(32,99,98,56,55),(32,100,99,56,55),(32,100,99,56,55),(32,100,99,56,55),(32,100,99,56,55),(32,101,100,56,55)]
  decide +kernel


private theorem part_31_4_397 : ∀ b, 397≤b → b<409 → R 31 4 b := by
  apply checked_chunk cut (L:=397) (n:=12) [(32,101,100,56,55),(32,101,100,56,55),(32,101,100,56,55),(32,102,101,56,55),(32,102,101,56,55),(32,102,101,56,55),(32,102,101,56,55),(32,103,102,56,55),(32,103,102,56,55),(32,103,102,56,55),(32,103,102,56,55),(32,104,103,56,55)]
  decide +kernel


private theorem part_31_4_409 : ∀ b, 409≤b → b<421 → R 31 4 b := by
  apply checked_chunk cut (L:=409) (n:=12) [(32,104,103,56,55),(32,104,103,56,55),(32,104,103,56,55),(32,105,104,56,55),(32,105,104,56,55),(32,105,104,56,55),(32,105,104,56,55),(32,106,105,56,55),(32,106,105,56,55),(32,106,105,56,55),(32,106,105,56,55),(32,107,106,56,55)]
  decide +kernel


private theorem part_31_4_421 : ∀ b, 421≤b → b<433 → R 31 4 b := by
  apply checked_chunk cut (L:=421) (n:=12) [(32,107,106,56,55),(32,107,106,56,55),(32,107,106,56,55),(32,108,107,56,55),(32,108,107,56,55),(32,108,107,56,55),(32,108,107,56,55),(32,109,108,56,55),(32,109,108,56,55),(32,109,108,56,55),(32,109,108,56,55),(32,764,757,56,55)]
  decide +kernel


include far in
private theorem run_31_4 : ∀ b, 0<b → R 31 4 b := by
  intro b hb
  by_cases h : 433≤b
  · exact far 31 4 433 (by decide +kernel) b h
  · exact (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (join_chunks (part_31_4_1 cut) (part_31_4_13 cut)) (join_chunks (part_31_4_25 cut) (part_31_4_37 cut))) (join_chunks (join_chunks (part_31_4_49 cut) (part_31_4_61 cut)) (join_chunks (part_31_4_73 cut) (part_31_4_85 cut)))) (join_chunks (join_chunks (join_chunks (part_31_4_97 cut) (part_31_4_109 cut)) (join_chunks (part_31_4_121 cut) (part_31_4_133 cut))) (join_chunks (join_chunks (part_31_4_145 cut) (part_31_4_157 cut)) (join_chunks (part_31_4_169 cut) (part_31_4_181 cut))))) (join_chunks (join_chunks (join_chunks (join_chunks (part_31_4_193 cut) (part_31_4_205 cut)) (join_chunks (part_31_4_217 cut) (part_31_4_229 cut))) (join_chunks (join_chunks (part_31_4_241 cut) (part_31_4_253 cut)) (join_chunks (part_31_4_265 cut) (part_31_4_277 cut)))) (join_chunks (join_chunks (join_chunks (part_31_4_289 cut) (part_31_4_301 cut)) (join_chunks (part_31_4_313 cut) (part_31_4_325 cut))) (join_chunks (join_chunks (part_31_4_337 cut) (part_31_4_349 cut)) (join_chunks (part_31_4_361 cut) (part_31_4_373 cut)))))) (join_chunks (join_chunks (part_31_4_385 cut) (part_31_4_397 cut)) (join_chunks (part_31_4_409 cut) (part_31_4_421 cut)))) b hb (by omega)


end

theorem small_differences {p q b d : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime)
    (pq : p<q) (hb : 0<b) (he : 0<ε) (pbound : p≤31) (hd : 0<d) (dh : d≤4)
    (ep : (p:ℝ)^ε=(((b+d:ℕ):ℝ)+1)/(b+d:ℕ)) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b)
    (low : q^b<p^(b+d)) : False := by
  let R (u v t : ℕ) := u.Prime → u<q → 0<t → (u:ℝ)^ε=(((t+v:ℕ):ℝ)+1)/(t+v:ℕ) →
    (q:ℝ)^ε=((t:ℝ)+1)/t → q^t<u^(t+v) → False
  have cut : ∀ u v t z i j k l : ℕ, z^j≤u^i → (t+v+1)^i*t^j<(t+1)^j*(t+v)^i →
      u^k≤(z+1)^l → (t+1)^l*(t+v)^k<(t+v+1)^k*t^l → R u v t := by
    intro u v t z i j k l lo lc up uc hu _ ht eu eQ _
    have av : 0<t+v := by omega
    rcases le_or_gt q z with h|h
    · have win:=(OddRay.transported_order hu.pos hq.pos av ht he eu eQ i j).1.mpr lc
      exact win.not_ge ((Nat.pow_le_pow_left h j).trans lo)
    · have win:=(OddRay.transported_order hu.pos hq.pos av ht he eu eQ k l).2.mpr uc
      exact win.not_ge (up.trans (Nat.pow_le_pow_left h l))
  have far : ∀ u v N : ℕ, u^(N+v)≤(u+1)^N → ∀ t, N≤t → R u v t := by
    intro u v N lim t nt _ uq _ _ _ win
    exact win.not_ge (tail_bound uq nt lim)
  suffices all : R p d b from all hp pq hb ep eq low
  have marks : ∀ n∈List.range 32, n.Prime → n∈([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
  have mem := marks p (List.mem_range.mpr (by omega)) hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · interval_cases d

    · exact run_2_1 cut far b hb

    · exact run_2_2 cut far b hb

    · exact run_2_3 cut far b hb

    · exact run_2_4 cut far b hb

  · interval_cases d

    · exact run_3_1 cut far b hb

    · exact run_3_2 cut far b hb

    · exact run_3_3 cut far b hb

    · exact run_3_4 cut far b hb

  · interval_cases d

    · exact run_5_1 cut far b hb

    · exact run_5_2 cut far b hb

    · exact run_5_3 cut far b hb

    · exact run_5_4 cut far b hb

  · interval_cases d

    · exact run_7_1 cut far b hb

    · exact run_7_2 cut far b hb

    · exact run_7_3 cut far b hb

    · exact run_7_4 cut far b hb

  · interval_cases d

    · exact run_11_1 cut far b hb

    · exact run_11_2 cut far b hb

    · exact run_11_3 cut far b hb

    · exact run_11_4 cut far b hb

  · interval_cases d

    · exact run_13_1 cut far b hb

    · exact run_13_2 cut far b hb

    · exact run_13_3 cut far b hb

    · exact run_13_4 cut far b hb

  · interval_cases d

    · exact run_17_1 cut far b hb

    · exact run_17_2 cut far b hb

    · exact run_17_3 cut far b hb

    · exact run_17_4 cut far b hb

  · interval_cases d

    · exact run_19_1 cut far b hb

    · exact run_19_2 cut far b hb

    · exact run_19_3 cut far b hb

    · exact run_19_4 cut far b hb

  · interval_cases d

    · exact run_23_1 cut far b hb

    · exact run_23_2 cut far b hb

    · exact run_23_3 cut far b hb

    · exact run_23_4 cut far b hb

  · interval_cases d

    · exact run_29_1 cut far b hb

    · exact run_29_2 cut far b hb

    · exact run_29_3 cut far b hb

    · exact run_29_4 cut far b hb

  · interval_cases d

    · exact run_31_1 cut far b hb

    · exact run_31_2 cut far b hb

    · exact run_31_3 cut far b hb

    · exact run_31_4 cut far b hb


end OMA.R_oeis_a000705_R5.FreeGap

namespace ThresholdGap.OddSmall
private theorem next_bound {p k M V c d N Q n : ℕ} (pp : 2≤p) (lp : Real.log p ≤ 4)
    (vp : 0<V) (vh : V≤(k+1)^2) (old : k<N) (sq : N^2=Q)
    (qd : Q<d) (co : c.Coprime d) (good : 2*Q*|(d:ℝ)*Real.log p-c|≤1)
    (size : 600*d*Q^2<p^n)
    (cut : (p:ℝ)^k*|(V:ℝ)*Real.log p-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log p))^2) : k<n := by
  have vq : (k+1)^2≤Q := sq ▸ Nat.pow_le_pow_left (show k+1≤N by omega) _
  have low:=rational_mesh (M:=M) vp (vh.trans vq) qd co good
  have lp0 := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast (show 1≤p by omega))
  have t:=mul_le_mul (show ((k:ℝ)+1)^2≤Q by exact_mod_cast vq) (show 1+Real.log p≤5 by linarith)
    (by linarith : 0≤1+Real.log p) (show 0≤(Q:ℝ) by positivity)
  have z:=pow_le_pow_left₀ (mul_nonneg (sq_nonneg ((k:ℝ)+1)) (by linarith : 0≤1+Real.log p)) t 2
  have pw : (p:ℝ)^k≤600*d*(Q:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left low (show 0≤(p:ℝ)^k by positivity),
      mul_le_mul_of_nonneg_left (show (p:ℝ)^k*|(V:ℝ)*Real.log p-M| ≤ 300*(Q:ℝ)^2 by nlinarith only [cut,z])
        (show 0≤2*(d:ℝ) by positivity)]
  have nn : p^k≤600*d*Q^2 := by exact_mod_cast pw
  by_contra! bad
  exact (nn.trans_lt size).not_ge (Nat.pow_le_pow_right (by omega) bad)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_3 : (((1765401882551225452024058339263501782567892822779819501416509:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 3 ∧
    Real.log 3 ≤ (((1765401882551225452024058339263501782567892822779819501416511:ℚ)/2^200 : ℚ):ℝ) := by
  have w:=atanh_interval (x:=(1/5:ℚ)) (n:=75) (lo:=(651557307838593732477802188165954476234620529230728750678707:ℚ)/2^200) (hi:=(651557307838593732477802188165954476234620529230728750678708:ℚ)/2^200)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have ident : (1+(((1/5:ℚ):ℝ)))/(1-(((1/5:ℚ):ℝ)))=(3:ℝ)/2^1 := by norm_num
  rw [ident,Real.log_div (by norm_num) (by positivity),Real.log_pow] at w
  have h:=box200
  norm_num at h w ⊢
  constructor <;> linarith only [h.1,h.2,w.1,w.2]


theorem cap_3 {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (3:ℝ)^k * |(V:ℝ)*Real.log 3-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 3))^2) : k<24 := by
  have bb:=box_3
  norm_num at bb
  have lp : Real.log 3≤4 := by linarith only [bb.2]

  have k1 : k<146 := by
    apply next_bound (p:=3) (M:=M) (N:=68719476736) (Q:=4722366482869645213696) (c:=272332019427934130507819) (d:=247887286749807618988329) (by decide) lp vp vh k0 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_3 (by decide +kernel) (by decide +kernel)

  have k2 : k<34 := by
    apply next_bound (p:=3) (M:=M) (N:=146) (Q:=21316) (c:=24621) (d:=22411) (by decide) lp vp vh k1 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_3 (by decide +kernel) (by decide +kernel)

  have k3 : k<26 := by
    apply next_bound (p:=3) (M:=M) (N:=34) (Q:=1156) (c:=1504) (d:=1369) (by decide) lp vp vh k2 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_3 (by decide +kernel) (by decide +kernel)

  have k4 : k<25 := by
    apply next_bound (p:=3) (M:=M) (N:=26) (Q:=676) (c:=1504) (d:=1369) (by decide) lp vp vh k3 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_3 (by decide +kernel) (by decide +kernel)

  have k5 : k<24 := by
    apply next_bound (p:=3) (M:=M) (N:=25) (Q:=625) (c:=713) (d:=649) (by decide) lp vp vh k4 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_3 (by decide +kernel) (by decide +kernel)

  exact k5


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_5 : (((2586267011363125303269599397760665727917844228646714408307844:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 5 ∧
    Real.log 5 ≤ (((2586267011363125303269599397760665727917844228646714408307847:ℚ)/2^200 : ℚ):ℝ) := by
  have w:=atanh_interval (x:=(1/9:ℚ)) (n:=75) (lo:=(358577861937861864177087095565571115251299641548532906832240:ℚ)/2^200) (hi:=(358577861937861864177087095565571115251299641548532906832241:ℚ)/2^200)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have ident : (1+(((1/9:ℚ):ℝ)))/(1-(((1/9:ℚ):ℝ)))=(5:ℝ)/2^2 := by norm_num
  rw [ident,Real.log_div (by norm_num) (by positivity),Real.log_pow] at w
  have h:=box200
  norm_num at h w ⊢
  constructor <;> linarith only [h.1,h.2,w.1,w.2]


theorem cap_5 {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (5:ℝ)^k * |(V:ℝ)*Real.log 5-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 5))^2) : k<16 := by
  have bb:=box_5
  norm_num at bb
  have lp : Real.log 5≤4 := by linarith only [bb.2]

  have k1 : k<98 := by
    apply next_bound (p:=5) (M:=M) (N:=68719476736) (Q:=4722366482869645213696) (c:=10538335425683244926981) (d:=6547835952084137861018) (by decide) lp vp vh k0 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_5 (by decide +kernel) (by decide +kernel)

  have k2 : k<24 := by
    apply next_bound (p:=5) (M:=M) (N:=98) (Q:=9604) (c:=940945) (d:=584642) (by decide) lp vp vh k1 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_5 (by decide +kernel) (by decide +kernel)

  have k3 : k<17 := by
    apply next_bound (p:=5) (M:=M) (N:=24) (Q:=576) (c:=1603) (d:=996) (by decide) lp vp vh k2 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_5 (by decide +kernel) (by decide +kernel)

  have k4 : k<16 := by
    apply next_bound (p:=5) (M:=M) (N:=17) (Q:=289) (c:=1603) (d:=996) (by decide) lp vp vh k3 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_5 (by decide +kernel) (by decide +kernel)

  exact k4


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_7 : (((3126957049226665415996906870468932464156229218068051429161646:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 7 ∧
    Real.log 7 ≤ (((3126957049226665415996906870468932464156229218068051429161649:ℚ)/2^200 : ℚ):ℝ) := by
  have w:=atanh_interval (x:=(3/11:ℚ)) (n:=75) (lo:=(899267899801401976904394568273837851489684630969869927686042:ℚ)/2^200) (hi:=(899267899801401976904394568273837851489684630969869927686043:ℚ)/2^200)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have ident : (1+(((3/11:ℚ):ℝ)))/(1-(((3/11:ℚ):ℝ)))=(7:ℝ)/2^2 := by norm_num
  rw [ident,Real.log_div (by norm_num) (by positivity),Real.log_pow] at w
  have h:=box200
  norm_num at h w ⊢
  constructor <;> linarith only [h.1,h.2,w.1,w.2]


theorem cap_7 {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (7:ℝ)^k * |(V:ℝ)*Real.log 7-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 7))^2) : k<12 := by
  have bb:=box_7
  norm_num at bb
  have lp : Real.log 7≤4 := by linarith only [bb.2]

  have k1 : k<81 := by
    apply next_bound (p:=7) (M:=M) (N:=68719476736) (Q:=4722366482869645213696) (c:=12198813900245047448767) (d:=6268950242213003171571) (by decide) lp vp vh k0 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_7 (by decide +kernel) (by decide +kernel)

  have k2 : k<18 := by
    apply next_bound (p:=7) (M:=M) (N:=81) (Q:=6561) (c:=17628) (d:=9059) (by decide) lp vp vh k1 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_7 (by decide +kernel) (by decide +kernel)

  have k3 : k<13 := by
    apply next_bound (p:=7) (M:=M) (N:=18) (Q:=324) (c:=1403) (d:=721) (by decide) lp vp vh k2 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_7 (by decide +kernel) (by decide +kernel)

  have k4 : k<12 := by
    apply next_bound (p:=7) (M:=M) (N:=13) (Q:=169) (c:=1403) (d:=721) (by decide) lp vp vh k3 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_7 (by decide +kernel) (by decide +kernel)

  exact k4


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_11 : (((3853269140008491525884933774032936547648825063884158884627795:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 11 ∧
    Real.log 11 ≤ (((3853269140008491525884933774032936547648825063884158884627799:ℚ)/2^200 : ℚ):ℝ) := by
  have w:=atanh_interval (x:=(3/19:ℚ)) (n:=75) (lo:=(511735415870596367246165320740294628649008183236886632414389:ℚ)/2^200) (hi:=(511735415870596367246165320740294628649008183236886632414390:ℚ)/2^200)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have ident : (1+(((3/19:ℚ):ℝ)))/(1-(((3/19:ℚ):ℝ)))=(11:ℝ)/2^3 := by norm_num
  rw [ident,Real.log_div (by norm_num) (by positivity),Real.log_pow] at w
  have h:=box200
  norm_num at h w ⊢
  constructor <;> linarith only [h.1,h.2,w.1,w.2]


theorem cap_11 {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (11:ℝ)^k * |(V:ℝ)*Real.log 11-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 11))^2) : k<9 := by
  have bb:=box_11
  norm_num at bb
  have lp : Real.log 11≤4 := by linarith only [bb.2]

  have k1 : k<66 := by
    apply next_bound (p:=11) (M:=M) (N:=68719476736) (Q:=4722366482869645213696) (c:=58060905379241466084893) (d:=24213278218561956437277) (by decide) lp vp vh k0 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_11 (by decide +kernel) (by decide +kernel)

  have k2 : k<14 := by
    apply next_bound (p:=11) (M:=M) (N:=66) (Q:=4356) (c:=65851) (d:=27462) (by decide) lp vp vh k1 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_11 (by decide +kernel) (by decide +kernel)

  have k3 : k<10 := by
    apply next_bound (p:=11) (M:=M) (N:=14) (Q:=196) (c:=1139) (d:=475) (by decide) lp vp vh k2 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_11 (by decide +kernel) (by decide +kernel)

  have k4 : k<9 := by
    apply next_bound (p:=11) (M:=M) (N:=10) (Q:=100) (c:=458) (d:=191) (by decide) lp vp vh k3 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_11 (by decide +kernel) (by decide +kernel)

  exact k4


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_13 : (((4121714704102595588708077410439607561378264666854728097479304:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 13 ∧
    Real.log 13 ≤ (((4121714704102595588708077410439607561378264666854728097479308:ℚ)/2^200 : ℚ):ℝ) := by
  have w:=atanh_interval (x:=(5/21:ℚ)) (n:=75) (lo:=(780180979964700430069308957146965642378447786207455845265898:ℚ)/2^200) (hi:=(780180979964700430069308957146965642378447786207455845265899:ℚ)/2^200)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have ident : (1+(((5/21:ℚ):ℝ)))/(1-(((5/21:ℚ):ℝ)))=(13:ℝ)/2^3 := by norm_num
  rw [ident,Real.log_div (by norm_num) (by positivity),Real.log_pow] at w
  have h:=box200
  norm_num at h w ⊢
  constructor <;> linarith only [h.1,h.2,w.1,w.2]


theorem cap_13 {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (13:ℝ)^k * |(V:ℝ)*Real.log 13-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 13))^2) : k<8 := by
  have bb:=box_13
  norm_num at bb
  have lp : Real.log 13≤4 := by linarith only [bb.2]

  have k1 : k<61 := by
    apply next_bound (p:=13) (M:=M) (N:=68719476736) (Q:=4722366482869645213696) (c:=15102826303666721456501) (d:=5888157697824331886518) (by decide) lp vp vh k0 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_13 (by decide +kernel) (by decide +kernel)

  have k2 : k<14 := by
    apply next_bound (p:=13) (M:=M) (N:=61) (Q:=3721) (c:=275019) (d:=107222) (by decide) lp vp vh k1 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_13 (by decide +kernel) (by decide +kernel)

  have k3 : k<9 := by
    apply next_bound (p:=13) (M:=M) (N:=14) (Q:=196) (c:=849) (d:=331) (by decide) lp vp vh k2 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_13 (by decide +kernel) (by decide +kernel)

  have k4 : k<8 := by
    apply next_bound (p:=13) (M:=M) (N:=9) (Q:=81) (c:=395) (d:=154) (by decide) lp vp vh k3 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_13 (by decide +kernel) (by decide +kernel)

  exact k4


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_17 : (((4552798310066169598683817440832187504982514361113856287067289:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 17 ∧
    Real.log 17 ≤ (((4552798310066169598683817440832187504982514361113856287067294:ℚ)/2^200 : ℚ):ℝ) := by
  have w:=atanh_interval (x:=(1/33:ℚ)) (n:=75) (lo:=(97420011215642720498792836441998279649425186917493284116081:ℚ)/2^200) (hi:=(97420011215642720498792836441998279649425186917493284116082:ℚ)/2^200)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have ident : (1+(((1/33:ℚ):ℝ)))/(1-(((1/33:ℚ):ℝ)))=(17:ℝ)/2^4 := by norm_num
  rw [ident,Real.log_div (by norm_num) (by positivity),Real.log_pow] at w
  have h:=box200
  norm_num at h w ⊢
  constructor <;> linarith only [h.1,h.2,w.1,w.2]


theorem cap_17 {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (17:ℝ)^k * |(V:ℝ)*Real.log 17-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 17))^2) : k<8 := by
  have bb:=box_17
  norm_num at bb
  have lp : Real.log 17≤4 := by linarith only [bb.2]

  have k1 : k<57 := by
    apply next_bound (p:=17) (M:=M) (N:=68719476736) (Q:=4722366482869645213696) (c:=173259777148547108862831) (d:=61153099364023509738727) (by decide) lp vp vh k0 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_17 (by decide +kernel) (by decide +kernel)

  have k2 : k<11 := by
    apply next_bound (p:=17) (M:=M) (N:=57) (Q:=3249) (c:=11806) (d:=4167) (by decide) lp vp vh k1 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_17 (by decide +kernel) (by decide +kernel)

  have k3 : k<9 := by
    apply next_bound (p:=17) (M:=M) (N:=11) (Q:=121) (c:=3924) (d:=1385) (by decide) lp vp vh k2 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_17 (by decide +kernel) (by decide +kernel)

  have k4 : k<8 := by
    apply next_bound (p:=17) (M:=M) (N:=9) (Q:=81) (c:=3924) (d:=1385) (by decide) lp vp vh k3 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_17 (by decide +kernel) (by decide +kernel)

  exact k4


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_19 : (((4731531014621657645780176759168996060554070664824569502558184:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 19 ∧
    Real.log 19 ≤ (((4731531014621657645780176759168996060554070664824569502558189:ℚ)/2^200 : ℚ):ℝ) := by
  have w:=atanh_interval (x:=(3/35:ℚ)) (n:=75) (lo:=(276152715771130767595152154778806835220981490628206499606976:ℚ)/2^200) (hi:=(276152715771130767595152154778806835220981490628206499606977:ℚ)/2^200)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have ident : (1+(((3/35:ℚ):ℝ)))/(1-(((3/35:ℚ):ℝ)))=(19:ℝ)/2^4 := by norm_num
  rw [ident,Real.log_div (by norm_num) (by positivity),Real.log_pow] at w
  have h:=box200
  norm_num at h w ⊢
  constructor <;> linarith only [h.1,h.2,w.1,w.2]


theorem cap_19 {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (19:ℝ)^k * |(V:ℝ)*Real.log 19-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 19))^2) : k<9 := by
  have bb:=box_19
  norm_num at bb
  have lp : Real.log 19≤4 := by linarith only [bb.2]

  have k1 : k<54 := by
    apply next_bound (p:=19) (M:=M) (N:=68719476736) (Q:=4722366482869645213696) (c:=19555054033049723072112) (d:=6641351432789985995005) (by decide) lp vp vh k0 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_19 (by decide +kernel) (by decide +kernel)

  have k2 : k<11 := by
    apply next_bound (p:=19) (M:=M) (N:=54) (Q:=2916) (c:=29889) (d:=10151) (by decide) lp vp vh k1 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_19 (by decide +kernel) (by decide +kernel)

  have k3 : k<9 := by
    apply next_bound (p:=19) (M:=M) (N:=11) (Q:=121) (c:=29889) (d:=10151) (by decide) lp vp vh k2 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_19 (by decide +kernel) (by decide +kernel)

  exact k3


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_23 : (((5038544943130563957671927042267318474704226345517856595145188:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 23 ∧
    Real.log 23 ≤ (((5038544943130563957671927042267318474704226345517856595145193:ℚ)/2^200 : ℚ):ℝ) := by
  have w:=atanh_interval (x:=(7/39:ℚ)) (n:=75) (lo:=(583166644280037079486902437877129249371137171321493592193980:ℚ)/2^200) (hi:=(583166644280037079486902437877129249371137171321493592193981:ℚ)/2^200)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have ident : (1+(((7/39:ℚ):ℝ)))/(1-(((7/39:ℚ):ℝ)))=(23:ℝ)/2^4 := by norm_num
  rw [ident,Real.log_div (by norm_num) (by positivity),Real.log_pow] at w
  have h:=box200
  norm_num at h w ⊢
  constructor <;> linarith only [h.1,h.2,w.1,w.2]


theorem cap_23 {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (23:ℝ)^k * |(V:ℝ)*Real.log 23-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 23))^2) : k<6 := by
  have bb:=box_23
  norm_num at bb
  have lp : Real.log 23≤4 := by linarith only [bb.2]

  have k1 : k<50 := by
    apply next_bound (p:=23) (M:=M) (N:=68719476736) (Q:=4722366482869645213696) (c:=18904147809380385722253) (d:=6029080746933691029116) (by decide) lp vp vh k0 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_23 (by decide +kernel) (by decide +kernel)

  have k2 : k<10 := by
    apply next_bound (p:=23) (M:=M) (N:=50) (Q:=2500) (c:=27376) (d:=8731) (by decide) lp vp vh k1 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_23 (by decide +kernel) (by decide +kernel)

  have k3 : k<7 := by
    apply next_bound (p:=23) (M:=M) (N:=10) (Q:=100) (c:=486) (d:=155) (by decide) lp vp vh k2 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_23 (by decide +kernel) (by decide +kernel)

  have k4 : k<6 := by
    apply next_bound (p:=23) (M:=M) (N:=7) (Q:=49) (c:=185) (d:=59) (by decide) lp vp vh k3 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_23 (by decide +kernel) (by decide +kernel)

  exact k4


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_29 : (((5411035775479917994538186837335249238791730666218938216695656:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 29 ∧
    Real.log 29 ≤ (((5411035775479917994538186837335249238791730666218938216695661:ℚ)/2^200 : ℚ):ℝ) := by
  have w:=atanh_interval (x:=(13/45:ℚ)) (n:=75) (lo:=(955657476629391116353162232945060013458641492022575213744448:ℚ)/2^200) (hi:=(955657476629391116353162232945060013458641492022575213744449:ℚ)/2^200)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have ident : (1+(((13/45:ℚ):ℝ)))/(1-(((13/45:ℚ):ℝ)))=(29:ℝ)/2^4 := by norm_num
  rw [ident,Real.log_div (by norm_num) (by positivity),Real.log_pow] at w
  have h:=box200
  norm_num at h w ⊢
  constructor <;> linarith only [h.1,h.2,w.1,w.2]


theorem cap_29 {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (29:ℝ)^k * |(V:ℝ)*Real.log 29-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 29))^2) : k<6 := by
  have bb:=box_29
  norm_num at bb
  have lp : Real.log 29≤4 := by linarith only [bb.2]

  have k1 : k<48 := by
    apply next_bound (p:=29) (M:=M) (N:=68719476736) (Q:=4722366482869645213696) (c:=3107790773703248380213055) (d:=922933692379422438879634) (by decide) lp vp vh k0 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_29 (by decide +kernel) (by decide +kernel)

  have k2 : k<10 := by
    apply next_bound (p:=29) (M:=M) (N:=48) (Q:=2304) (c:=17483) (d:=5192) (by decide) lp vp vh k1 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_29 (by decide +kernel) (by decide +kernel)

  have k3 : k<7 := by
    apply next_bound (p:=29) (M:=M) (N:=10) (Q:=100) (c:=1256) (d:=373) (by decide) lp vp vh k2 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_29 (by decide +kernel) (by decide +kernel)

  have k4 : k<6 := by
    apply next_bound (p:=29) (M:=M) (N:=7) (Q:=49) (c:=1256) (d:=373) (by decide) lp vp vh k3 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_29 (by decide +kernel) (by decide +kernel)

  exact k4


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem box_31 : (((5518204682385758227784534432298638243922948911495012439282891:ℚ)/2^200 : ℚ):ℝ) ≤ Real.log 31 ∧
    Real.log 31 ≤ (((5518204682385758227784534432298638243922948911495012439282896:ℚ)/2^200 : ℚ):ℝ) := by
  have w:=atanh_interval (x:=(15/47:ℚ)) (n:=75) (lo:=(1062826383535231349599509827908449018589859737298649436331683:ℚ)/2^200) (hi:=(1062826383535231349599509827908449018589859737298649436331684:ℚ)/2^200)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have ident : (1+(((15/47:ℚ):ℝ)))/(1-(((15/47:ℚ):ℝ)))=(31:ℝ)/2^4 := by norm_num
  rw [ident,Real.log_div (by norm_num) (by positivity),Real.log_pow] at w
  have h:=box200
  norm_num at h w ⊢
  constructor <;> linarith only [h.1,h.2,w.1,w.2]


theorem cap_31 {k M V : ℕ} (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (31:ℝ)^k * |(V:ℝ)*Real.log 31-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log 31))^2) : k<6 := by
  have bb:=box_31
  norm_num at bb
  have lp : Real.log 31≤4 := by linarith only [bb.2]

  have k1 : k<46 := by
    apply next_bound (p:=31) (M:=M) (N:=68719476736) (Q:=4722366482869645213696) (c:=22420007310658247108099) (d:=6528855809764047455600) (by decide) lp vp vh k0 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_31 (by decide +kernel) (by decide +kernel)

  have k2 : k<9 := by
    apply next_bound (p:=31) (M:=M) (N:=46) (Q:=2116) (c:=15580) (d:=4537) (by decide) lp vp vh k1 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_31 (by decide +kernel) (by decide +kernel)

  have k3 : k<7 := by
    apply next_bound (p:=31) (M:=M) (N:=9) (Q:=81) (c:=2445) (d:=712) (by decide) lp vp vh k2 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_31 (by decide +kernel) (by decide +kernel)

  have k4 : k<6 := by
    apply next_bound (p:=31) (M:=M) (N:=7) (Q:=49) (c:=182) (d:=53) (by decide) lp vp vh k3 (by decide) (by decide) (by decide) _ (by decide +kernel) cut
    exact mesh_from_box box_31 (by decide +kernel) (by decide +kernel)

  exact k4


end ThresholdGap.OddSmall

namespace ThresholdGap.OddSmall
section
variable {rows : ℕ → ℕ → ℕ → ℕ → Bool}
variable (form : rows = fun (p L H k : ℕ) =>
  let U:=p^k
  let R:=10^9
  let T:=300*R*(k+1)^4
  [1,k].all fun x =>
    let V:=x*(k-1)
    (List.range' 1 (4*(k+1)^2)).all fun z =>
      if U*V*L≤U*2*z*R+T ∧ U*2*z*R≤U*V*H+T then
        (List.range' 1 z.sqrt).all fun t =>
          if t∣z then [t,z/t].all fun n =>
            let j:=z/n
            let q:=U-n
            [0,1].all fun s =>
              let b:=(j*q-s)/x
              let B:=2*b+1
              !(q%2=1 && j*q=x*b+s && 33≤b && (p∣k*b || p∣k*b+1 || p∣b || p∣b+1) &&
                R*B*n<U*(k-1)*H && (2*B*(k-1)-k)*L*q<2*R*B^2*n)
          else true
      else true)
include form

set_option maxRecDepth 16384 in
private theorem row_3_4 : rows 3 1098612288 1098612289 4=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_5 : rows 3 1098612288 1098612289 5=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_6 : rows 3 1098612288 1098612289 6=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_7 : rows 3 1098612288 1098612289 7=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_8 : rows 3 1098612288 1098612289 8=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_9 : rows 3 1098612288 1098612289 9=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_10 : rows 3 1098612288 1098612289 10=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_11 : rows 3 1098612288 1098612289 11=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_12 : rows 3 1098612288 1098612289 12=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_13 : rows 3 1098612288 1098612289 13=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_14 : rows 3 1098612288 1098612289 14=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_15 : rows 3 1098612288 1098612289 15=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_16 : rows 3 1098612288 1098612289 16=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_17 : rows 3 1098612288 1098612289 17=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_18 : rows 3 1098612288 1098612289 18=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_19 : rows 3 1098612288 1098612289 19=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_20 : rows 3 1098612288 1098612289 20=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_21 : rows 3 1098612288 1098612289 21=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_22 : rows 3 1098612288 1098612289 22=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_3_23 : rows 3 1098612288 1098612289 23=true := by rw [form];decide +kernel

private theorem rows_3 {k : ℕ} (kle : 4≤k) (ku : k<24) : rows 3 1098612288 1098612289 k=true := by
  interval_cases k

  · exact row_3_4 form

  · exact row_3_5 form

  · exact row_3_6 form

  · exact row_3_7 form

  · exact row_3_8 form

  · exact row_3_9 form

  · exact row_3_10 form

  · exact row_3_11 form

  · exact row_3_12 form

  · exact row_3_13 form

  · exact row_3_14 form

  · exact row_3_15 form

  · exact row_3_16 form

  · exact row_3_17 form

  · exact row_3_18 form

  · exact row_3_19 form

  · exact row_3_20 form

  · exact row_3_21 form

  · exact row_3_22 form

  · exact row_3_23 form

set_option maxRecDepth 16384 in
private theorem row_5_4 : rows 5 1609437912 1609437913 4=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_5 : rows 5 1609437912 1609437913 5=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_6 : rows 5 1609437912 1609437913 6=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_7 : rows 5 1609437912 1609437913 7=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_8 : rows 5 1609437912 1609437913 8=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_9 : rows 5 1609437912 1609437913 9=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_10 : rows 5 1609437912 1609437913 10=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_11 : rows 5 1609437912 1609437913 11=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_12 : rows 5 1609437912 1609437913 12=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_13 : rows 5 1609437912 1609437913 13=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_14 : rows 5 1609437912 1609437913 14=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_5_15 : rows 5 1609437912 1609437913 15=true := by rw [form];decide +kernel

private theorem rows_5 {k : ℕ} (kle : 4≤k) (ku : k<16) : rows 5 1609437912 1609437913 k=true := by
  interval_cases k

  · exact row_5_4 form

  · exact row_5_5 form

  · exact row_5_6 form

  · exact row_5_7 form

  · exact row_5_8 form

  · exact row_5_9 form

  · exact row_5_10 form

  · exact row_5_11 form

  · exact row_5_12 form

  · exact row_5_13 form

  · exact row_5_14 form

  · exact row_5_15 form

set_option maxRecDepth 16384 in
private theorem row_7_4 : rows 7 1945910149 1945910150 4=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_7_5 : rows 7 1945910149 1945910150 5=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_7_6 : rows 7 1945910149 1945910150 6=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_7_7 : rows 7 1945910149 1945910150 7=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_7_8 : rows 7 1945910149 1945910150 8=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_7_9 : rows 7 1945910149 1945910150 9=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_7_10 : rows 7 1945910149 1945910150 10=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_7_11 : rows 7 1945910149 1945910150 11=true := by rw [form];decide +kernel

private theorem rows_7 {k : ℕ} (kle : 4≤k) (ku : k<12) : rows 7 1945910149 1945910150 k=true := by
  interval_cases k

  · exact row_7_4 form

  · exact row_7_5 form

  · exact row_7_6 form

  · exact row_7_7 form

  · exact row_7_8 form

  · exact row_7_9 form

  · exact row_7_10 form

  · exact row_7_11 form

set_option maxRecDepth 16384 in
private theorem row_11_4 : rows 11 2397895272 2397895273 4=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_11_5 : rows 11 2397895272 2397895273 5=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_11_6 : rows 11 2397895272 2397895273 6=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_11_7 : rows 11 2397895272 2397895273 7=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_11_8 : rows 11 2397895272 2397895273 8=true := by rw [form];decide +kernel

private theorem rows_11 {k : ℕ} (kle : 4≤k) (ku : k<9) : rows 11 2397895272 2397895273 k=true := by
  interval_cases k

  · exact row_11_4 form

  · exact row_11_5 form

  · exact row_11_6 form

  · exact row_11_7 form

  · exact row_11_8 form

set_option maxRecDepth 16384 in
private theorem row_13_4 : rows 13 2564949357 2564949358 4=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_13_5 : rows 13 2564949357 2564949358 5=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_13_6 : rows 13 2564949357 2564949358 6=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_13_7 : rows 13 2564949357 2564949358 7=true := by rw [form];decide +kernel

private theorem rows_13 {k : ℕ} (kle : 4≤k) (ku : k<8) : rows 13 2564949357 2564949358 k=true := by
  interval_cases k

  · exact row_13_4 form

  · exact row_13_5 form

  · exact row_13_6 form

  · exact row_13_7 form

set_option maxRecDepth 16384 in
private theorem row_17_4 : rows 17 2833213344 2833213345 4=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_17_5 : rows 17 2833213344 2833213345 5=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_17_6 : rows 17 2833213344 2833213345 6=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_17_7 : rows 17 2833213344 2833213345 7=true := by rw [form];decide +kernel

private theorem rows_17 {k : ℕ} (kle : 4≤k) (ku : k<8) : rows 17 2833213344 2833213345 k=true := by
  interval_cases k

  · exact row_17_4 form

  · exact row_17_5 form

  · exact row_17_6 form

  · exact row_17_7 form

set_option maxRecDepth 16384 in
private theorem row_19_4 : rows 19 2944438979 2944438980 4=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_19_5 : rows 19 2944438979 2944438980 5=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_19_6 : rows 19 2944438979 2944438980 6=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_19_7 : rows 19 2944438979 2944438980 7=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_19_8 : rows 19 2944438979 2944438980 8=true := by rw [form];decide +kernel

private theorem rows_19 {k : ℕ} (kle : 4≤k) (ku : k<9) : rows 19 2944438979 2944438980 k=true := by
  interval_cases k

  · exact row_19_4 form

  · exact row_19_5 form

  · exact row_19_6 form

  · exact row_19_7 form

  · exact row_19_8 form

set_option maxRecDepth 16384 in
private theorem row_23_4 : rows 23 3135494215 3135494216 4=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_23_5 : rows 23 3135494215 3135494216 5=true := by rw [form];decide +kernel

private theorem rows_23 {k : ℕ} (kle : 4≤k) (ku : k<6) : rows 23 3135494215 3135494216 k=true := by
  interval_cases k

  · exact row_23_4 form

  · exact row_23_5 form

set_option maxRecDepth 16384 in
private theorem row_29_4 : rows 29 3367295829 3367295830 4=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_29_5 : rows 29 3367295829 3367295830 5=true := by rw [form];decide +kernel

private theorem rows_29 {k : ℕ} (kle : 4≤k) (ku : k<6) : rows 29 3367295829 3367295830 k=true := by
  interval_cases k

  · exact row_29_4 form

  · exact row_29_5 form

set_option maxRecDepth 16384 in
private theorem row_31_4 : rows 31 3433987204 3433987205 4=true := by rw [form];decide +kernel

set_option maxRecDepth 16384 in
private theorem row_31_5 : rows 31 3433987204 3433987205 5=true := by rw [form];decide +kernel

private theorem rows_31 {k : ℕ} (kle : 4≤k) (ku : k<6) : rows 31 3433987204 3433987205 k=true := by
  interval_cases k

  · exact row_31_4 form

  · exact row_31_5 form

theorem odd_data {p k M V : ℕ} (hp : p.Prime) (small : p≤31) (odd : 2<p) (klo : 4≤k)
    (k0 : k<2^36) (vp : 0<V) (vh : V≤(k+1)^2)
    (cut : (p:ℝ)^k * |(V:ℝ)*Real.log p-M| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log p))^2) :
    ∃ L H : ℕ, (L:ℝ)≤10^9*Real.log p ∧ (10:ℝ)^9*Real.log p≤H ∧ rows p L H k=true := by
  have chk : ∀ n∈List.range 32, n.Prime → 2<n → n∈([3,5,7,11,13,17,19,23,29,31] : List ℕ) := by decide +kernel
  have mem:=chk p (List.mem_range.mpr (by omega)) hp odd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · refine ⟨1098612288,1098612289,?_,?_,rows_3 form klo (cap_3 k0 vp vh cut)⟩ <;>
      have h:=box_3 <;> norm_num at h ⊢ <;> linarith only [h.1,h.2]

  · refine ⟨1609437912,1609437913,?_,?_,rows_5 form klo (cap_5 k0 vp vh cut)⟩ <;>
      have h:=box_5 <;> norm_num at h ⊢ <;> linarith only [h.1,h.2]

  · refine ⟨1945910149,1945910150,?_,?_,rows_7 form klo (cap_7 k0 vp vh cut)⟩ <;>
      have h:=box_7 <;> norm_num at h ⊢ <;> linarith only [h.1,h.2]

  · refine ⟨2397895272,2397895273,?_,?_,rows_11 form klo (cap_11 k0 vp vh cut)⟩ <;>
      have h:=box_11 <;> norm_num at h ⊢ <;> linarith only [h.1,h.2]

  · refine ⟨2564949357,2564949358,?_,?_,rows_13 form klo (cap_13 k0 vp vh cut)⟩ <;>
      have h:=box_13 <;> norm_num at h ⊢ <;> linarith only [h.1,h.2]

  · refine ⟨2833213344,2833213345,?_,?_,rows_17 form klo (cap_17 k0 vp vh cut)⟩ <;>
      have h:=box_17 <;> norm_num at h ⊢ <;> linarith only [h.1,h.2]

  · refine ⟨2944438979,2944438980,?_,?_,rows_19 form klo (cap_19 k0 vp vh cut)⟩ <;>
      have h:=box_19 <;> norm_num at h ⊢ <;> linarith only [h.1,h.2]

  · refine ⟨3135494215,3135494216,?_,?_,rows_23 form klo (cap_23 k0 vp vh cut)⟩ <;>
      have h:=box_23 <;> norm_num at h ⊢ <;> linarith only [h.1,h.2]

  · refine ⟨3367295829,3367295830,?_,?_,rows_29 form klo (cap_29 k0 vp vh cut)⟩ <;>
      have h:=box_29 <;> norm_num at h ⊢ <;> linarith only [h.1,h.2]

  · refine ⟨3433987204,3433987205,?_,?_,rows_31 form klo (cap_31 k0 vp vh cut)⟩ <;>
      have h:=box_31 <;> norm_num at h ⊢ <;> linarith only [h.1,h.2]

end
end ThresholdGap.OddSmall

namespace ThresholdGap.OddSmall

theorem natural_approx {p k V z L H : ℕ} (p0 : 0<p) (lp0 : 0≤Real.log p) (lp4 : Real.log p≤4)
    (lo : (L:ℝ)≤10^9*Real.log p) (hi : (10:ℝ)^9*Real.log p≤H)
    (cut : (p:ℝ)^k * |(V:ℝ)*Real.log p-2*z| ≤ 12*(((k:ℝ)+1)^2*(1+Real.log p))^2) :
    p^k*V*L ≤ p^k*2*z*10^9+300*10^9*(k+1)^4 ∧
    p^k*2*z*10^9 ≤ p^k*V*H+300*10^9*(k+1)^4 := by
  have wr : ((k:ℝ)+1)^2*(1+Real.log p) ≤ 5*((k:ℝ)+1)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left lp4 (sq_nonneg ((k:ℝ)+1))]
  have h := pow_le_pow_left₀ (mul_nonneg (sq_nonneg ((k:ℝ)+1)) (by linarith only [lp0])) wr 2
  have small : (p:ℝ)^k * |(V:ℝ)*Real.log p-2*z| ≤ 300*((k:ℝ)+1)^4 := by nlinarith only [cut,h]
  have uw : 0≤(p:ℝ)^k := by positivity
  have volk : 0≤(p:ℝ)^k*V := by positivity
  have upper := le_abs_self ((V:ℝ)*Real.log p-2*z)
  have lower := neg_le_abs ((V:ℝ)*Real.log p-2*z)
  constructor
  · have r : (p:ℝ)^k*V*L ≤ (p:ℝ)^k*2*z*10^9+300*10^9*((k:ℝ)+1)^4 := by
      nlinarith only [mul_le_mul_of_nonneg_left lo volk,
        mul_le_mul_of_nonneg_left upper uw,small]
    exact_mod_cast r
  · have r : (p:ℝ)^k*2*z*10^9 ≤ (p:ℝ)^k*V*H+300*10^9*((k:ℝ)+1)^4 := by
      nlinarith only [mul_le_mul_of_nonneg_left hi volk,
        mul_le_mul_of_nonneg_left lower uw,small]
    exact_mod_cast r

theorem odd_exclude {p q k b x s j : ℕ} {S : ℝ}
    (hp : p.Prime) (hq : q.Prime) (pq : p<q) (pp : 2<p) (size : p≤31)
    (bb : 33≤b) (kk : 4≤k) (ks : k<2^36) (xx : x=1 ∨ x=k) (os : s≤1)
    (jq : j*q=x*b+s) (ps : p∣k*b ∨ p∣k*b+1 ∨ p∣b ∨ p∣b+1)
    (near : p^k≤2*q) (vh : x*(k-1)≤(k+1)^2)
    (slope : S*Real.log p=Real.log q) (sl : S<(k:ℝ))
    (ce : 0<(2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))
    (er : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))<S)
    (cut : (p:ℝ)^k * |((x*(k-1):ℕ):ℝ)*Real.log p-2*(j*(p^k-q):ℕ)| ≤
       12*(((k:ℝ)+1)^2*(1+Real.log p))^2) : False := by
  let rows : ℕ → ℕ → ℕ → ℕ → Bool := fun (p L H k : ℕ) =>
    let U:=p^k
    let R:=10^9
    let T:=300*R*(k+1)^4
    [1,k].all fun x =>
      let V:=x*(k-1)
      (List.range' 1 (4*(k+1)^2)).all fun z =>
        if U*V*L≤U*2*z*R+T ∧ U*2*z*R≤U*V*H+T then
          (List.range' 1 z.sqrt).all fun t =>
            if t∣z then [t,z/t].all fun n =>
              let j:=z/n
              let q:=U-n
              [0,1].all fun s =>
                let b:=(j*q-s)/x
                let B:=2*b+1
                !(q%2=1 && j*q=x*b+s && 33≤b && (p∣k*b || p∣k*b+1 || p∣b || p∣b+1) &&
                  R*B*n<U*(k-1)*H && (2*B*(k-1)-k)*L*q<2*R*B^2*n)
            else true
        else true
  let n:=p^k-q
  have vp : 0<x*(k-1) := Nat.mul_pos (by omega) (by omega)
  have cs : (p:ℝ)^k * |((x*(k-1):ℕ):ℝ)*Real.log p-((2*(j*n):ℕ):ℝ)| ≤
      12*(((k:ℝ)+1)^2*(1+Real.log p))^2 := by simpa only [Nat.cast_mul,Nat.cast_ofNat,n] using cut
  obtain ⟨L,H,lo,hi,row⟩:=odd_data (rows:=rows) rfl hp size pp kk ks vp vh cs
  dsimp only [rows] at row
  have win:=integer_ray_window hp.one_lt hq.pos (by omega : 0<b) (by omega : 2≤k) slope sl ce er
  have qp:=win.1
  have np : 0<n := Nat.sub_pos_of_lt qp
  have xp : 0<x := by omega
  have jp : 0<j := Nat.pos_of_mul_pos_right (show 0<j*q by rw [jq];exact Nat.add_pos_left (Nat.mul_pos xp (by omega)) _)
  have close:=close_ray (p:=p) (U:=p^k) hp.one_lt hq.pos (by omega : 0<b) (by omega : 2≤k)
    xp (by omega : x≤k) os jq qp near (by simpa using win.2.1) (by simpa using win.2.2)
  have lp0:=Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1:ℝ)≤p)
  have lp4 : Real.log p≤4 := by
    have t:=Real.log_le_log (by exact_mod_cast hp.pos : 0<(p:ℝ)) (show (p:ℝ)≤31 by exact_mod_cast size)
    have h:=box_31
    norm_num at h
    linarith only [t,h.2]
  have ko : 0≤((k:ℝ)+1)*((k:ℝ)-1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show 1≤k by omega)))
  have sz : j*n≤4*(k+1)^2 := by
    have tmp:=close.2
    change (j:ℝ)*n<((k:ℝ)+1)*((k:ℝ)-1)*Real.log p at tmp
    exact_mod_cast (show (j:ℝ)*n≤4*((k:ℝ)+1)^2 by
      nlinarith only [tmp,mul_le_mul_of_nonneg_left lp4 ko,show 0≤(k:ℝ) by positivity])
  have boxLo : (L:ℝ)≤((10^9:ℕ):ℝ)*Real.log p := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using lo
  have boxHi : ((10^9:ℕ):ℝ)*Real.log p≤H := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hi
  obtain ⟨l,u⟩:=tests_with_box (R:=10^9) (by decide) boxLo boxHi hp.one_lt hq.pos (by omega : 0<b) (by omega : 2≤k) slope sl ce er
  have xm : x∈[1,k] := by simpa using xx
  have zm : j*n∈List.range' 1 (4*(k+1)^2) := by
    have zpos:=Nat.mul_pos jp np
    simp only [List.mem_range'_1];omega
  have mz := List.all_eq_true.mp (List.all_eq_true.mp row x xm) (j*n) zm
  have bounds := natural_approx hp.pos lp0 lp4 lo hi cut
  change p^k*(x*(k-1))*L≤p^k*2*(j*n)*10^9+300*10^9*(k+1)^4 ∧
    p^k*2*(j*n)*10^9≤p^k*(x*(k-1))*H+300*10^9*(k+1)^4 at bounds
  rw [if_pos bounds] at mz
  obtain ⟨t,tm,td,tn⟩ : ∃ t∈List.range' 1 (j*n).sqrt, t∣j*n ∧ n∈[t,j*n/t] := by
    by_cases h : n≤j
    · refine ⟨n,?_,dvd_mul_left n j,by simp⟩
      have z : n≤(j*n).sqrt := Nat.le_sqrt.mpr (by nlinarith only [Nat.mul_le_mul_right n h])
      simp only [List.mem_range'_1];omega
    · refine ⟨j,?_,dvd_mul_right j n,?_⟩
      · have z : j≤(j*n).sqrt := Nat.le_sqrt.mpr (by nlinarith only [Nat.mul_le_mul_left j (show j≤n by omega)])
        simp only [List.mem_range'_1];omega
      · simp [Nat.mul_div_cancel_left _ jp]
  have mm0:=List.all_eq_true.mp mz t tm
  simp only [if_pos td] at mm0
  have mm:=List.all_eq_true.mp mm0 n tn
  have qn : p^k-n=q := by dsimp [n];omega
  simp only [Nat.mul_div_cancel _ np,qn] at mm
  have sm : s∈[0,1] := by simp;omega
  have ms := List.all_eq_true.mp mm s sm
  have eqb : (j*q-s)/x=b := by rw [jq,Nat.add_sub_cancel,Nat.mul_comm x b,Nat.mul_div_cancel _ xp]
  have odd := (Nat.Prime.eq_two_or_odd hq).resolve_left (by omega)
  rw [eqb] at ms
  change 10^9*(2*b+1)*n<p^k*(k-1)*H at l
  change (2*(2*b+1)*(k-1)-k)*L*q<2*10^9*(2*b+1)^2*n at u
  have pbool : (decide (p∣k*b) || decide (p∣k*b+1) || decide (p∣b) || decide (p∣b+1)) = true := by
    rcases ps with g|g|g|g <;> simp [g]
  norm_num at l u
  simpa [odd,jq,bb,pbool,l,u] using ms

end ThresholdGap.OddSmall


namespace OMA.R_oeis_a000705_R5

theorem hit_interval {p a b : ℕ} (ba : b≤a) (h : p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1) :
    ∃ m, b ≤ m*p ∧ m*p≤a+1 := by
  rcases h with ⟨m,hm⟩|⟨m,hm⟩|⟨m,hm⟩|⟨m,hm⟩ <;>
    exact ⟨m,by rw [Nat.mul_comm,←hm] <;> omega,by rw [Nat.mul_comm,←hm] <;> omega⟩

theorem hit_ray {p k b : ℕ} (h : p∣k*b ∨ p∣k*b+1 ∨ p∣b ∨ p∣b+1) :
    ∃ y t : ℕ, (y=1 ∨ y=k) ∧ t≤1 ∧ p∣y*b+t := by
  rcases h with h|h|h|h
  · exact ⟨k,0,Or.inr rfl,by decide,by simpa using h⟩
  · exact ⟨k,1,Or.inr rfl,by decide,h⟩
  · exact ⟨1,0,Or.inl rfl,by decide,by simpa using h⟩
  · exact ⟨1,1,Or.inl rfl,by decide,by simpa using h⟩

/-- Separate the two prime-power orders when a base misses all four valuation
endpoints. The centered logarithmic constraint applies at every level. -/
def H1 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p<q → 0<b → b<a →
    let S:=Real.log q/Real.log p
    let E:=(2*(b:ℝ)+1)*S-(2*(a:ℝ)+1)
    ((¬p∣a ∧ ¬p∣a+1 ∧ ¬p∣b ∧ ¬p∣b+1) ∨ (¬q∣a ∧ ¬q∣a+1 ∧ ¬q∣b ∧ ¬q∣b+1)) →
    q^b<p^a → p^(2*a+1)<q^(2*b+1) → 0<E → 2*(2*(b:ℝ)+1)*E<S →
    |(2*((a:ℝ)-b)/(S-1))^2-4*b*((b:ℝ)+1)|<1/2 →
    (31<p ∨ b+4<a) → (q≤a+1 → ¬(2*b+1)∣(2*a+1)) → (b=1 → a+1<q) →
    ∃ r s : ℕ, (p^r<q^s ∧ (b+1)^s*a^r<(a+1)^r*b^s) ∨
      (q^s<p^r ∧ (a+1)^r*b^s<(b+1)^s*a^r)

/-- Both bases hit the endpoints, but the larger valuation is not an integer
multiple of the smaller. Each fixed gap has an explicit finite search box. -/
def H2 : Prop :=
  ∀ p q b d : ℕ, p.Prime → q.Prime → p<q → 33≤b → 2≤d → ¬b∣d →
    let a:=b+d
    let K:=Nat.log 2 (32*(d+1)^2)+1
    let P:=64+d+2*d*K
    (p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1) → (q∣a ∨ q∣a+1 ∨ q∣b ∨ q∣b+1) →
    a<(2*b+1)*(Nat.log 2 (2*b+1)+1) → q≤a+1 →
    (d+1≤b → p≤P ∧ b<(P+1)*d*K) →
    (let k:=a/b
     let h:=a%b
     let T:=k+2*h+3
     let C:=2^(50*(h+1))+32*(4*T^3+1)^2
     (k<2^36 ∨ k<8*(h+1)) ∧ p≤C ∧ b≤4*C^k*T*C) →
    (¬(2*b+1)∣(2*a+1)) → q^b<p^a → p^(2*a+1)<q^(2*b+1) →
    ∃ r s : ℕ, (p^r<q^s ∧ (b+1)^s*a^r<(a+1)^r*b^s) ∨
      (q^s<p^r ∧ (a+1)^r*b^s<(b+1)^s*a^r)

/-- A finite integer certificate problem for the remaining multiples.
All four search coordinates have explicit upper bounds. -/
def H3 : Prop :=
  ∀ p q b k : ℕ, p.Prime → q.Prime → 31<p → p<q → 33≤b → 4≤k → k<2^36 →
    let a:=k*b
    let U:=p^k
    let P:=4096+32*((k+1)^3+1)^2
    let B:=2*b+1
    let n:=U-q
    let c:=(p^256).log2
    let R:=256*10^9
    p≤P → q<P^k → b<P^k*k*(Nat.log 2 P+1) → q<U → U≤2*q →
    (p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1) → (q∣a ∨ q∣a+1 ∨ q∣b ∨ q∣b+1) →
    R*B*n<U*(k-1)*(693147181*(c+1)) →
    (2*B*(k-1)-k)*(693147180*c)*q<2*R*B^2*n →
    ∃ r s : ℕ, (p^r<q^s ∧ (b+1)^s*a^r<(a+1)^r*b^s) ∨
      (q^s<p^r ∧ (a+1)^r*b^s<(b+1)^s*a^r)

/-- A rational specialization of Theorem 5(2) of Nesterenko and Waldschmidt,
On the approximation of the values of exponential function and logarithm by
algebraic numbers. Take D=1, E=e, log A=L and beta=M/V. -/
def H4 : Prop :=
  ∀ p M V : ℕ, 2≤p → 0<V → ∀ L : ℝ, 1≤L → Real.log p≤L →
    |(M:ℝ)/V| * Real.exp 1≤L →
    Real.exp (-105500*L*(Real.log (max M V : ℕ)+Real.log L+1)) ≤ |Real.log p-(M:ℝ)/V|

theorem supported_cases (missing : H1) (ordinary : H2) (finite : H3) (measure : H4)
    {p q a b : ℕ} {ε : ℝ} (hp : p.Prime) (hq : q.Prime) (pq : p<q)
    (ha : 0<a) (hb : 0<b) (he : 0<ε)
    (ep : (p:ℝ)^ε=((a:ℝ)+1)/a) (eq : (q:ℝ)^ε=((b:ℝ)+1)/b) : False := by
  obtain ⟨ba,low,high⟩ := necessary_power_window hp.pos pq ha hb he ep eq
  let S:=Real.log q/Real.log p
  have logs := OddRay.log_ratio_of_ties (by exact_mod_cast hp.one_lt) (by exact_mod_cast hq.pos)
    (by exact_mod_cast ha) (by exact_mod_cast hb) ep eq
  obtain ⟨center,error⟩ := centered_error (by exact_mod_cast hb) (by exact_mod_cast ba) logs
  have sq := difference_square (by exact_mod_cast hb) (by exact_mod_cast ba) logs
  have piece : 31<p ∨ b+4<a := by
    by_contra! small
    let d:=a-b
    have ad : a=b+d := by dsimp [d];omega
    rw [ad] at low ep
    exact FreeGap.small_differences hp hq pq hb he small.1 (by dsimp [d];omega)
      (by dsimp [d];omega) ep eq low
  have fullSlope : S*Real.log p=Real.log q :=
    div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ)<p)).ne'
  have centered (qa : q≤a+1) := ThresholdGap.no_centered_integer hp.two_le hq.pos hb ba qa fullSlope center error
  have first (one : b=1) : a+1<q := by
    subst b;exact first_prime_exceeds_level hp hq pq ha he ep (by simpa using eq)
  have reject := no_strict_cut hp hq ha hb he ep eq
  by_cases ps : p∣a ∨ p∣a+1 ∨ p∣b ∨ p∣b+1
  · by_cases qs : q∣a ∨ q∣a+1 ∨ q∣b ∨ q∣b+1
    · have big := supported_large hp hq pq ha hb he ep eq ps qs
      have qa := supported_size ha hb ba qs
      by_cases mult : b∣a
      · obtain ⟨k,ev⟩ := mult
        rw [Nat.mul_comm b k] at ev
        subst a
        have k2 : 2≤k := by
          by_contra! small
          have t:=Nat.mul_le_mul_right b (show k≤1 by omega)
          omega
        obtain ⟨x,s,xx,os,j,hj⟩ := hit_ray qs
        have jq : j*q=x*b+s := by rw [hj,Nat.mul_comm]
        obtain ⟨y,t,yy,ot,pm⟩ := hit_ray ps
        have lp:=Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ)<p)
        have slope : S*Real.log p=Real.log q := div_mul_cancel₀ _ lp.ne'
        have qp : q<p^k := by
          by_contra! bad
          have z:=Nat.pow_le_pow_left bad b
          rw [←pow_mul] at z
          omega
        have sl : S<(k:ℝ) := by
          have z:=Real.log_lt_log (by exact_mod_cast hq.pos : 0<(q:ℝ)) (by exact_mod_cast qp : (q:ℝ)<(p:ℝ)^k)
          rwa [Real.log_pow,←div_lt_iff₀ lp] at z
        have ce : 0<(2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1) := by simpa [S,mul_assoc] using center
        have er : 2*(2*(b:ℝ)+1)*((2*(b:ℝ)+1)*S-(2*(k:ℝ)*b+1))<S := by simpa [S,mul_assoc] using error
        have k4 : 4≤k := by
          by_contra! small
          exact ThresholdRaw.exclude_small_ray hp pq big k2 (by omega) xx yy os ot jq pm slope sl ce er
        obtain ⟨bp,bq,bb⟩ := ThresholdGap.ray_finite hp.one_lt hq.pos hb k2 (by omega : 0<x)
          (by omega) (by omega : 0<y) (by omega) os ot jq pm slope sl ce er
        have hi := (ThresholdGap.integer_ray_window hp.one_lt hq.pos hb k2 slope sl ce er).2.2
        have near := ThresholdGap.always_near hp.one_lt hq.pos big k4 qa high hi
        obtain ⟨vp,mh,vh,ap⟩ := ThresholdGap.ray_approx hp.one_lt hq.pos hb k2 (by omega : 0<x)
          (by omega) os jq slope sl ce er near
        let M:=2*j*(p^k-q)
        let V:=x*(k-1)
        let W:ℝ:=((k:ℝ)+1)^2*(1+Real.log p)
        change 0<V at vp
        change (M:ℝ)≤2*W at mh
        change q*|(V:ℝ)*Real.log p-M|≤6*W^2 at ap
        have hn : (p:ℝ)^k≤2*q := by exact_mod_cast near
        have bound : (p:ℝ)^k * |(V:ℝ)*Real.log p-M|≤12*W^2 := by
          nlinarith only [mul_le_mul_of_nonneg_right hn (abs_nonneg ((V:ℝ)*Real.log p-M)),ap]
        have kl := ThresholdGap.uniform_cutoff measure hp.two_le bp vp vh (by simpa only [W,mul_assoc] using mh) bound
        have p2 : 2<p := by
          by_contra! smallp
          have pe : p=2 := by have := hp.two_le;omega
          subst p
          have smallk := ThresholdGap.binary_ray_bound kl vp vh (by simpa [W] using bound)
          have bbx:=ThresholdGap.two_box_values
          obtain ⟨t1,t2⟩ := ThresholdGap.tests_with_box (p:=2) (R:=10^9) (L:=693147180) (H:=693147181)
            (by decide) (by norm_num at bbx ⊢;exact bbx.1) (by norm_num at bbx ⊢;exact bbx.2) (by decide) hq.pos hb k2 slope sl ce er
          let n:=2^k-q
          have jp : 0<j := Nat.pos_of_mul_pos_right (show 0<j*q by rw [jq];exact Nat.add_pos_left (Nat.mul_pos (by omega) hb) _)
          have near' := ThresholdGap.close_ray (p:=2) (U:=2^k) (by decide) hq.pos hb k2 (by omega : 0<x)
            (by omega) os jq qp near (by simpa using (ThresholdGap.integer_ray_window (by decide : 1<2) hq.pos hb k2 slope sl ce er).2.1)
            (by simpa using hi)
          have zlim : j*n ≤ (k+1)^2 := by
            have ub := near'.2
            change (j:ℝ)*n < ((k:ℝ)+1)*((k:ℝ)-1)*Real.log 2 at ub
            have ko : 0≤((k:ℝ)+1)*((k:ℝ)-1) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show 1≤k by omega)))
            have pp := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2≤1) ko
            exact_mod_cast (show (j:ℝ)*n ≤ ((k:ℝ)+1)^2 by nlinarith only [pp,ub,show 0≤(k:ℝ) by positivity])
          have ev : q=2^k-n := by dsimp [n];omega
          have cut : (2:ℝ)^k * |((x*(k-1):ℕ):ℝ)*Real.log 2-2*(j*n:ℕ)| ≤
              12*(((k:ℝ)+1)^2*(1+Real.log 2))^2 := by simpa [M,V,W,n,mul_assoc] using bound
          obtain ⟨qv,bv,kv⟩ := ThresholdGap.binary_finish k4 (by omega) hq pq big xx os jq ev
            (Nat.sub_pos_of_lt qp) jp zlim t1 t2 cut
          rw [qv,bv,kv] at reject
          exact reject ⟨491,55, by decide +kernel⟩
        have pbig : 31<p := by
          by_contra! small
          apply ThresholdGap.OddSmall.odd_exclude hp hq pq p2 small big k4 kl xx os jq ps near vh slope sl ce er
          simpa only [W,V,M,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using bound
        obtain ⟨t1,t2⟩ := ThresholdRaw.ray_natural_tests hp.one_lt hq.pos hb k2 slope sl ce er
        exact reject (finite p q b k hp hq pbig pq big k4 kl bp bq bb qp near ps qs t1 t2)
      · let d:=a-b
        have ad : a=b+d := by dsimp [d];omega
        obtain ⟨m,m1,m2⟩ := hit_interval ba.le ps
        obtain ⟨n,n1,n2⟩ := hit_interval ba.le qs
        have d2 : 2≤d := by
          by_contra! small
          have e : a=b+1 := by omega
          rw [e] at low high m2 n2
          exact ThresholdGap.adjacent_levels hp hq pq big low high m1 m2 n1 n2
        have nd : ¬b∣d := fun h => mult (ad ▸ dvd_add (dvd_refl b) h)
        have ht := level_bound hp (by omega) qa high
        have size := residue_box hp hq pq big ba ht (supported_size ha hb ba ps) qa ps qs low fullSlope center error
        have quot := quotient_at_levels measure hp.two_le hq.pos hb ps qs qa high fullSlope center error
        have nc := centered qa
        rw [ad] at ps qs qa ht m2 n2 low high reject quot size nc
        apply reject (ordinary p q b d hp hq pq big d2 nd ps qs ht qa ?_ ⟨quot,size⟩ nc low high)
        intro db
        exact ThresholdGap.effective_strip hp.one_lt pq (by omega) db low high m1 m2 n1 n2
    · apply reject (missing p q a b hp hq pq hb ba (Or.inr ?_) low high center error sq piece centered first)
      simpa only [not_or] using qs
  · apply reject (missing p q a b hp hq pq hb ba (Or.inl ?_) low high center error sq piece centered first)
    simpa only [not_or] using ps

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a000705.main := by
  intro h1 h2 h3 h4 m n hm hn mn gap
  obtain ⟨ε,he,bm,bn⟩ := shc_common_exponent m n hm hn mn gap
  apply A705.ratio_of_unique_threshold hm.1 hn.1 mn he bm bn
  intro p q a b hp hq diff ha hb ep eq
  rcases lt_or_gt_of_ne diff with pq|qp
  · exact supported_cases h1 h2 h3 h4 hp hq pq ha hb he ep eq
  · exact supported_cases h1 h2 h3 h4 hq hp qp hb ha he eq ep

end OMA.R_oeis_a000705_R5
