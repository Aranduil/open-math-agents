import OMAStatements.S_mo_357963_c2

namespace OMA.P_mo_357963_c2

open OMA.S_mo_357963_c2

private def gcdSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d * Nat.totient (n / d)

private lemma gcd_mod_left_eq (a q : ℕ) : Nat.gcd (a % q) q = Nat.gcd a q := by
  rw [Nat.gcd_comm a q, Nat.gcd_rec q a]

private lemma sum_gcd_eq_gcdSum (n : ℕ) (hn : 1 ≤ n) :
    ∑ a ∈ Finset.Icc 1 n, Nat.gcd a n = gcdSum n := by
  unfold gcdSum
  have hpart :
      ∑ a ∈ Finset.Icc 1 n, Nat.gcd a n =
        ∑ d ∈ n.divisors, ∑ a ∈ (Finset.Icc 1 n).filter (fun a => Nat.gcd a n = d), d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => Nat.gcd a n)]
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a ha => ?_
      exact (Finset.mem_filter.mp ha).2
    · intro a _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a n, by omega⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
  let q := n / d
  have hnq : n = d * q := (Nat.mul_div_cancel' hd_dvd).symm
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
  have hbij : ((Finset.Icc 1 n).filter (fun a => Nat.gcd a n = d)).card =
      ((Finset.range q).filter (fun b => b.gcd q = 1)).card := by
    refine Finset.card_bij (fun a _ => (a / d) % q) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha_mem, ha_gcd⟩ := Finset.mem_filter.mp ha
      have hda : d ∣ a := ha_gcd ▸ Nat.gcd_dvd_left a n
      have hmul : d * (a / d) = a := Nat.mul_div_cancel' hda
      have hcop : (a / d).gcd q = 1 := by
        have h1 : d * Nat.gcd (a / d) q = d := by
          calc d * Nat.gcd (a / d) q = Nat.gcd (d * (a / d)) (d * q) := (Nat.gcd_mul_left d _ _).symm
            _ = Nat.gcd a n := by rw [hmul, ← hnq]
            _ = d := ha_gcd
        exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using h1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), ?_⟩
      rwa [gcd_mod_left_eq]
    · intro a1 ha1 a2 ha2 heq
      obtain ⟨h1_mem, h1_gcd⟩ := Finset.mem_filter.mp ha1
      obtain ⟨h2_mem, h2_gcd⟩ := Finset.mem_filter.mp ha2
      obtain ⟨h1_lo, h1_hi⟩ := Finset.mem_Icc.mp h1_mem
      obtain ⟨h2_lo, h2_hi⟩ := Finset.mem_Icc.mp h2_mem
      have hd1 : d ∣ a1 := h1_gcd ▸ Nat.gcd_dvd_left a1 n
      have hd2 : d ∣ a2 := h2_gcd ▸ Nat.gcd_dvd_left a2 n
      have hm1 : d * (a1 / d) = a1 := Nat.mul_div_cancel' hd1
      have hm2 : d * (a2 / d) = a2 := Nat.mul_div_cancel' hd2
      have hq1_lo : 1 ≤ a1 / d := Nat.div_pos (Nat.le_of_dvd h1_lo hd1) hd_pos
      have hq1_hi : a1 / d ≤ q := Nat.div_le_div_right h1_hi
      have hq2_lo : 1 ≤ a2 / d := Nat.div_pos (Nat.le_of_dvd h2_lo hd2) hd_pos
      have hq2_hi : a2 / d ≤ q := Nat.div_le_div_right h2_hi
      have hmod_eq : a1 / d = a2 / d := by
        by_cases h1q : a1 / d = q
        · have h0 : (a2 / d) % q = 0 := by rw [← heq, h1q, Nat.mod_self]
          have hdvd : q ∣ a2 / d := Nat.dvd_of_mod_eq_zero h0
          have hle : q ≤ a2 / d := Nat.le_of_dvd (by omega) hdvd
          omega
        · by_cases h2q : a2 / d = q
          · have h0 : (a1 / d) % q = 0 := by rw [heq, h2q, Nat.mod_self]
            have hdvd : q ∣ a1 / d := Nat.dvd_of_mod_eq_zero h0
            have hle : q ≤ a1 / d := Nat.le_of_dvd (by omega) hdvd
            omega
          · rw [Nat.mod_eq_of_lt (by omega : a1 / d < q),
                Nat.mod_eq_of_lt (by omega : a2 / d < q)] at heq
            exact heq
      rw [← hm1, ← hm2, hmod_eq]
    · intro b hb
      obtain ⟨hb_lt, hb_cop⟩ := Finset.mem_filter.mp hb
      have hb_lt' : b < q := Finset.mem_range.mp hb_lt
      by_cases hb0 : b = 0
      · subst hb0
        have hq1 : q = 1 := by simpa using hb_cop
        refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_of_dvd hn hd_dvd⟩, ?_⟩, ?_⟩
        · rw [hnq, hq1]; simp
        · rw [Nat.div_self hd_pos, hq1, Nat.mod_one]
      · have hdb_pos : 1 ≤ d * b := Nat.mul_pos hd_pos (Nat.pos_of_ne_zero hb0)
        have hdb_le : d * b ≤ n := by
          rw [hnq]; exact Nat.mul_le_mul_left d hb_lt'.le
        refine ⟨d * b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdb_pos, hdb_le⟩, ?_⟩, ?_⟩
        · rw [hnq, Nat.gcd_mul_left, hb_cop, mul_one]
        · rw [Nat.mul_div_cancel_left b hd_pos, Nat.mod_eq_of_lt hb_lt']
  rw [hbij, Nat.totient]
  congr 1; ext b; simp [Nat.Coprime, Nat.gcd_comm, q]

private lemma delta_eq_gcdSum (n : ℕ) (hn : 1 ≤ n) :
    delta n = gcdSum n + 1 - 2 * n := by
  unfold delta
  have hrow : ∀ a ∈ Finset.Ioo 1 n,
      ((Finset.Ioo 1 n).filter (fun b => n ∣ a * b)).card = Nat.gcd a n - 1 := by
    intro a ha
    obtain ⟨ha1, han⟩ := Finset.mem_Ioo.mp ha
    set g := Nat.gcd a n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hn
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right a n
    have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a n
    set q := n / g
    have hnq : n = g * q := (Nat.mul_div_cancel' hg_dvd_n).symm
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hg_dvd_n) hg_pos
    have hiff : ∀ b : ℕ, n ∣ a * b ↔ q ∣ b := by
      intro b
      constructor
      · intro h
        have ha' : a = g * (a / g) := (Nat.mul_div_cancel' hg_dvd_a).symm
        have h1 : g * q ∣ g * ((a / g) * b) := by
          rw [← hnq, ← mul_assoc, ← ha']; exact h
        have h2 : q ∣ (a / g) * b := (mul_dvd_mul_iff_left (by omega : g ≠ 0)).mp h1
        have hcop : Nat.Coprime q (a / g) := by
          have h1' : g * Nat.gcd (a / g) q = g := by
            calc g * Nat.gcd (a / g) q = Nat.gcd (g * (a / g)) (g * q) := (Nat.gcd_mul_left g _ _).symm
              _ = Nat.gcd a n := by rw [← ha', ← hnq]
              _ = g := rfl
          have h2' : Nat.gcd (a / g) q = 1 := Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using h1')
          rw [Nat.Coprime, Nat.gcd_comm]; exact h2'
        exact hcop.dvd_of_dvd_mul_left h2
      · intro ⟨c, hc⟩
        have ha' : a = g * (a / g) := (Nat.mul_div_cancel' hg_dvd_a).symm
        refine ⟨(a / g) * c, ?_⟩
        calc a * b = (g * (a / g)) * (q * c) := by rw [← ha', hc]
          _ = (g * q) * ((a / g) * c) := by ring
          _ = n * ((a / g) * c) := by rw [← hnq]
    have hbij : ((Finset.Ioo 1 n).filter (fun b => n ∣ a * b)).card =
        (Finset.Ioo 0 g).card := by
      refine Finset.card_bij (fun b _ => b / q) ?_ ?_ ?_
      · intro b hb
        obtain ⟨hb_mem, hb_dvd⟩ := Finset.mem_filter.mp hb
        obtain ⟨hb1, hbn⟩ := Finset.mem_Ioo.mp hb_mem
        obtain ⟨c, hc⟩ := (hiff b).mp hb_dvd
        have hc_eq : b / q = c := by rw [hc, Nat.mul_div_cancel_left c hq_pos]
        rw [hc_eq]
        refine Finset.mem_Ioo.mpr ⟨?_, ?_⟩
        · by_contra h0; have : c = 0 := by omega
          rw [this, mul_zero] at hc; omega
        · by_contra hg; have : g ≤ c := by omega
          have : n ≤ b := by rw [hnq, hc, mul_comm g q]; exact Nat.mul_le_mul_left q this
          omega
      · intro b1 hb1 b2 hb2 heq
        obtain ⟨c1, hc1⟩ := (hiff b1).mp (Finset.mem_filter.mp hb1).2
        obtain ⟨c2, hc2⟩ := (hiff b2).mp (Finset.mem_filter.mp hb2).2
        rw [hc1, hc2, Nat.mul_div_cancel_left _ hq_pos, Nat.mul_div_cancel_left _ hq_pos] at heq
        rw [hc1, hc2, heq]
      · intro c hc
        obtain ⟨hc0, hcg⟩ := Finset.mem_Ioo.mp hc
        have hq_gt1 : 1 < q := by
          by_contra h
          have hq1 : q = 1 := by omega
          have hgn : g = n := by rw [hnq, hq1, mul_one]
          have : n ≤ a := Nat.le_of_dvd (by omega) (hgn ▸ hg_dvd_a)
          omega
        have hlo : 1 < q * c := by
          calc 1 < q := hq_gt1
            _ = q * 1 := (mul_one q).symm
            _ ≤ q * c := Nat.mul_le_mul_left q hc0
        have hhi : q * c < n := by
          rw [hnq, mul_comm g q]; exact Nat.mul_lt_mul_of_pos_left hcg hq_pos
        refine ⟨q * c, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, hhi⟩,
          (hiff (q * c)).mpr ⟨c, rfl⟩⟩, Nat.mul_div_cancel_left c hq_pos⟩
    rw [hbij]
    simp [Nat.card_Ioo]
  have hsum :
      ((Finset.Ioo 1 n ×ˢ Finset.Ioo 1 n).filter (fun p : ℕ × ℕ => n ∣ p.1 * p.2)).card =
        ∑ a ∈ Finset.Ioo 1 n, (Nat.gcd a n - 1) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hrow a ha]
  rw [hsum]
  have hle1 : ∀ a ∈ Finset.Ioo 1 n, 1 ≤ Nat.gcd a n :=
    fun a _ => Nat.gcd_pos_of_pos_right a hn
  have hsum_sub :
      ∑ a ∈ Finset.Ioo 1 n, (Nat.gcd a n - 1) =
        (∑ a ∈ Finset.Ioo 1 n, Nat.gcd a n) - (Finset.Ioo 1 n).card := by
    have hadd : ∑ a ∈ Finset.Ioo 1 n, (Nat.gcd a n - 1) + (Finset.Ioo 1 n).card =
        ∑ a ∈ Finset.Ioo 1 n, Nat.gcd a n := by
      calc ∑ a ∈ Finset.Ioo 1 n, (Nat.gcd a n - 1) + (Finset.Ioo 1 n).card
          = ∑ a ∈ Finset.Ioo 1 n, (Nat.gcd a n - 1) + ∑ _a ∈ Finset.Ioo 1 n, 1 := by simp
        _ = ∑ a ∈ Finset.Ioo 1 n, (Nat.gcd a n - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ a ∈ Finset.Ioo 1 n, Nat.gcd a n :=
          Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hle1 a ha)
    omega
  rw [hsum_sub]
  by_cases hn1 : n = 1
  · subst hn1
    simp [gcdSum]
  · have hge2 : 2 ≤ n := by omega
    have hIcc_eq : Finset.Icc 1 n = insert 1 (insert n (Finset.Ioo 1 n)) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have h1_not : (1 : ℕ) ∉ insert n (Finset.Ioo 1 n) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have hn_not : n ∉ Finset.Ioo 1 n := by
      simp only [Finset.mem_Ioo]; omega
    have htot := sum_gcd_eq_gcdSum n hn
    rw [hIcc_eq, Finset.sum_insert h1_not, Finset.sum_insert hn_not] at htot
    simp only [Nat.gcd_one_left, Nat.gcd_self] at htot
    have hcard : (Finset.Ioo 1 n).card = n - 2 := by rw [Nat.card_Ioo]; omega
    have hsum_ge : n - 2 ≤ ∑ a ∈ Finset.Ioo 1 n, Nat.gcd a n := by
      calc n - 2 = (Finset.Ioo 1 n).card := hcard.symm
        _ = ∑ _a ∈ Finset.Ioo 1 n, 1 := by simp
        _ ≤ ∑ a ∈ Finset.Ioo 1 n, Nat.gcd a n := Finset.sum_le_sum hle1
    rw [hcard]
    omega

private lemma gcdSum_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    gcdSum (a * b) = gcdSum a * gcdSum b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [gcdSum]
  by_cases hb0 : b = 0
  · subst hb0; simp [gcdSum]
  unfold gcdSum
  rw [Finset.sum_mul]
  have h1 : ∑ d1 ∈ a.divisors, d1 * Nat.totient (a / d1) *
        ∑ d2 ∈ b.divisors, d2 * Nat.totient (b / d2) =
      ∑ p ∈ a.divisors ×ˢ b.divisors,
        (p.1 * Nat.totient (a / p.1)) * (p.2 * Nat.totient (b / p.2)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d1 _ => by rw [Finset.mul_sum]
  rw [h1]
  refine (Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    have ha' := (Nat.mem_divisors.mp (Finset.mem_product.mp hp).1).1
    have hb' := (Nat.mem_divisors.mp (Finset.mem_product.mp hp).2).1
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul ha' hb', mul_ne_zero ha0 hb0⟩
  · intro p1 hp1 p2 hp2 heq
    have h1a := (Nat.mem_divisors.mp (Finset.mem_product.mp hp1).1).1
    have h1b := (Nat.mem_divisors.mp (Finset.mem_product.mp hp1).2).1
    have h2a := (Nat.mem_divisors.mp (Finset.mem_product.mp hp2).1).1
    have h2b := (Nat.mem_divisors.mp (Finset.mem_product.mp hp2).2).1
    dsimp only at heq
    have hd1 : p1.1 = p2.1 := Nat.dvd_antisymm
      ((h.coprime_dvd_left h1a |>.coprime_dvd_right h2b).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _))
      ((h.coprime_dvd_left h2a |>.coprime_dvd_right h1b).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right _ _))
    have hp1_pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha0)
    have hd2 : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by simpa [hd1] using heq)
    exact Prod.ext hd1 hd2
  · intro d hd
    have hd_dvd : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    let d1 := Nat.gcd d a
    let d2 := Nat.gcd d b
    have hcop12 : Nat.Coprime d1 d2 :=
      h.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right (Nat.gcd_dvd_right d b)
    have hd_eq : d1 * d2 = d := by
      apply Nat.dvd_antisymm
      · exact hcop12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      · have h1 : d ∣ d1 * b := by
          have : d ∣ d * b := dvd_mul_right d b
          have hda : d ∣ a * b := hd_dvd
          calc d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd this hda
            _ = d1 * b := by rw [Nat.gcd_mul_right]
        have h2 : d ∣ d1 * d2 := by
          calc d ∣ Nat.gcd (d1 * d) (d1 * b) := Nat.dvd_gcd (dvd_mul_left d d1) h1
            _ = d1 * d2 := by rw [Nat.gcd_mul_left]
        exact h2
    exact ⟨(d1, d2), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, hd_eq⟩
  · intro p hp
    have hda := (Nat.mem_divisors.mp (Finset.mem_product.mp hp).1).1
    have hdb := (Nat.mem_divisors.mp (Finset.mem_product.mp hp).2).1
    have hdiv : a * b / (p.1 * p.2) = (a / p.1) * (b / p.2) :=
      (Nat.div_mul_div_comm hda hdb).symm
    rw [hdiv, Nat.totient_mul
      ((h.coprime_dvd_left (Nat.div_dvd_of_dvd hda)).coprime_dvd_right (Nat.div_dvd_of_dvd hdb))]
    ring

private lemma gcdSum_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    gcdSum (p ^ e) = p ^ e + e * p ^ (e - 1) * (p - 1) := by
  unfold gcdSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  have hsum : ∑ k ∈ Finset.range (e + 1), p ^ k * Nat.totient (p ^ e / p ^ k) =
      p ^ e + ∑ _k ∈ Finset.range e, p ^ (e - 1) * (p - 1) := by
    rw [Finset.sum_range_succ, Nat.div_self (pow_pos hp.pos e), Nat.totient_one, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < e := Finset.mem_range.mp hk
    rw [Nat.pow_div hk_lt.le hp.pos, Nat.totient_prime_pow hp (by omega)]
    have he1 : k + (e - k - 1) = e - 1 := by omega
    calc p ^ k * (p ^ (e - k - 1) * (p - 1))
        = (p ^ k * p ^ (e - k - 1)) * (p - 1) := by ring
      _ = p ^ (e - 1) * (p - 1) := by rw [← pow_add, he1]
  simpa [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc] using hsum

private lemma gcdSum_ge (n : ℕ) (hn : 1 ≤ n) : n ≤ gcdSum n := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  calc n = n * Nat.totient (n / n) := by rw [Nat.div_self hn, Nat.totient_one, mul_one]
    _ ≤ ∑ d ∈ n.divisors, d * Nat.totient (n / d) :=
      Finset.single_le_sum (f := fun d => d * Nat.totient (n / d)) (fun _ _ => Nat.zero_le _) hmem

private lemma gcdSum_prime_pow_bound (a b p e : ℕ) (hp : p.Prime) (he : 1 ≤ e)
    (hlin : a * p ≤ b * (p + e * (p - 1))) :
    a * p ^ e ≤ b * gcdSum (p ^ e) := by
  rw [gcdSum_prime_pow hp e]
  have hpow : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  calc a * p ^ e = p ^ (e - 1) * (a * p) := by rw [hpow]; ring
    _ ≤ p ^ (e - 1) * (b * (p + e * (p - 1))) := Nat.mul_le_mul_left _ hlin
    _ = b * (p ^ e + e * p ^ (e - 1) * (p - 1)) := by rw [hpow]; ring

private lemma gcdSum_two_le_of_mul_ge {a b c d k x y : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h1 : a * x ≤ b * gcdSum x) (h2 : c * y ≤ d * gcdSum y)
    (hcop : Nat.Coprime x y) (hcoef : k * (b * d) ≤ a * c) :
    k * (x * y) ≤ gcdSum (x * y) := by
  have hmul : (a * c) * (x * y) ≤ (b * d) * gcdSum (x * y) := by
    rw [gcdSum_mul_coprime hcop]
    calc (a * c) * (x * y) = (a * x) * (c * y) := by ring
      _ ≤ (b * gcdSum x) * (d * gcdSum y) := Nat.mul_le_mul h1 h2
      _ = (b * d) * (gcdSum x * gcdSum y) := by ring
  have hbd : 0 < b * d := Nat.mul_pos hb hd
  exact Nat.le_of_mul_le_mul_left (le_trans (by
    calc (b * d) * (k * (x * y)) = k * (b * d) * (x * y) := by ring
      _ ≤ (a * c) * (x * y) := Nat.mul_le_mul_right _ hcoef) hmul) hbd

private lemma gcdSum_prime_pow_ge_3_2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    3 * p ^ e ≤ 2 * gcdSum (p ^ e) :=
  gcdSum_prime_pow_bound 3 2 p e hp he (by
    have := hp.two_le; zify [show 1 ≤ p by omega]; nlinarith)

private lemma gcdSum_prime_pow_ge_2 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    2 * p ^ e ≤ gcdSum (p ^ e) := by
  have := gcdSum_prime_pow_bound 2 1 p e hp (by omega) (by
    have := hp.two_le; zify [show 1 ≤ p by omega]; nlinarith)
  simpa using this

private lemma gcdSum_prime_pow_ge_5_3 {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ e) :
    5 * p ^ e ≤ 3 * gcdSum (p ^ e) :=
  gcdSum_prime_pow_bound 5 3 p e hp he (by
    zify [show 1 ≤ p by omega]; nlinarith)

private lemma gcdSum_prime_pow_ge_9_5 {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    9 * p ^ e ≤ 5 * gcdSum (p ^ e) :=
  gcdSum_prime_pow_bound 9 5 p e hp he (by
    zify [show 1 ≤ p by omega]; nlinarith)

private lemma gcdSum_ge_of_dvd_coprime {x y : ℕ} (_hx : 1 ≤ x) (hcop : Nat.Coprime x y) :
    gcdSum x * y ≤ gcdSum (x * y) := by
  rw [gcdSum_mul_coprime hcop]
  have hy : 1 ≤ y ∨ y = 0 := by omega
  rcases hy with hy1 | rfl
  · exact Nat.mul_le_mul_left _ (gcdSum_ge y hy1)
  · simp

private lemma gcdSum_lt_two_mul_iff (n : ℕ) (hn : 1 ≤ n) :
    gcdSum n < 2 * n ↔ n = 1 ∨ n.Prime := by
  constructor
  · intro hlt
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · right
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set e := n.factorization p
      have he_pos : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
      set r := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hr_cop : Nat.Coprime (p ^ e) r :=
        (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left e
      have hnr : p ^ e * r = n := Nat.mul_div_cancel' hpe_dvd
      have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hn hpe_dvd) (pow_pos hp.pos e)
      have he_eq : e = 1 := by
        by_contra h
        have h2 := gcdSum_prime_pow_ge_2 hp (show 2 ≤ e by omega)
        have h3 := gcdSum_ge_of_dvd_coprime (pow_pos hp.pos e) hr_cop
        have h4 : 2 * n ≤ gcdSum n := by
          rw [← hnr]
          calc 2 * (p ^ e * r) = (2 * p ^ e) * r := by ring
            _ ≤ gcdSum (p ^ e) * r := Nat.mul_le_mul_right r h2
            _ ≤ gcdSum (p ^ e * r) := h3
        omega
      have hr_eq : r = 1 := by
        by_contra hrne
        set q := r.minFac
        have hq : q.Prime := Nat.minFac_prime hrne
        set f := r.factorization q
        have hf_pos : 1 ≤ f := hq.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd r)
        set s := r / q ^ f
        have hqf_dvd : q ^ f ∣ r := Nat.ordProj_dvd r q
        have hs_cop : Nat.Coprime (q ^ f) s :=
          (Nat.coprime_ordCompl hq (by omega : r ≠ 0)).pow_left f
        have hrs : q ^ f * s = r := Nat.mul_div_cancel' hqf_dvd
        have hs_pos : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hr_pos hqf_dvd) (pow_pos hq.pos f)
        have hpe_q_cop : Nat.Coprime (p ^ e) (q ^ f) :=
          hr_cop.coprime_dvd_right hqf_dvd
        have hpe_b := gcdSum_prime_pow_ge_3_2 hp he_pos
        have hqf_b := gcdSum_prime_pow_ge_3_2 hq hf_pos
        have h2pq : 2 * (p ^ e * q ^ f) ≤ gcdSum (p ^ e * q ^ f) :=
          gcdSum_two_le_of_mul_ge (by norm_num) (by norm_num) hpe_b hqf_b hpe_q_cop (by norm_num)
        have hcop_s : Nat.Coprime (p ^ e * q ^ f) s :=
          (hr_cop.coprime_dvd_right (Nat.div_dvd_of_dvd hqf_dvd)).mul_left hs_cop
        have h2n : 2 * n ≤ gcdSum n := by
          have heq_n : (p ^ e * q ^ f) * s = n := by rw [mul_assoc, hrs, hnr]
          rw [← heq_n]
          calc 2 * ((p ^ e * q ^ f) * s) = (2 * (p ^ e * q ^ f)) * s := by ring
            _ ≤ gcdSum (p ^ e * q ^ f) * s := Nat.mul_le_mul_right s h2pq
            _ ≤ gcdSum ((p ^ e * q ^ f) * s) :=
              gcdSum_ge_of_dvd_coprime (Nat.mul_pos (pow_pos hp.pos e) (pow_pos hq.pos f)) hcop_s
        omega
      rw [he_eq, pow_one, hr_eq, mul_one] at hnr
      rwa [← hnr]
  · rintro (rfl | hp)
    · simp [gcdSum]
    · have h1 := gcdSum_prime_pow hp 1
      simp only [pow_one, one_mul, show (1 : ℕ) - 1 = 0 by rfl, pow_zero] at h1
      have := hp.two_le; omega

private lemma gcdSum_lt_three_mul_iff (n : ℕ) (hn : 1 ≤ n) :
    gcdSum n < 3 * n ↔ n = 1 ∨ n.Prime ∨ (∃ p : ℕ, p.Prime ∧ (n = 2 * p ∨ n = p ^ 2)) ∨ n = 8 := by
  constructor
  · intro hlt
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    set e := n.factorization p
    have he_pos : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
    set r := n / p ^ e
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hr_cop : Nat.Coprime (p ^ e) r :=
      (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left e
    have hnr : p ^ e * r = n := Nat.mul_div_cancel' hpe_dvd
    have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hn hpe_dvd) (pow_pos hp.pos e)
    by_cases hr1 : r = 1
    · rw [hr1, mul_one] at hnr
      have he_le3 : e ≤ 3 := by
        by_contra h
        have h3 : 3 * p ^ e ≤ gcdSum (p ^ e) := by
          have := gcdSum_prime_pow_bound 3 1 p e hp he_pos (by
            have h4 : 4 ≤ e := by omega
            have hp2 : 2 ≤ p := hp.two_le
            have : 2 * p ≤ 4 * (p - 1) := by omega
            have : 4 * (p - 1) ≤ e * (p - 1) := Nat.mul_le_mul_right _ h4
            omega)
          simpa using this
        rw [← hnr] at hlt; omega
      interval_cases e
      · right; left; rw [← hnr, pow_one]; exact hp
      · right; right; left; exact ⟨p, hp, Or.inr hnr.symm⟩
      · have hp2 : p = 2 := by
          by_contra hne
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have h3 := gcdSum_prime_pow_bound 3 1 p 3 hp (by norm_num) (by omega)
          rw [← hnr] at hlt; simp at h3; omega
        right; right; right
        rw [← hnr, hp2]; norm_num
    · set q := r.minFac
      have hq : q.Prime := Nat.minFac_prime hr1
      have hq_dvd_n : q ∣ n := (Nat.minFac_dvd r).trans (by rw [← hnr]; exact dvd_mul_left _ _)
      have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hq_dvd_n
      have hq_ne_p : q ≠ p := by
        intro heq
        have hpr : p ∣ r := heq ▸ Nat.minFac_dvd r
        exact hp.not_dvd_one
          ((Nat.coprime_ordCompl hp (by omega : n ≠ 0)).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hpr)
      set f := r.factorization q
      have hf_pos : 1 ≤ f := hq.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd r)
      set s := r / q ^ f
      have hqf_dvd : q ^ f ∣ r := Nat.ordProj_dvd r q
      have hs_cop : Nat.Coprime (q ^ f) s :=
        (Nat.coprime_ordCompl hq (by omega : r ≠ 0)).pow_left f
      have hrs : q ^ f * s = r := Nat.mul_div_cancel' hqf_dvd
      have hpe_q_cop : Nat.Coprime (p ^ e) (q ^ f) := hr_cop.coprime_dvd_right hqf_dvd
      have hcop_s : Nat.Coprime (p ^ e * q ^ f) s :=
        (hr_cop.coprime_dvd_right (Nat.div_dvd_of_dvd hqf_dvd)).mul_left hs_cop
      have heq_n : (p ^ e * q ^ f) * s = n := by rw [mul_assoc, hrs, hnr]
      by_cases hp2 : p = 2
      · have hq_ge3 : 3 ≤ q := by omega
        have hqf_b := gcdSum_prime_pow_ge_5_3 hq hq_ge3 hf_pos
        have he1 : e = 1 := by
          by_contra he_ne
          have h2e := gcdSum_prime_pow_ge_2 hp (show 2 ≤ e by omega)
          have h3pq : 3 * (p ^ e * q ^ f) ≤ gcdSum (p ^ e * q ^ f) :=
            gcdSum_two_le_of_mul_ge (a := 2) (b := 1) (c := 5) (d := 3) (k := 3)
              (by norm_num) (by norm_num)
              (by simpa using h2e) hqf_b hpe_q_cop (by norm_num)
          have h3n : 3 * n ≤ gcdSum n := by
            rw [← heq_n]
            calc 3 * ((p ^ e * q ^ f) * s) = (3 * (p ^ e * q ^ f)) * s := by ring
              _ ≤ gcdSum (p ^ e * q ^ f) * s := Nat.mul_le_mul_right s h3pq
              _ ≤ gcdSum ((p ^ e * q ^ f) * s) :=
                gcdSum_ge_of_dvd_coprime (Nat.mul_pos (pow_pos hp.pos e) (pow_pos hq.pos f)) hcop_s
          omega
        have hlt_r : gcdSum r < 2 * r := by
          have hg2 : gcdSum (p ^ e) = 3 := by
            rw [hp2, he1, pow_one]
            have := gcdSum_prime_pow Nat.prime_two 1
            simpa using this
          have hmul : gcdSum n = 3 * gcdSum r := by
            rw [← hnr, gcdSum_mul_coprime hr_cop, hg2]
          have hnr' : 2 * r = n := by rw [← hnr, hp2, he1, pow_one]
          omega
        rcases (gcdSum_lt_two_mul_iff r hr_pos).mp hlt_r with hr1' | hrp
        · exact absurd hr1' hr1
        · right; right; left; exact ⟨r, hrp, Or.inl (by rw [← hnr, hp2, he1, pow_one])⟩
      · have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
        have hq_ge5 : 5 ≤ q := by
          have := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
          omega
        have h3pq : 3 * (p ^ e * q ^ f) ≤ gcdSum (p ^ e * q ^ f) :=
          gcdSum_two_le_of_mul_ge (by norm_num) (by norm_num)
            (gcdSum_prime_pow_ge_5_3 hp hp_ge3 he_pos)
            (gcdSum_prime_pow_ge_9_5 hq hq_ge5 hf_pos)
            hpe_q_cop (by norm_num)
        have h3n : 3 * n ≤ gcdSum n := by
          rw [← heq_n]
          calc 3 * ((p ^ e * q ^ f) * s) = (3 * (p ^ e * q ^ f)) * s := by ring
            _ ≤ gcdSum (p ^ e * q ^ f) * s := Nat.mul_le_mul_right s h3pq
            _ ≤ gcdSum ((p ^ e * q ^ f) * s) :=
              gcdSum_ge_of_dvd_coprime (Nat.mul_pos (pow_pos hp.pos e) (pow_pos hq.pos f)) hcop_s
        omega
  · intro h
    have hdelta := delta_eq_gcdSum n hn
    have hge := gcdSum_ge n hn
    rcases h with rfl | hp | ⟨p, hp, rfl | rfl⟩ | rfl
    · simp [gcdSum]
    · have := gcdSum_prime_pow hp 1
      simp only [pow_one, one_mul, show (1 : ℕ) - 1 = 0 by rfl, pow_zero] at this
      have := hp.two_le; omega
    · by_cases hp2 : p = 2
      · rw [hp2]; decide
      · have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
          hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm
        have hmul := gcdSum_mul_coprime hcop
        have hg2 : gcdSum 2 = 3 := by
          have := gcdSum_prime_pow Nat.prime_two 1; simpa using this
        have hgp : gcdSum p = 2 * p - 1 := by
          have := gcdSum_prime_pow hp 1
          simp only [pow_one, one_mul, show (1 : ℕ) - 1 = 0 by rfl, pow_zero] at this
          have := hp.two_le; omega
        rw [hg2, hgp] at hmul; omega
    · have h1 := gcdSum_prime_pow hp 2
      simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one] at h1
      have hp2 : 2 ≤ p := hp.two_le
      have hsub : 2 * p * (p - 1) = 2 * p ^ 2 - 2 * p := by
        zify [show 1 ≤ p by omega, show 2 * p ≤ 2 * p ^ 2 by nlinarith]; ring
      omega
    · have := gcdSum_prime_pow Nat.prime_two 3; simp at this; omega

private lemma delta_mod_four (n : ℕ) (hn : 1 ≤ n) :
    delta n % 4 = if 4 ∣ n then 1 else 0 := by
  let S := (Finset.Ioo 1 n ×ˢ Finset.Ioo 1 n).filter (fun p : ℕ × ℕ => n ∣ p.1 * p.2)
  change S.card % 4 = if 4 ∣ n then 1 else 0
  let invA : ℕ × ℕ → ℕ × ℕ := fun p => (n - p.1, p.2)
  let invB : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, n - p.2)
  have hmem_invA : ∀ p ∈ S, invA p ∈ S := by
    intro ⟨a, b⟩ hp
    obtain ⟨hpair, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpair
    obtain ⟨ha1, han⟩ := Finset.mem_Ioo.mp ha
    obtain ⟨hb1, hbn⟩ := Finset.mem_Ioo.mp hb
    have ha_lt : n - a ≠ 1 := by
      intro h
      have ha_eq : a = n - 1 := by omega
      rw [ha_eq] at hdvd
      have hnb : n ∣ b := by
        have hsub : n ∣ n * b - (n - 1) * b := Nat.dvd_sub (dvd_mul_right n b) hdvd
        have heq : n * b - (n - 1) * b = b := by
          have : (n - 1) * b + b = n * b := by
            calc (n - 1) * b + b = (n - 1 + 1) * b := by ring
              _ = n * b := by rw [Nat.sub_add_cancel hn]
          omega
        rwa [heq] at hsub
      have := Nat.le_of_dvd (by omega) hnb; omega
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨by dsimp [invA]; omega, by dsimp [invA]; omega⟩, hb⟩, ?_⟩
    have hsub : n ∣ n * b - a * b := Nat.dvd_sub (dvd_mul_right n b) hdvd
    rwa [← Nat.sub_mul] at hsub
  have hmem_invB : ∀ p ∈ S, invB p ∈ S := by
    intro ⟨a, b⟩ hp
    obtain ⟨hpair, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpair
    have hba : n ∣ b * a := by rwa [mul_comm] at hdvd
    have hmem' := hmem_invA (b, a) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hba⟩)
    obtain ⟨hp', hd'⟩ := Finset.mem_filter.mp hmem'
    obtain ⟨h1', h2'⟩ := Finset.mem_product.mp hp'
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2', h1'⟩, ?_⟩
    simpa [invA, mul_comm] using hd'
  have even_card_of_fp_free : ∀ (T : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ),
      (∀ p ∈ T, f p ∈ T) → (∀ p ∈ T, f (f p) = p) → (∀ p ∈ T, f p ≠ p) → Even T.card := by
    intro T f hclosed hinv hfp
    let lo := T.filter fun p => p.1 < (f p).1 ∨ (p.1 = (f p).1 ∧ p.2 < (f p).2)
    let hi := T.filter fun p => (f p).1 < p.1 ∨ ((f p).1 = p.1 ∧ (f p).2 < p.2)
    have hdisj : Disjoint lo hi := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hunion : lo ∪ hi = T := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, lo, hi]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp
        have hne := hfp p hp
        rcases lt_trichotomy p.1 (f p).1 with hlt | heq | hgt
        · exact Or.inl ⟨hp, Or.inl hlt⟩
        · rcases lt_trichotomy p.2 (f p).2 with hlt2 | heq2 | hgt2
          · exact Or.inl ⟨hp, Or.inr ⟨heq, hlt2⟩⟩
          · exact absurd (Prod.ext heq.symm heq2.symm) hne
          · exact Or.inr ⟨hp, Or.inr ⟨heq.symm, hgt2⟩⟩
        · exact Or.inr ⟨hp, Or.inl hgt⟩
    have hcard_eq : lo.card = hi.card := by
      refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpT, hord⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨hclosed p hpT, ?_⟩
        rw [hinv p hpT]; exact hord
      · intro p1 hp1 p2 hp2 heq
        have h1 := hinv p1 (Finset.mem_filter.mp hp1).1
        have h2 := hinv p2 (Finset.mem_filter.mp hp2).1
        rw [← h1, ← h2, heq]
      · intro p hp
        obtain ⟨hpT, hord⟩ := Finset.mem_filter.mp hp
        refine ⟨f p, Finset.mem_filter.mpr ⟨hclosed p hpT, ?_⟩, hinv p hpT⟩
        rw [hinv p hpT]; exact hord
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    exact ⟨hi.card, rfl⟩
  let S00 := S.filter fun p => 2 * p.1 ≠ n ∧ 2 * p.2 ≠ n
  let S10 := S.filter fun p => 2 * p.1 = n ∧ 2 * p.2 ≠ n
  let S01 := S.filter fun p => 2 * p.1 ≠ n ∧ 2 * p.2 = n
  let S11 := S.filter fun p => 2 * p.1 = n ∧ 2 * p.2 = n
  have hS_card : S.card = S00.card + S10.card + S01.card + S11.card := by
    have hd1 : Disjoint S00 S10 := by rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1.1 h2.1
    have hd2 : Disjoint (S00 ∪ S10) S01 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, S00, S10, S01] at hp1 hp2; omega
    have hd3 : Disjoint (S00 ∪ S10 ∪ S01) S11 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, S00, S10, S01, S11] at hp1 hp2; omega
    have hu : S00 ∪ S10 ∪ S01 ∪ S11 = S := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, S00, S10, S01, S11]
      by_cases h1 : 2 * p.1 = n <;> by_cases h2 : 2 * p.2 = n <;> simp [h1, h2]
    rw [← hu, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1]
  have hS00_mod4 : S00.card % 4 = 0 := by
    let T := S00.filter fun p => 2 * p.1 < n
    let U := S00.filter fun p => n < 2 * p.1
    have hdisj : Disjoint T U := by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hu : T ∪ U = S00 := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, T, U, S00]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases lt_or_gt_of_ne h.2.1 with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    have hTU : T.card = U.card := by
      refine Finset.card_bij (fun p _ => invA p) ?_ ?_ ?_
      · intro p hp
        obtain ⟨⟨hpS, h1, h2⟩, hlt⟩ := by simpa [T, S00, Finset.mem_filter] using hp
        have hlo := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpS).1).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem_invA p hpS,
          by dsimp [invA]; omega, h2⟩, by dsimp [invA]; omega⟩
      · intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).1).1).2
        have h2 := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).1).1).2
        have hfst := congrArg Prod.fst heq; have hsnd := congrArg Prod.snd heq
        dsimp [invA] at hfst hsnd
        exact Prod.ext (by omega) hsnd
      · intro p hp
        obtain ⟨⟨hpS, h1, h2⟩, hgt⟩ := by simpa [U, S00, Finset.mem_filter] using hp
        have hlo := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpS).1).1).2
        refine ⟨invA p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem_invA p hpS,
          by dsimp [invA]; omega, h2⟩, by dsimp [invA]; omega⟩,
          Prod.ext (by dsimp [invA]; omega) rfl⟩
    have hTeven : Even T.card := by
      refine even_card_of_fp_free T invB ?_ ?_ ?_
      · intro p hp
        obtain ⟨⟨hpS, h1, h2⟩, hlt⟩ := by simpa [T, S00, Finset.mem_filter] using hp
        have hbn := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpS).1).2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem_invB p hpS, h1, by dsimp [invB]; omega⟩, hlt⟩
      · intro p hp
        have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hbn := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpS).1).2).2
        exact Prod.ext rfl (by dsimp [invB]; omega)
      · intro p hp heq
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
        have hbn := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).2).2
        have := congrArg Prod.snd heq; dsimp [invB] at this; omega
    obtain ⟨m, hm⟩ := hTeven
    rw [← hu, Finset.card_union_of_disjoint hdisj, ← hTU, hm]
    omega
  have hS10_eq_S01 : S10.card = S01.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      obtain ⟨hpS, h1, h2⟩ := by simpa [S10, Finset.mem_filter] using hp
      obtain ⟨hpr, hd⟩ := Finset.mem_filter.mp hpS
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpr
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by rwa [mul_comm]⟩, h2, h1⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro ⟨a, b⟩ hp
      obtain ⟨hpS, h1, h2⟩ := by simpa [S01, Finset.mem_filter] using hp
      obtain ⟨hpr, hd⟩ := Finset.mem_filter.mp hpS
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpr
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by rwa [mul_comm]⟩, h2, h1⟩, rfl⟩
  have hS10_even : Even S10.card := by
    refine even_card_of_fp_free S10 invB ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, h1, h2⟩ := by simpa [S10, Finset.mem_filter] using hp
      have hbn := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpS).1).2).2
      exact Finset.mem_filter.mpr ⟨hmem_invB p hpS, h1, by dsimp [invB]; omega⟩
    · intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hbn := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpS).1).2).2
      exact Prod.ext rfl (by dsimp [invB]; omega)
    · intro p hp heq
      have h2 := (Finset.mem_filter.mp hp).2.2
      have hbn := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2).2
      have := congrArg Prod.snd heq; dsimp [invB] at this; omega
  have hS11_card : S11.card = if 4 ∣ n then 1 else 0 := by
    split_ifs with h4
    · obtain ⟨k, rfl⟩ := h4
      have hk_pos : 1 ≤ k := by omega
      have hEq : S11 = {(2 * k, 2 * k)} := by
        ext ⟨a, b⟩
        simp only [S11, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ha, hb⟩; exact ⟨by omega, by omega⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨k, by ring⟩⟩, by omega, by omega⟩
      rw [hEq, Finset.card_singleton]
    · have hEq : S11 = ∅ := by
        ext ⟨a, b⟩
        simp only [S11, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hd⟩, ha, hb⟩
        obtain ⟨c, hc⟩ := hd
        have heq_n : n = 2 * a := by omega
        have heq_ab : a = b := by omega
        subst heq_ab
        rw [heq_n] at hc
        have ha_pos : 0 < a := by omega
        have ha_eq : a = 2 * c := Nat.eq_of_mul_eq_mul_left ha_pos (by nlinarith)
        exact h4 ⟨c, by omega⟩
      rw [hEq, Finset.card_empty]
  obtain ⟨m, hm⟩ := hS10_even
  rw [hS_card, ← hS10_eq_S01, hm, hS11_card]
  split_ifs <;> omega

private lemma delta_zero : delta 0 = 0 := by simp [delta]

private lemma delta_eq_self_iff (n : ℕ) : delta n = n ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn0
    have hn : 1 ≤ n := by omega
    have hmod := delta_mod_four n hn
    rw [h] at hmod
    split_ifs at hmod <;> omega
  · rintro rfl; exact delta_zero

private lemma no_odd_period (n k : ℕ) (hn : 0 < n) (hk : Odd k) :
    delta^[k] n ≠ n := by
  intro heq
  have hall_pos : ∀ j : ℕ, 0 < delta^[j] n := by
    intro j
    by_contra h0
    have hzero : delta^[j] n = 0 := by omega
    have hstay : ∀ t : ℕ, delta^[j + t] n = 0 := by
      intro t
      induction t with
      | zero => simpa using hzero
      | succ t ih =>
        rw [show j + (t + 1) = (j + t) + 1 by omega, Function.iterate_succ_apply', ih, delta_zero]
    have hmul : ∃ m : ℕ, j ≤ m * k := ⟨j, by
      have hk1 : 1 ≤ k := by obtain ⟨t, rfl⟩ := hk; omega
      nlinarith⟩
    obtain ⟨m, hm⟩ := hmul
    have hcyc : ∀ m : ℕ, delta^[m * k] n = n := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show (m + 1) * k = k + m * k by ring, Function.iterate_add_apply, ih, heq]
    have := hstay (m * k - j)
    rw [Nat.add_sub_of_le hm, hcyc m] at this
    omega
  have hmod_step : ∀ j : ℕ, delta^[j + 1] n % 4 = if 4 ∣ delta^[j] n then 1 else 0 := by
    intro j
    rw [Function.iterate_succ_apply']
    exact delta_mod_four (delta^[j] n) (hall_pos j)
  have hmod_val : ∀ j : ℕ, delta^[j] n % 4 = 0 ∨ delta^[j] n % 4 = 1 := by
    intro j
    by_cases hj : j = 0
    · rw [hj, Function.iterate_zero_apply, ← heq]
      have hk_pos : 1 ≤ k := by obtain ⟨t, rfl⟩ := hk; omega
      rw [show k = (k - 1) + 1 by omega, hmod_step (k - 1)]
      split_ifs <;> simp
    · rw [show j = (j - 1) + 1 by omega, hmod_step (j - 1)]
      split_ifs <;> simp
  have hflip : ∀ j : ℕ, delta^[j + 1] n % 4 = 1 - delta^[j] n % 4 := by
    intro j
    rw [hmod_step j]
    rcases hmod_val j with h0 | h1
    · have h4 : 4 ∣ delta^[j] n := Nat.dvd_of_mod_eq_zero h0
      simp [h4, h0]
    · have h4 : ¬ 4 ∣ delta^[j] n := by intro ⟨c, hc⟩; omega
      simp [h4, h1]
  have hpar : ∀ j : ℕ, (Odd j → delta^[j] n % 4 = 1 - n % 4) ∧
      (Even j → delta^[j] n % 4 = n % 4) := by
    intro j
    induction j with
    | zero => exact ⟨fun h => absurd h (by simp), fun _ => rfl⟩
    | succ j ih =>
      constructor
      · intro hodd
        have hev : Even j := by obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
        rw [hflip j, ih.2 hev]
      · intro hev
        have hodd : Odd j := by
          obtain ⟨t, ht⟩ := hev
          exact ⟨t - 1, by omega⟩
        rw [hflip j, ih.1 hodd]
        have := hmod_val 0; simp at this; omega
  have hcontra := (hpar k).1 hk
  rw [heq] at hcontra
  have := hmod_val 0; simp at this; omega

private lemma delta_two_mul_odd_prime_ne {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 1 ≤ m) :
    delta m ≠ 2 * p := by
  intro heq
  have hmod := delta_mod_four m hm
  rw [heq] at hmod
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  split_ifs at hmod <;> omega

private lemma delta_sq_sub_one_gt {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    p ^ 2 < delta ((p - 1) ^ 2) := by
  set m := (p - 1) ^ 2
  have hm_ge : 36 ≤ m := by
    have : 6 ≤ p - 1 := by omega
    exact Nat.le_trans (by norm_num : 36 ≤ 6 ^ 2) (Nat.pow_le_pow_left this 2)
  have hm_pos : 1 ≤ m := by omega
  rw [delta_eq_gcdSum m hm_pos]
  have h4m : 4 * m ≤ gcdSum m := by
    set e := m.factorization 2
    have h2dvd : 2 ∣ m := by
      have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      exact dvd_pow ⟨(p - 1) / 2, by omega⟩ (by norm_num)
    have he_pos : 1 ≤ e := Nat.prime_two.factorization_pos_of_dvd (by omega) h2dvd
    have he_even : Even e := by
      have h1 : m.factorization 2 = 2 * (p - 1).factorization 2 := by
        simp [m, Nat.factorization_pow]
      exact ⟨(p - 1).factorization 2, by omega⟩
    set r := m / 2 ^ e
    have h2e_dvd : 2 ^ e ∣ m := Nat.ordProj_dvd m 2
    have hr_cop : Nat.Coprime (2 ^ e) r :=
      (Nat.coprime_ordCompl Nat.prime_two (by omega : m ≠ 0)).pow_left e
    have hmr : 2 ^ e * r = m := Nat.mul_div_cancel' h2e_dvd
    have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hm_pos h2e_dvd) (pow_pos (by norm_num) e)
    by_cases hr1 : r = 1
    · rw [hr1, mul_one] at hmr
      have he6 : 6 ≤ e := by
        by_contra h
        have hle : e ≤ 4 := by obtain ⟨t, ht⟩ := he_even; omega
        have : 2 ^ e ≤ 16 := (Nat.pow_le_pow_right (by norm_num) hle).trans (by norm_num)
        omega
      have h4 := gcdSum_prime_pow_bound 4 1 2 e Nat.prime_two he_pos (by omega)
      rw [← hmr]; simpa using h4
    · set q := r.minFac
      have hq : q.Prime := Nat.minFac_prime hr1
      have hq_odd : q ≠ 2 := by
        intro heq2
        have h2r : 2 ∣ r := heq2 ▸ Nat.minFac_dvd r
        exact Nat.prime_two.not_dvd_one
          ((Nat.coprime_ordCompl Nat.prime_two (by omega : m ≠ 0)).gcd_eq_one ▸
            Nat.dvd_gcd (dvd_refl 2) h2r)
      have hq_ge3 : 3 ≤ q := by have := hq.two_le; omega
      set f := r.factorization q
      have hf_pos : 1 ≤ f := hq.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd r)
      have hf_even : Even f := by
        have h1 : m.factorization q = r.factorization q := by
          rw [← hmr, Nat.factorization_mul (by positivity) (by omega)]
          have h0 : (2 ^ e).factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hq_odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
          rw [Finsupp.add_apply, h0, zero_add]
        have h2 : m.factorization q = 2 * (p - 1).factorization q := by
          simp [m, Nat.factorization_pow]
        exact ⟨(p - 1).factorization q, by omega⟩
      have hf2 : 2 ≤ f := by obtain ⟨t, ht⟩ := hf_even; omega
      set s := r / q ^ f
      have hqf_dvd : q ^ f ∣ r := Nat.ordProj_dvd r q
      have hs_cop : Nat.Coprime (q ^ f) s :=
        (Nat.coprime_ordCompl hq (by omega : r ≠ 0)).pow_left f
      have hrs : q ^ f * s = r := Nat.mul_div_cancel' hqf_dvd
      have h2_q_cop : Nat.Coprime (2 ^ e) (q ^ f) := hr_cop.coprime_dvd_right hqf_dvd
      have he2 : 2 ≤ e := by obtain ⟨t, ht⟩ := he_even; omega
      have h4_2q : 4 * (2 ^ e * q ^ f) ≤ gcdSum (2 ^ e * q ^ f) :=
        gcdSum_two_le_of_mul_ge (a := 2) (b := 1) (c := 2) (d := 1) (k := 4)
          (by norm_num) (by norm_num)
          (by simpa using gcdSum_prime_pow_ge_2 Nat.prime_two he2)
          (by simpa using gcdSum_prime_pow_ge_2 hq hf2)
          h2_q_cop (by norm_num)
      have hcop_s : Nat.Coprime (2 ^ e * q ^ f) s :=
        (hr_cop.coprime_dvd_right (Nat.div_dvd_of_dvd hqf_dvd)).mul_left hs_cop
      have heq_m : (2 ^ e * q ^ f) * s = m := by rw [mul_assoc, hrs, hmr]
      rw [← heq_m]
      calc 4 * ((2 ^ e * q ^ f) * s) = (4 * (2 ^ e * q ^ f)) * s := by ring
        _ ≤ gcdSum (2 ^ e * q ^ f) * s := Nat.mul_le_mul_right s h4_2q
        _ ≤ gcdSum ((2 ^ e * q ^ f) * s) :=
          gcdSum_ge_of_dvd_coprime (Nat.mul_pos (pow_pos (by norm_num) e) (pow_pos hq.pos f)) hcop_s
  have hm_cmp : p ^ 2 < 2 * m + 1 := by
    have : m = (p - 1) ^ 2 := rfl
    zify [show 1 ≤ p by omega] at this ⊢
    nlinarith
  omega

private lemma no_period_two (n : ℕ) (hn : 0 < n) : delta (delta n) ≠ n := by
  intro heq
  have hlt_or : delta n < n ∨ delta (delta n) < delta n := by
    by_contra h; push Not at h
    have h1 : delta n = n := le_antisymm (by have := h.2; rwa [heq] at this) h.1
    exact absurd ((delta_eq_self_iff n).mp h1) (by omega)
  have aux : ∀ x : ℕ, 0 < x → delta (delta x) = x → delta x < x → False := by
    intro x hx hcyc hlt
    have hx_class : x = 1 ∨ x.Prime ∨ (∃ p : ℕ, p.Prime ∧ (x = 2 * p ∨ x = p ^ 2)) ∨ x = 8 := by
      have hd := delta_eq_gcdSum x hx
      have : gcdSum x < 3 * x := by
        have := gcdSum_ge x hx; omega
      exact (gcdSum_lt_three_mul_iff x hx).mp this
    rcases hx_class with hx1 | hp | ⟨p, hp, hxp | hxp⟩ | hx8
    · rw [hx1] at hcyc
      have : delta (delta 1) = 0 := by decide
      omega
    · have : delta x = 0 := by
        rw [delta_eq_gcdSum x hp.pos, show gcdSum x = 2 * x - 1 by
          have := gcdSum_prime_pow hp 1
          simp only [pow_one, one_mul, show (1 : ℕ) - 1 = 0 by rfl, pow_zero] at this
          have := hp.two_le; omega]
        have := hp.two_le; omega
      rw [this, delta_zero] at hcyc; omega
    · subst hxp
      by_cases hp2 : p = 2
      · rw [hp2] at hcyc
        have : delta (delta (2 * 2)) = 0 := by decide
        omega
      · have hm_pos : 1 ≤ delta (2 * p) := by
          by_contra h0; have : delta (2 * p) = 0 := by omega
          rw [this, delta_zero] at hcyc; omega
        exact delta_two_mul_odd_prime_ne hp hp2 hm_pos hcyc
    · subst hxp
      by_cases hp2 : p = 2
      · rw [hp2] at hcyc
        have : delta (delta (2 ^ 2)) = 0 := by decide
        omega
      · have hdp2 : delta (p ^ 2) = (p - 1) ^ 2 := by
          rw [delta_eq_gcdSum (p ^ 2) (by nlinarith [hp.two_le]), gcdSum_prime_pow hp 2]
          simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
          have hp_le : 2 ≤ p := hp.two_le
          have hge2 : 2 * p ^ 2 ≤ p ^ 2 + 2 * p * (p - 1) + 1 := by
            zify [show 1 ≤ p by omega]; nlinarith
          zify [hge2, show 1 ≤ p by omega]
          ring
        rw [hdp2] at hcyc
        by_cases hp3 : p = 3
        · rw [hp3] at hcyc
          have : delta ((3 - 1) ^ 2) = 1 := by decide
          omega
        · by_cases hp5 : p = 5
          · rw [hp5] at hcyc
            have : delta ((5 - 1) ^ 2) = 17 := by decide
            omega
          · have hp7 : 7 ≤ p := by
              have := hp.two_le
              have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
              omega
            have hgt := delta_sq_sub_one_gt hp hp7
            omega
    · subst hx8
      have : delta (delta 8) = 0 := by decide
      omega
  rcases hlt_or with h1 | h2
  · exact aux n hn heq h1
  · have hdn_pos : 0 < delta n := by
      by_contra h0; have : delta n = 0 := by omega
      rw [this, delta_zero] at heq; omega
    exact aux (delta n) hdn_pos (by rw [heq]) h2

lemma main_proof :
    delta 6 = 4 ∧ delta 4 = 1 ∧ delta 1 = 0 ∧ delta 12 = 17 ∧ delta 17 = 0 ∧
    (∀ n : ℕ, 1 ≤ n →
      delta n = (∑ d ∈ n.divisors, d * Nat.totient (n / d)) + 1 - 2 * n) ∧
    (∀ n : ℕ, 1 ≤ n → delta n % 4 = (if 4 ∣ n then 1 else 0)) ∧
    (∀ n : ℕ, delta n = n ↔ n = 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      (delta n < n ↔ n = 1 ∨ n.Prime ∨ (∃ p : ℕ, p.Prime ∧ (n = 2 * p ∨ n = p ^ 2)) ∨ n = 8)) ∧
    (∀ n k : ℕ, 0 < n → Odd k → delta^[k] n ≠ n) ∧
    (∀ n : ℕ, 0 < n → delta (delta n) ≠ n) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ m : ℕ, 1 ≤ m → delta m ≠ 2 * p) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    delta_eq_gcdSum, delta_mod_four, delta_eq_self_iff, ?_, no_odd_period, no_period_two,
    fun p hp hp2 m hm => delta_two_mul_odd_prime_ne hp hp2 hm⟩
  intro n hn
  have h1 := delta_eq_gcdSum n hn
  have hge : 2 * n - 1 ≤ gcdSum n := by
    by_cases hn1 : n = 1
    · subst hn1; simp [gcdSum]
    · have hIcc_eq : Finset.Icc 1 n = insert 1 (insert n (Finset.Ioo 1 n)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
      have h1_not : (1 : ℕ) ∉ insert n (Finset.Ioo 1 n) := by
        simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
      have hn_not : n ∉ Finset.Ioo 1 n := by simp only [Finset.mem_Ioo]; omega
      have htot := sum_gcd_eq_gcdSum n hn
      rw [hIcc_eq, Finset.sum_insert h1_not, Finset.sum_insert hn_not] at htot
      simp only [Nat.gcd_one_left, Nat.gcd_self] at htot
      have hcard : (Finset.Ioo 1 n).card = n - 2 := by rw [Nat.card_Ioo]; omega
      have hs : n - 2 ≤ ∑ a ∈ Finset.Ioo 1 n, Nat.gcd a n := by
        calc n - 2 = (Finset.Ioo 1 n).card := hcard.symm
          _ = ∑ _a ∈ Finset.Ioo 1 n, 1 := by simp
          _ ≤ ∑ a ∈ Finset.Ioo 1 n, Nat.gcd a n :=
            Finset.sum_le_sum fun a _ => Nat.gcd_pos_of_pos_right a hn
      rw [← htot]; omega
  have hge' : 2 * n ≤ gcdSum n + 1 := by omega
  have hlt : delta n < n ↔ gcdSum n < 3 * n := by
    have h1' : delta n = gcdSum n + 1 - 2 * n := h1
    have hne : delta n ≠ n := fun h => by
      have := (delta_eq_self_iff n).mp h
      omega
    rw [h1'] at hne ⊢
    rw [Nat.sub_lt_iff_lt_add hge']
    constructor
    · intro hh; omega
    · intro hh
      by_contra hnot
      have heq : gcdSum n + 1 = 3 * n := by omega
      apply hne
      omega
  rw [hlt]
  exact gcdSum_lt_three_mul_iff n hn

end OMA.P_mo_357963_c2

theorem OMA.solution : type_of% @OMA.S_mo_357963_c2.main :=
  OMA.P_mo_357963_c2.main_proof
