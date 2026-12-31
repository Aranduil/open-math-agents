import OMAReductions.R_oeis_a064114_R2_H2_R1_H2_R1_H2_R1

/- Unitary divisors occur in complementary pairs. The bits of a single natural
number encode all their subset sums. For each multiplier q we look for e-iq
and i in this same set. No list of witnesses or primality oracle is needed. -/

namespace Cofactor

open OMA.S_oeis_a064114 OMA.R_oeis_a064114_R2

def Rep (b q e : ℕ) : Prop :=
  ∃ s ⊆ unitaryDivisors b, ∃ t ⊆ unitaryDivisors b,
    (∑ d ∈ s, d) + q * (∑ d ∈ t, d) = e

/- Only the smaller element d of each complementary pair is enumerated.
The bound K is checked in list_spec. -/
private def low (m K : ℕ) : List ℕ :=
  (List.range K).filter fun d =>
    Nat.beq (m % d) 0 && Nat.ble (d+1) (m / d) && Nat.beq (d.gcd (m / d)) 1

private def divisors (m K : ℕ) : List ℕ :=
  low m K ++ (low m K).map (m / ·)

private def sums : List ℕ → ℕ
  | [] => 1
  | d :: l =>
    let z := sums l
    z ||| (z <<< d)

/- Check i < n. The caller sets n = floor(e / q) + 1, so q*i ≤ e. -/
private def hit (z q e : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => (z.testBit i && z.testBit (e - q*i)) || hit z q e i

/- Examine q = 2,...,n+1, skipping noncoprime multipliers and multiples
of ten in the product. A positive deficit bounds q by S / D. -/
private def multipliers (m S D z : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
    let q := i+2
    let e := S - q*D
    (!Nat.beq (q.gcd m) 1 || Nat.beq ((q*m) % 10) 0 ||
      hit z q e (e/q + 1)) && multipliers m S D z i

private def test (K m : ℕ) : Bool :=
  let l := divisors m K
  let S := l.sum
  multipliers m S (2*m - S) (sums l) (S / (2*m - S))

private def band (K a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => test K (a+n) && band K a n

private theorem mem_low {d m K : ℕ} :
    d ∈ low m K ↔ d < K ∧ d ∣ m ∧ d < m / d ∧ d.Coprime (m / d) := by
  simp only [low, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.beq_eq,
    Nat.ble_eq, Nat.dvd_iff_mod_eq_zero, Nat.Coprime, and_assoc, Nat.succ_le_iff]

private theorem from_pair {d b m K : ℕ} (hm : 1 < m) (hK : m < K*K)
    (h : d*b = m) (hc : d.Coprime b) (hl : d < b) :
    d ∈ low m K ∧ m / d = b := by
  have hd : 0 < d := Nat.pos_of_mul_pos_right (h.symm ▸ (by omega : 0 < m))
  have hq : m / d = b := by rw [← h, Nat.mul_div_cancel_left _ hd]
  refine ⟨mem_low.mpr ⟨?_, ⟨b, h.symm⟩, by rwa [hq], by rwa [hq]⟩, hq⟩
  by_contra! hge
  exact (Nat.not_le_of_gt hK) (h ▸ Nat.mul_le_mul hge (hge.trans hl.le))

private theorem inv_low {d m K : ℕ} (hm : 1 < m) (hd : d ∈ low m K) :
    m / (m / d) = d := by
  have dv := (mem_low.mp hd).2.1
  have e := Nat.mul_div_cancel' dv
  have hpos : 0 < m / d := Nat.pos_of_mul_pos_left (by rw [e]; omega : 0 < d * (m / d))
  exact (congrArg (fun x => x / (m / d)) e.symm).trans (Nat.mul_div_cancel _ hpos)

private theorem list_spec {m K : ℕ} (hm : 1 < m) (hK : m < K*K) :
    (divisors m K).Nodup ∧ (divisors m K).toFinset = unitaryDivisors m := by
  have nd : (low m K).Nodup := List.nodup_range.filter _
  constructor
  · refine List.nodup_append.mpr ⟨nd, List.Nodup.map_on ?_ nd, ?_⟩
    · intro d hd e he h
      change m / d = m / e at h
      rw [← inv_low hm hd, h, inv_low hm he]
    · intro d hd b hb eq
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      change d = m / e at eq
      have hs := (mem_low.mp hd).2.2.1
      rw [eq, inv_low hm he] at hs
      exact (Nat.lt_asymm hs (mem_low.mp he).2.2.1)
  · ext d
    rw [List.mem_toFinset, divisors, List.mem_append, List.mem_map, mem_unitary (by omega : 0 < m)]
    constructor
    · rintro (hd | ⟨b, hb, rfl⟩)
      · obtain ⟨_, hdv, _, hc⟩ := mem_low.mp hd
        exact ⟨m / d, Nat.mul_div_cancel' hdv, hc⟩
      · obtain ⟨_, hdv, _, hc⟩ := mem_low.mp hb
        exact ⟨b, Nat.div_mul_cancel hdv, hc.symm⟩
    · rintro ⟨b, h, hc⟩
      rcases lt_trichotomy d b with hl | rfl | hl
      · exact Or.inl (from_pair hm hK h hc hl).1
      · have := (Nat.coprime_self d).mp hc
        subst d
        omega
      · obtain ⟨hb, eq⟩ := from_pair hm hK ((Nat.mul_comm b d).trans h) hc.symm hl
        exact Or.inr ⟨b, hb, eq⟩

private theorem bit_spec {l : List ℕ} (hd : l.Nodup) {x : ℕ}
    (hx : (sums l).testBit x = true) :
    ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = x := by
  induction l generalizing x with
  | nil =>
    cases x with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ x =>
      rw [sums, Nat.testBit_succ, show 1 / 2 = (0 : ℕ) by decide, Nat.zero_testBit] at hx
      contradiction
  | cons d l ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp hd
    rw [sums, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hx
    rw [List.toFinset_cons]
    rcases hx with hx | ⟨hge, hx⟩
    · obtain ⟨s, hs, he⟩ := ih hl hx
      exact ⟨s, hs.trans (Finset.subset_insert _ _), he⟩
    · obtain ⟨s, hs, he⟩ := ih hl hx
      have hds : d ∉ s := fun h => hn (List.mem_toFinset.mp (hs h))
      refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
      rw [Finset.sum_insert hds, he, Nat.add_sub_of_le hge]

private theorem hit_spec {z q e n : ℕ} (h : hit z q e n = true) :
    ∃ i < n, z.testBit i = true ∧ z.testBit (e - q*i) = true := by
  induction n with
  | zero => simp [hit] at h
  | succ n ih =>
    rw [hit, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨i, hi, hh⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩

private theorem multipliers_spec {m S D z n q : ℕ} (h : multipliers m S D z n = true)
    (hq : 2 ≤ q) (hn : q ≤ n+1) (hc : q.Coprime m) (ht : ¬ 10 ∣ q*m) :
    hit z q (S - q*D) ((S - q*D)/q + 1) = true := by
  induction n with
  | zero => omega
  | succ i ih =>
    rw [multipliers, Bool.and_eq_true] at h
    by_cases heq : q = i+2
    · subst q
      have h₁ := h.1
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at h₁
      rcases h₁ with (hbad | hbad) | hgood
      · have ht' : Nat.beq ((i+2).gcd m) 1 = true := by rw [Nat.beq_eq]; exact hc
        simp [ht'] at hbad
      · exact (ht (Nat.dvd_iff_mod_eq_zero.mpr hbad)).elim
      · exact hgood
    · exact ih h.2 (by omega)

private theorem test_spec {m K q e D : ℕ} (hm : 1 < m) (hK : m < K*K)
    (h : test K m = true) (hq : 2 ≤ q) (hc : q.Coprime m) (ht : ¬ 10 ∣ q*m)
    (hd : 0 < D) (hD : usigma m + D = 2*m) (he : usigma m = q*D + e) :
    Rep m q e := by
  obtain ⟨nd, eq⟩ := list_spec hm hK
  have hs : (divisors m K).sum = usigma m := by
    unfold usigma
    rw [← eq]
    change _ = (divisors m K).toFinset.sum id
    rw [List.sum_toFinset id nd, List.map_id]
  unfold test at h
  dsimp only at h
  rw [hs, show 2*m - usigma m = D by omega] at h
  have hl : q ≤ usigma m / D := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hh := multipliers_spec h hq (by omega) hc ht
  rw [show usigma m - q*D = e by omega] at hh
  obtain ⟨i, hi, h₁, h₂⟩ := hit_spec hh
  obtain ⟨s, hss, hse⟩ := bit_spec nd h₂
  obtain ⟨t, htt, hte⟩ := bit_spec nd h₁
  rw [eq] at hss htt
  have hi' : q*i ≤ e := by
    rw [mul_comm]
    exact Nat.mul_le_of_le_div _ _ _ (Nat.le_of_lt_succ hi)
  exact ⟨s, hss, t, htt, by rw [hse, hte, Nat.sub_add_cancel hi']⟩

private theorem band_spec {a n m K : ℕ} (h : band K a n = true)
    (hl : a ≤ m) (hu : m < a+n) : test K m = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [band, Bool.and_eq_true] at h
    by_cases he : m = a+n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

/- The kernel checks 200 bases at a time. We use 50² > 2400. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem batch0 : band 50 601 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem batch1 : band 50 801 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem batch2 : band 50 1001 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem batch3 : band 50 1201 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem batch4 : band 50 1401 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem batch5 : band 50 1601 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem batch6 : band 50 1801 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem batch7 : band 50 2001 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem batch8 : band 50 2201 200 = true := by decide +kernel

private theorem window {m : ℕ} (h : 600 < m) (hu : m ≤ 2400) : test 50 m = true := by
  by_cases h0 : m ≤ 800
  · exact band_spec batch0 (by omega) (by omega)
  by_cases h1 : m ≤ 1000
  · exact band_spec batch1 (by omega) (by omega)
  by_cases h2 : m ≤ 1200
  · exact band_spec batch2 (by omega) (by omega)
  by_cases h3 : m ≤ 1400
  · exact band_spec batch3 (by omega) (by omega)
  by_cases h4 : m ≤ 1600
  · exact band_spec batch4 (by omega) (by omega)
  by_cases h5 : m ≤ 1800
  · exact band_spec batch5 (by omega) (by omega)
  by_cases h6 : m ≤ 2000
  · exact band_spec batch6 (by omega) (by omega)
  by_cases h7 : m ≤ 2200
  · exact band_spec batch7 (by omega) (by omega)
  exact band_spec batch8 (by omega) (by omega)

/-- Scale the omitted divisors, retaining every other divisor in the larger cofactor. -/
theorem lift {b k q e : ℕ} (hb : 0 < b) (hk : 0 < k) (hc : b.Coprime k)
    (he : (q+1)*usigma b = 2*q*b + e)
    (h : Rep b q e) :
    ∃ E, (q+1)*usigma (b*k) = 2*q*(b*k) + E ∧ Rep (b*k) q E := by
  have extend : ∀ s ⊆ unitaryDivisors b, ∃ u ⊆ unitaryDivisors (b*k),
      (∑ d ∈ u, d) + k * usigma b = usigma (b*k) + k * (∑ d ∈ s, d) := by
    intro s hs
    let c := unitaryDivisors b \ s
    have hsub : c.image (fun d => k*d) ⊆ unitaryDivisors (b*k) := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, hy, hdy⟩ := (mem_unitary hb).mp (Finset.mem_sdiff.mp hd).1
      have hyb : y ∣ b := ⟨d, by rw [mul_comm, hy]⟩
      exact (mem_unitary (Nat.mul_pos hb hk)).mpr
        ⟨y, by rw [mul_assoc, hy, mul_comm], (hc.symm.of_dvd_right hyb).mul_left hdy⟩
    refine ⟨unitaryDivisors (b*k) \ c.image (fun d => k*d), Finset.sdiff_subset, ?_⟩
    have h₁ := Finset.sum_sdiff hsub (f := fun x => x)
    rw [sum_scaled hk] at h₁
    have h₂ := congrArg (fun v => k*v) (Finset.sum_sdiff hs (f := fun x => x))
    unfold usigma
    nlinarith only [h₁, h₂]
  obtain ⟨s, hs, t, ht, hst⟩ := h
  obtain ⟨u, hu, hsu⟩ := extend s hs
  obtain ⟨v, hv, htv⟩ := extend t ht
  refine ⟨(∑ d ∈ u, d) + q * (∑ d ∈ v, d), ?_, u, hu, v, hv, rfl⟩
  nlinarith only [hsu, congrArg (fun x => q*x) htv,
    congrArg (fun x => k*x) he, congrArg (fun x => k*x) hst]

/-- For all coprime multipliers, including non-prime-powers, the two
excess ranges can be treated together. When e < q no scaled term is
needed. Every such base also yields a family of larger cofactors. -/
theorem certificate {b q D e : ℕ} (hb : 600 < b) (hu : b ≤ 2400)
    (hq : 2 ≤ q) (hc : q.Coprime b) (ht : ¬ 10 ∣ q*b) (hd : 0 < D)
    (hD : usigma b + D = 2*b) (he : usigma b = q*D + e) :
    Rep b q e ∧
    (e < q → ∃ s ⊆ unitaryDivisors b, ∑ d ∈ s, d = e) ∧
    ∀ k : ℕ, 0 < k → b.Coprime k →
      ∃ E, (q+1)*usigma (b*k) = 2*q*(b*k) + E ∧ Rep (b*k) q E := by
  have h := test_spec (by omega) (by omega) (window hb hu) hq hc ht hd hD he
  refine ⟨h, ?_, ?_⟩
  · intro hlt
    obtain ⟨s, hs, t, _, hst⟩ := h
    refine ⟨s, hs, ?_⟩
    by_cases hzero : (∑ d ∈ t, d) = 0
    · simpa [hzero] using hst
    · have := Nat.mul_le_mul_left q (Nat.one_le_iff_ne_zero.mpr hzero)
      omega
  · intro k hk hcop
    apply lift (by omega) hk hcop _ h
    nlinarith only [he, congrArg (fun x => q*x) hD]

end Cofactor

theorem OMA.solution : OMA.R_oeis_a064114_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m p a q D e hl hu _ hp ha hq hpm ht hd hD he _
  have hq' : 2 ≤ q := hq.symm ▸ one_lt_pow₀ hp.one_lt ha.ne'
  have hc : q.Coprime m := hq.symm ▸ (hp.coprime_iff_not_dvd.mpr hpm).pow_left a
  exact (Cofactor.certificate hl (by omega) hq' hc ht hd hD he).1
