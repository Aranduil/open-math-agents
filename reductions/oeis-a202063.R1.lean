import OMAStatements.S_oeis_a202063

namespace OMA.R_oeis_a202063_R1

open OMA.S_oeis_a202063

-- Count all symmetric prime pairs, with no restriction on intervening primes.
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q →
    let L := Nat.log 2 q
    let D := max 2 (Nat.sqrt (L / 2))
    let P := ((Finset.Icc 2 (q + 1)) ×ˢ (Finset.Icc 1 D)).filter
      (fun z => Nat.Prime (z.1 * q - z.2) ∧ Nat.Prime (z.1 * q + z.2))
    (D - 2) * q / (2 * L ^ 2) < P.card

-- Count triples by summing the number of possible middle primes.
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q →
    let L := Nat.log 2 q
    let D := max 2 (Nat.sqrt (L / 2))
    let P := ((Finset.Icc 2 (q + 1)) ×ˢ (Finset.Icc 1 D)).filter
      (fun z => Nat.Prime (z.1 * q - z.2) ∧ Nat.Prime (z.1 * q + z.2))
    (∑ z ∈ P, ((Finset.Ioo (z.1 * q - z.2) (z.1 * q + z.2)).filter Nat.Prime).card)
      ≤ (D - 2) * q / (2 * L ^ 2)

lemma adjacent (h1 : H1) (h2 : H2) {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧
      (∀ m : ℕ, x < m → m < y → ¬ m.Prime) ∧ q ∣ x + y ∧ x + y < 2 * q * (q + 2) := by
  let L := Nat.log 2 q
  let D := max 2 (Nat.sqrt (L / 2))
  let P := ((Finset.Icc 2 (q + 1)) ×ˢ (Finset.Icc 1 D)).filter
    (fun z => Nat.Prime (z.1 * q - z.2) ∧ Nat.Prime (z.1 * q + z.2))
  let mids (z : ℕ × ℕ) := (Finset.Ioo (z.1 * q - z.2) (z.1 * q + z.2)).filter Nat.Prime
  have hs : (∑ z ∈ P, (mids z).card) < P.card :=
    lt_of_le_of_lt (h2 q hq hq2) (h1 q hq hq2)
  have he : ∃ z ∈ P, (mids z).card = 0 := by
    by_contra! h
    have hu : ∑ _z ∈ P, (1 : ℕ) ≤ ∑ z ∈ P, (mids z).card :=
      Finset.sum_le_sum fun z hz => Nat.one_le_iff_ne_zero.mpr (h z hz)
    exact hs.not_ge (by simpa using hu)
  obtain ⟨⟨k,d⟩, hz, hm⟩ := he
  obtain ⟨hkd,hx,hy⟩ := Finset.mem_filter.mp hz
  obtain ⟨hk,hd⟩ := Finset.mem_product.mp hkd
  have hk' : k ≤ q + 1 := (Finset.mem_Icc.mp hk).2
  have hd' : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  change Nat.Prime (k * q - d) at hx
  have hpos := hx.two_le
  have heq : k * q - d + (k * q + d) = 2 * (k * q) := by omega
  refine ⟨k * q - d, k * q + d, hx, hy, by omega, ?_, ?_, ?_⟩
  · intro m hl hr hp
    have hm' : m ∈ mids (k,d) := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hl,hr⟩,hp⟩
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨m,hm'⟩)) hm
  · exact ⟨2 * k, heq.trans (by ring)⟩
  · have hu := Nat.mul_le_mul_right q hk'
    nlinarith

lemma nth_mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime

lemma rank (k : ℕ) : (Nat.nth Nat.Prime k).primeCounting = k + 1 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = _
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime k),
    Nat.count_nth (fun hf => (Nat.infinite_setOf_prime hf).elim)]

lemma rank_of_prime {x : ℕ} (hx : x.Prime) :
    x.primeCounting = Nat.count Nat.Prime x + 1 := by
  change Nat.count Nat.Prime (x + 1) = _
  rw [Nat.count_succ, if_pos hx]

lemma recover {x : ℕ} (hx : x.Prime) :
    primeAt x.primeCounting = x := by
  rw [primeAt, rank_of_prime hx, Nat.add_sub_cancel, Nat.nth_count hx]

lemma rank_le {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (h : x ≤ y) :
    x.primeCounting ≤ y.primeCounting := by
  rw [rank_of_prime hx, rank_of_prime hy]
  apply Nat.add_le_add_right
  exact nth_mono.le_iff_le.mp (by rw [Nat.nth_count hx, Nat.nth_count hy]; exact h)

lemma before_next {x : ℕ} (hx : x.Prime) :
    x < Nat.nth Nat.Prime x.primeCounting := by
  rw [rank_of_prime hx]
  exact (Nat.nth_count hx).symm.trans_lt (nth_mono (Nat.lt_succ_self (Nat.count Nat.Prime x)))

lemma next_of_adjacent {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hl : x < y)
    (hg : ∀ m : ℕ, x < m → m < y → ¬ m.Prime) :
    Nat.nth Nat.Prime x.primeCounting = y := by
  have hc : Nat.count Nat.Prime x < Nat.count Nat.Prime y :=
    nth_mono.lt_iff_lt.mp (by rw [Nat.nth_count hx, Nat.nth_count hy]; exact hl)
  apply le_antisymm
  · rw [rank_of_prime hx]
    exact (nth_mono.monotone (show Nat.count Nat.Prime x + 1 ≤ Nat.count Nat.Prime y from hc)).trans (Nat.nth_count hy).le
  · exact le_of_not_gt fun h => hg _ (before_next hx) h (Nat.prime_nth_prime _)

lemma short_pair (h1 : H1) (h2 : H2) {q : ℕ} (hq : q.Prime) :
    ∃ x : ℕ, x.Prime ∧ q ∣ x + Nat.nth Nat.Prime x.primeCounting ∧
      x + Nat.nth Nat.Prime x.primeCounting < 2 * q * (q + 2) ∧
      (q = 2 → x + Nat.nth Nat.Prime x.primeCounting ≤ 8) := by
  rcases hq.two_le.eq_or_lt with he | ho
  · subst q
    refine ⟨3, by decide, ?_⟩
    have hu : Nat.primeCounting 3 = 2 := by
      simpa only [Nat.nth_prime_one_eq_three] using rank 1
    rw [hu, Nat.nth_prime_two_eq_five]
    decide
  · obtain ⟨x,y,hx,hy,hl,hg,hd,hs⟩ := adjacent h1 h2 hq ho
    refine ⟨x,hx,?_⟩
    rw [next_of_adjacent hx hy hl hg]
    exact ⟨hd,hs,fun h => (ho.ne' h).elim⟩

lemma bound_factor {x q r : ℕ} (hx : x.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd : q ∣ x + Nat.nth Nat.Prime x.primeCounting)
    (he : r ∣ x + Nat.nth Nat.Prime x.primeCounting)
    (hs : x + Nat.nth Nat.Prime x.primeCounting < 2 * q * (q + 2))
    (hsmall : q = 2 → x + Nat.nth Nat.Prime x.primeCounting ≤ 8) : r ≤ q := by
  have hl := before_next hx
  have hy := Nat.prime_nth_prime x.primeCounting
  by_cases hx2 : x = 2
  · subst x
    have hu : Nat.primeCounting 2 = 1 := by
      simpa only [Nat.nth_prime_zero_eq_two] using rank 0
    rw [hu, Nat.nth_prime_one_eq_three] at hd he
    have hf : Nat.Prime (2 + 3) := by decide
    have hq' := hf.eq_one_or_self_of_dvd q hd
    have hr' := hf.eq_one_or_self_of_dvd r he
    have := hq.two_le
    omega
  have hxo := hx.eq_two_or_odd.resolve_left hx2
  have hyo := hy.eq_two_or_odd.resolve_left (by have := hx.two_le; omega)
  have ht : 2 ∣ x + Nat.nth Nat.Prime x.primeCounting := by omega
  by_cases hq2 : q = 2
  · have hb := hsmall hq2
    have hu : x + Nat.nth Nat.Prime x.primeCounting = 8 := by have := hx.two_le; omega
    rw [hu] at he
    have hd2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 3 from he)
    exact (Nat.le_of_dvd (by decide : 0 < 2) hd2).trans hq2.ge
  by_contra! h
  have hqo := hq.eq_two_or_odd.resolve_left hq2
  have hr2 : r ≠ 2 := by have := hq.two_le; omega
  have hro := hr.eq_two_or_odd.resolve_left hr2
  have hqr := (Nat.coprime_primes hq hr).mpr h.ne
  have htq := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have htr := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  have hd' := (htq.mul_right htr).mul_dvd_of_dvd_of_dvd ht (hqr.mul_dvd_of_dvd_of_dvd hd he)
  have hu := Nat.le_of_dvd (by have := hx.two_le; omega) hd'
  have hv := Nat.mul_le_mul_left (2 * q) (show q + 2 ≤ r by omega)
  rw [← mul_assoc] at hu
  exact hs.not_ge (hv.trans hu)

lemma factor_dvd {s q : ℕ} (hq : q.Prime) (he : s.primeFactors.sup id = q) : q ∣ s := by
  by_cases hn : s.primeFactors.Nonempty
  · obtain ⟨r, hr, h⟩ := Finset.exists_mem_eq_sup _ hn id
    rw [← he, h]
    exact Nat.dvd_of_mem_primeFactors hr
  · have hq' := hq.two_le
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at he
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a202063.main := by
  intro h1 h2 n _hn
  have hq : (primeAt n).Prime := Nat.prime_nth_prime _
  obtain ⟨x,hx,hd,hs,hsmall⟩ := short_pair h1 h2 hq
  let S := {p : ℕ | p.Prime ∧ primeAt n ∣ p + Nat.nth Nat.Prime p.primeCounting}
  have hw : x ∈ S := ⟨hx,hd⟩
  let p := A188815 n
  have hp : p ∈ S := Nat.sInf_mem ⟨x,hw⟩
  obtain ⟨hp',hdiv⟩ := hp
  have hle : p ≤ x := Nat.sInf_le hw
  have hsum : p + Nat.nth Nat.Prime p.primeCounting ≤ x + Nat.nth Nat.Prime x.primeCounting :=
    Nat.add_le_add hle (nth_mono.monotone (rank_le hp' hx hle))
  have hbig : A071216 p.primeCounting = primeAt n := by
    rw [A071216, recover hp']
    have hy : primeAt (p.primeCounting + 1) = Nat.nth Nat.Prime p.primeCounting := by
      rw [primeAt, Nat.add_sub_cancel]
    rw [hy]
    apply le_antisymm
    · apply Finset.sup_le
      intro r hr
      exact bound_factor hp' hq (Nat.prime_of_mem_primeFactors hr) hdiv
        (Nat.dvd_of_mem_primeFactors hr) (hsum.trans_lt hs) (fun h => hsum.trans (hsmall h))
    · have hpos := hp'.two_le
      exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq,hdiv,by omega⟩)
  let A := {k : ℕ | 1 ≤ k ∧ A071216 k = primeAt n}
  have ha : p.primeCounting ∈ A := ⟨by rw [rank_of_prime hp']; omega,hbig⟩
  apply le_antisymm
  · exact Nat.sInf_le ha
  · have hu : a n ∈ A := Nat.sInf_mem ⟨_,ha⟩
    obtain ⟨hk,he⟩ := hu
    have hk' : (primeAt (a n)).Prime := Nat.prime_nth_prime _
    have hr : (primeAt (a n)).primeCounting = a n := by
      rw [primeAt, rank]; omega
    have hw' : primeAt (a n) ∈ S := by
      refine ⟨hk',?_⟩
      rw [hr]
      rw [A071216] at he
      have ht : primeAt (a n + 1) = Nat.nth Nat.Prime (a n) := by
        rw [primeAt, Nat.add_sub_cancel]
      rw [ht] at he
      exact factor_dvd hq he
    exact (rank_le hp' hk' (Nat.sInf_le hw')).trans hr.le

end OMA.R_oeis_a202063_R1
