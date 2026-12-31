import OMAStatements.S_oeis_a031157

-- Reduction oeis-a031157.R1 of A031157: Numbers that are both lucky and prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a031157_R1

open OMA.S_oeis_a031157
open Finset

/- For X = z ^ 4, use two estimates with the same comparison quantity
   5 X / floor(log₂ X) ^ 2. We clear the denominator in both estimates.

   The first is a lower bound along a subsequence for a signed sum of
   counts of multiples. Only squarefree moduli up to z ^ 3 occur. The
   condition on the even prefixes of the decreasing list of prime
   factors is the Rosser lower sieve cutoff. The initial coprimality
   restriction removes classes affected by the first few rounds. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ z : ℕ, N < z ∧
    let X := z ^ 4
    let A := (((range X).image (luckySieve X)).filter (fun v => z < v ∧ v ≤ X ∧ v.Coprime 42))
    let P := (Icc 2 z).filter Nat.Prime
    let V := (Icc 1 (z ^ 3)).filter (fun d =>
      let s := d.primeFactors
      (∏ p ∈ s, p) = d ∧ s ⊆ P ∧
      ∀ q ∈ s, (s.filter (q < ·)).card % 2 = 1 →
        (∏ r ∈ s.filter (q < ·), r) * q ^ 3 ≤ z ^ 3)
    5 * (X : ℤ) < (∑ d ∈ V, (-1 : ℤ) ^ d.primeFactors.card * ((A.filter (fun v => d ∣ v)).card : ℤ)) *
      (Nat.log 2 X : ℤ) ^ 2

/- An upper bound on pairs of factors in an earlier sieve row. The
   smaller factor is prime and is at most every prime factor of the
   other one. Only composite values are tested for row membership. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ z : ℕ, N < z →
    let X := z ^ 4
    let B := (range X).image (luckySieve (Nat.sqrt (z ^ 7)))
    (((Ioc z (z ^ 2)) ×ˢ (Ioc z (z ^ 3))).filter (fun a : ℕ × ℕ =>
      a.1.Prime ∧ a.1 ≤ a.2.minFac ∧ a.1 * a.2 ≤ z ^ 4 ∧ a.1 * a.2 ∈ B)).card *
      (Nat.log 2 X) ^ 2 ≤ 5 * X

lemma row_lower (n k : ℕ) : 2 * k + 1 ≤ luckySieve n k := by
  induction n generalizing k with
  | zero => simp [luckySieve]
  | succ n ih =>
    rw [luckySieve]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right k _)) 1) (ih _)

/- The next deletion leaves all these indices fixed, as does every later one. -/
lemma row_persists {n m k : ℕ} (h : n ≤ m) (hk : k < 2 * n + 2) :
    luckySieve m k = luckySieve n k := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have hs := row_lower m (m + 1)
    have hd : k / (luckySieve m (m + 1) - 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [luckySieve]
    simpa only [hd, Nat.add_zero] using ih

lemma row_stable {n k : ℕ} (hk : k < 2 * n + 2) : luckySieve n k = lucky k := by
  unfold lucky
  rcases le_total n k with h | h
  · exact (row_persists h hk).symm
  · exact row_persists h (by omega)

lemma row_lift {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    ∃ j, luckySieve m j = luckySieve n k := by
  induction n, h using Nat.le_induction generalizing k with
  | base => exact ⟨k, rfl⟩
  | succ n _ ih =>
    rw [luckySieve]
    exact ih _

lemma lucky_in_row (n k : ℕ) : ∃ j, luckySieve n j = lucky k := by
  rw [← row_stable (n := n + k) (k := k) (by omega)]
  exact row_lift (by omega) _

/- Toggle one prime to inject the positive terms into the negative terms. -/
lemma cancel_even_terms (S : Finset (Finset ℕ)) (p : ℕ)
    (h : ∀ s ∈ S, s.card % 2 = 0 →
      (if p ∈ s then s.erase p else insert p s) ∈ S) :
    (∑ s ∈ S, (-1 : ℤ) ^ s.card) ≤ 0 := by
  let f := fun s : Finset ℕ => if p ∈ s then s.erase p else insert p s
  have hinv : Function.Involutive f := by
    intro s
    by_cases hp : p ∈ s <;> simp [f, hp]
  let e := fun s : Finset ℕ => s.card % 2 = 0
  have hinj : (S.filter e).card ≤ (S.filter (fun s => ¬ e s)).card := by
    apply card_le_card_of_injOn f _ hinv.injective.injOn
    intro s hs
    obtain ⟨hsS, he⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨h s hsS he, ?_⟩
    unfold e at *
    by_cases hp : p ∈ s
    · have hpos : 0 < s.card := card_pos.mpr ⟨p, hp⟩
      rw [show f s = s.erase p from if_pos hp, card_erase_of_mem hp]
      omega
    · rw [show f s = insert p s from if_neg hp, card_insert_of_notMem hp]
      omega
  rw [← sum_filter_add_sum_filter_not S e]
  have heven : ∑ s ∈ S.filter e, (-1 : ℤ) ^ s.card = ∑ _s ∈ S.filter e, (1 : ℤ) := by
    apply sum_congr rfl
    intro s hs
    exact (Nat.even_iff.mpr (mem_filter.mp hs).2).neg_one_pow
  have hodd : ∑ s ∈ S.filter (fun s => ¬ e s), (-1 : ℤ) ^ s.card =
      ∑ _s ∈ S.filter (fun s => ¬ e s), (-1 : ℤ) := by
    apply sum_congr rfl
    intro s hs
    rw [neg_one_pow_eq_ite, if_neg (fun hv => (mem_filter.mp hs).2 (Nat.even_iff.mp hv))]
  rw [heven, hodd]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg]
  omega

/- Removing the least factor leaves all earlier prefixes unchanged. Adding
   it to an even set creates an odd prefix, which needs no cutoff test. -/
lemma lower_toggle (P : Finset ℕ) (D v p : ℕ) (hp : p ∈ P) (hd : p ∣ v)
    (hl : ∀ q ∈ P, q ∣ v → p ≤ q) :
    let S := (P.powerset.filter (fun s => ∀ q ∈ s, (s.filter (q < ·)).card % 2 = 1 →
      (∏ r ∈ s.filter (q < ·), r) * q ^ 3 ≤ D)).filter
      (fun s => ∀ q ∈ s, q ∣ v)
    ∀ s ∈ S, s.card % 2 = 0 → (if p ∈ s then s.erase p else insert p s) ∈ S := by
  intro S s hs he
  simp only [S, mem_filter, mem_powerset] at hs ⊢
  rcases hs with ⟨⟨hP, hD⟩, hv⟩
  have hmin : ∀ q ∈ s, p ≤ q := fun q hq => hl q (hP hq) (hv q hq)
  split
  · refine ⟨⟨(erase_subset p s).trans hP, ?_⟩, fun q hq => hv q (mem_of_mem_erase hq)⟩
    intro q hq
    have hqs := mem_of_mem_erase hq
    have heq : (s.erase p).filter (q < ·) = s.filter (q < ·) := by
      ext r
      have := hmin q hqs
      simp only [mem_filter, mem_erase]
      grind
    rw [heq]
    exact hD q hqs
  · rename_i hn
    refine ⟨⟨insert_subset hp hP, ?_⟩, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · have heq : (insert q s).filter (q < ·) = s := by
          ext r
          simp only [mem_filter, mem_insert]
          have := hmin r
          grind
        rw [heq]
        omega
      · have heq : (insert p s).filter (q < ·) = s.filter (q < ·) := by
          rw [filter_insert, if_neg (not_lt.mpr (hmin q hq))]
        rw [heq]
        exact hD q hq
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hd
      · exact hv q hq

/- This is the pointwise lower sieve inequality. The least prime factor
   supplies the toggle unless the only contributing divisor is one. -/
lemma lower_one {z D v : ℕ} (hv : 1 < v) :
    let P := (Icc 2 z).filter Nat.Prime
    let W := P.powerset.filter (fun s => ∀ q ∈ s, (s.filter (q < ·)).card % 2 = 1 →
      (∏ r ∈ s.filter (q < ·), r) * q ^ 3 ≤ D)
    (∑ s ∈ W with ∀ q ∈ s, q ∣ v, (-1 : ℤ) ^ s.card) ≤ if z < v.minFac then 1 else 0 := by
  intro P W
  split
  · rename_i hz
    have hw : W.filter (fun s => ∀ q ∈ s, q ∣ v) = {∅} := by
      ext s
      constructor
      · intro hs
        obtain ⟨hw, hd⟩ := mem_filter.mp hs
        have hsP : s ⊆ P := mem_powerset.mp (mem_filter.mp hw).1
        rw [mem_singleton, eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨hle, hge⟩ := mem_Icc.mp (mem_filter.mp (hsP hq)).1
        exact (not_lt.mpr ((Nat.minFac_le_of_dvd hle (hd q hq)).trans hge)) hz
      · simp only [mem_singleton]
        rintro rfl
        simp [W]
    rw [hw]
    simp
  · rename_i hz
    have hp := Nat.minFac_prime hv.ne'
    have hm : v.minFac ∈ P :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, not_lt.mp hz⟩, hp⟩
    exact cancel_even_terms _ v.minFac
      (lower_toggle P D v v.minFac hm (Nat.minFac_dvd v)
        (fun q hq hd => Nat.minFac_le_of_dvd (mem_filter.mp hq).2.two_le hd))

/- Exchange the sums over prime sets and over integers being sifted. -/
lemma sieve_bound (A : Finset ℕ) (ha : ∀ v ∈ A, 1 < v) (z D : ℕ) :
    let P := (Icc 2 z).filter Nat.Prime
    let W := P.powerset.filter (fun s => ∀ q ∈ s, (s.filter (q < ·)).card % 2 = 1 →
      (∏ r ∈ s.filter (q < ·), r) * q ^ 3 ≤ D)
    (∑ s ∈ W, (-1 : ℤ) ^ s.card * ((A.filter (fun v => ∀ q ∈ s, q ∣ v)).card : ℤ)) ≤
      ((A.filter (fun v => z < v.minFac)).card : ℤ) := by
  intro P W
  calc
    _ = ∑ s ∈ W, ∑ v ∈ A, if ∀ q ∈ s, q ∣ v then (-1 : ℤ) ^ s.card else 0 := by
        apply sum_congr rfl
        intro s _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ v ∈ A, ∑ s ∈ W with ∀ q ∈ s, q ∣ v, (-1 : ℤ) ^ s.card := by
        rw [sum_comm]
        simp only [sum_filter]
    _ ≤ ∑ v ∈ A, if z < v.minFac then (1 : ℤ) else 0 :=
        sum_le_sum fun v hv => lower_one (ha v hv)
    _ = _ := sum_boole _ _

/- Use the last even prefix. If the cardinality is odd, the extra
   factor is smaller than the last prime of that prefix. -/
lemma short_support (z : ℕ) (hz : 1 ≤ z) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 2 ≤ p ∧ p ≤ z)
    (h : ∀ q ∈ s, (s.filter (q < ·)).card % 2 = 1 →
      (∏ r ∈ s.filter (q < ·), r) * q ^ 3 ≤ z ^ 3) :
    (∏ p ∈ s, p) ≤ z ^ 3 := by
  rcases s.eq_empty_or_nonempty with h0 | hs'
  · rw [h0, prod_empty]
    exact Nat.one_le_pow _ _ hz
  let p := s.min' hs'
  have hp : p ∈ s := min'_mem _ _
  have hl : ∀ q ∈ s, p ≤ q := fun q hq => min'_le _ _ hq
  let t := s.erase p
  have ht : s.filter (p < ·) = t := by
    ext q
    have := hl q
    simp only [mem_filter, t, mem_erase]
    grind
  have he : (∏ q ∈ s, q) = (∏ q ∈ t, q) * p := (prod_erase_mul _ _ hp).symm
  rw [he]
  by_cases ho : t.card % 2 = 1
  · have hcut := h p hp
    rw [ht] at hcut
    exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) p)).trans (hcut ho)
  rcases t.eq_empty_or_nonempty with h0 | ht'
  · rw [h0, prod_empty, one_mul]
    exact (hs p hp).2.trans (Nat.le_self_pow (by decide : 3 ≠ 0) z)
  let q := t.min' ht'
  have hq : q ∈ t := min'_mem _ _
  have hq' : q ∈ s := mem_of_mem_erase hq
  have hpq := hl q hq'
  have htq : s.filter (q < ·) = t.erase q := by
    ext r
    have hqr : r ∈ t → q ≤ r := fun hr => min'_le _ _ hr
    simp only [mem_filter, t, mem_erase] at *
    grind
  have hcut := h q hq'
  rw [htq, card_erase_of_mem hq] at hcut
  have hp' : 0 < t.card := card_pos.mpr ht'
  rw [← prod_erase_mul _ _ hq, mul_assoc]
  exact (Nat.mul_le_mul_left _ (show q * p ≤ q ^ 3 from
    calc
      q * p ≤ q * q := Nat.mul_le_mul_left q hpq
      _ = q ^ 2 := (sq q).symm
      _ ≤ q ^ 3 := Nat.pow_le_pow_right (by have := (hs q hq').1; omega) (by decide))).trans
        (hcut (by omega))

/- Reindex by the product of the primes so the estimate only concerns
   counts in ordinary arithmetic progressions with bounded moduli. -/
lemma divisibility_sum (z : ℕ) (hz : 1 ≤ z) (A : Finset ℕ) :
    let P := (Icc 2 z).filter Nat.Prime
    let W := P.powerset.filter (fun s => ∀ q ∈ s, (s.filter (q < ·)).card % 2 = 1 →
      (∏ r ∈ s.filter (q < ·), r) * q ^ 3 ≤ z ^ 3)
    let V := (Icc 1 (z ^ 3)).filter (fun d =>
      let s := d.primeFactors
      (∏ p ∈ s, p) = d ∧ s ⊆ P ∧
      ∀ q ∈ s, (s.filter (q < ·)).card % 2 = 1 →
        (∏ r ∈ s.filter (q < ·), r) * q ^ 3 ≤ z ^ 3)
    (∑ s ∈ W, (-1 : ℤ) ^ s.card * ((A.filter (fun v => ∀ q ∈ s, q ∣ v)).card : ℤ)) =
      (∑ d ∈ V, (-1 : ℤ) ^ d.primeFactors.card * ((A.filter (fun v => d ∣ v)).card : ℤ)) := by
  intro P W V
  have hm : ∀ s ∈ W, s ⊆ P := fun s h => mem_powerset.mp (mem_filter.mp h).1
  have hp : ∀ s ∈ W, ∀ q ∈ s, q.Prime :=
    fun s h q hq => (mem_filter.mp (hm s h hq)).2
  have hpf : ∀ s ∈ W, (∏ p ∈ s, p).primeFactors = s :=
    fun s hs => Nat.primeFactors_prod (hp s hs)
  apply sum_bij (fun s _ => ∏ q ∈ s, q)
  · intro s hs
    have hpos : 0 < ∏ q ∈ s, q := prod_pos fun q hq => (hp s hs q hq).pos
    have htop := short_support z hz s
      (fun _ hq => mem_Icc.mp (mem_filter.mp (hm s hs hq)).1) (mem_filter.mp hs).2
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨hpos, htop⟩, ?_⟩
    dsimp only
    rw [hpf s hs]
    exact ⟨rfl, hm s hs, (mem_filter.mp hs).2⟩
  · intro s hs t ht he
    exact (hpf s hs).symm.trans ((congrArg Nat.primeFactors he).trans (hpf t ht))
  · intro d hd
    obtain ⟨_, he, hP, hc⟩ := mem_filter.mp hd
    exact ⟨d.primeFactors, mem_filter.mpr ⟨mem_powerset.mpr hP, hc⟩, he⟩
  · intro s hs
    have he : A.filter (fun v => ∀ q ∈ s, q ∣ v) =
        A.filter (fun v => (∏ q ∈ s, q) ∣ v) := by
      ext v
      simp only [mem_filter]
      apply and_congr_right
      intro _
      exact ⟨prod_primes_dvd v (fun q hq => (hp s hs q hq).prime),
        fun hd q hq => (dvd_prod_of_mem (fun r => r) hq).trans hd⟩
    rw [he, hpf s hs]

/- A composite with no prime factor at most z has its least prime
   factor in (z, z ^ 2] and the complementary factor in (z, z ^ 3]. -/
lemma factor_box {z v : ℕ} (hz : 1 ≤ z) (hv : z < v) (hx : v ≤ z ^ 4)
    (hr : z < v.minFac) (hn : ¬ v.Prime) :
    let p := v.minFac
    let m := v / p
    p ∈ Ioc z (z ^ 2) ∧ m ∈ Ioc z (z ^ 3) ∧ p.Prime ∧ p ≤ m.minFac ∧ p * m = v := by
  intro p m
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p * m = v := Nat.mul_div_cancel' (Nat.minFac_dvd v)
  have hm : m ≠ 1 := by
    intro h
    rw [h, mul_one] at he
    exact hn (he ▸ hp)
  have hdm : m ∣ v := ⟨p, he.symm.trans (mul_comm _ _)⟩
  have hpm : p ≤ m.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime hm).two_le ((Nat.minFac_dvd m).trans hdm)
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hdm (by omega)
  have hp_le := hpm.trans (Nat.minFac_le hmpos)
  have hsmall : p ≤ z ^ 2 := by
    have hsq : p ^ 2 ≤ (z ^ 2) ^ 2 := by
      rw [sq, ← show z ^ 4 = (z ^ 2) ^ 2 by ring]
      exact (Nat.mul_le_mul_left p hp_le).trans (he.le.trans hx)
    nlinarith
  have hlarge : m ≤ z ^ 3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < z by omega)
    calc
      z * m ≤ p * m := Nat.mul_le_mul_right _ hr.le
      _ = v := he
      _ ≤ z ^ 4 := hx
      _ = z * z ^ 3 := by ring
  exact ⟨mem_Ioc.mpr ⟨hr, hsmall⟩, mem_Ioc.mpr ⟨lt_of_lt_of_le hr hp_le, hlarge⟩,
    hp, hpm, he⟩

/- The factor pair determines its product, including on the diagonal.
   We can therefore count the pairs in any superset B of A. -/
lemma composite_bound (A B : Finset ℕ) (z : ℕ) (hz : 1 ≤ z)
    (ha : ∀ v ∈ A, z < v ∧ v ≤ z ^ 4) (hb : A ⊆ B) :
    (A.filter (fun v => z < v.minFac)).card ≤
      (A.filter Nat.Prime).card + (((Ioc z (z ^ 2)) ×ˢ (Ioc z (z ^ 3))).filter (fun a : ℕ × ℕ =>
      a.1.Prime ∧ a.1 ≤ a.2.minFac ∧ a.1 * a.2 ≤ z ^ 4 ∧ a.1 * a.2 ∈ B)).card := by
  let S := A.filter (fun v => z < v.minFac)
  rw [← card_filter_add_card_filter_not (s := S) Nat.Prime]
  apply Nat.add_le_add
  · apply card_le_card
    intro v hv
    obtain ⟨hs, hp⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1, hp⟩
  · apply card_le_card_of_injOn (fun v => (v.minFac, v / v.minFac))
    · intro v hv
      obtain ⟨hs, hn⟩ := mem_filter.mp hv
      obtain ⟨hav, hr⟩ := mem_filter.mp hs
      obtain ⟨hzv, hx⟩ := ha v hav
      obtain ⟨hp, hm, hpr, hpm, he⟩ := factor_box hz hzv hx hr hn
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, hm⟩, hpr, hpm,
        he.le.trans hx, he.symm ▸ hb hav⟩
    · intro v _ w _ heq
      have h := congrArg (fun a : ℕ × ℕ => a.1 * a.2) heq
      simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd _)] using h

/- The two bounds force a positive prime count in A. -/
lemma enough_hits (A B : Finset ℕ) (z L : ℕ) (hz : 1 ≤ z)
    (ha : ∀ v ∈ A, z < v ∧ v ≤ z ^ 4) (hb : A ⊆ B)
    (hw : let P := (Icc 2 z).filter Nat.Prime
          let V := (Icc 1 (z ^ 3)).filter (fun d =>
            let s := d.primeFactors
            (∏ p ∈ s, p) = d ∧ s ⊆ P ∧
            ∀ q ∈ s, (s.filter (q < ·)).card % 2 = 1 →
              (∏ r ∈ s.filter (q < ·), r) * q ^ 3 ≤ z ^ 3)
          5 * ((z ^ 4 : ℕ) : ℤ) <
            (∑ d ∈ V, (-1 : ℤ) ^ d.primeFactors.card * ((A.filter (fun v => d ∣ v)).card : ℤ)) * (L : ℤ))
    (hc : (((Ioc z (z ^ 2)) ×ˢ (Ioc z (z ^ 3))).filter (fun a : ℕ × ℕ =>
      a.1.Prime ∧ a.1 ≤ a.2.minFac ∧ a.1 * a.2 ≤ z ^ 4 ∧ a.1 * a.2 ∈ B)).card * L ≤ 5 * z ^ 4) :
    ∃ v ∈ A, Nat.Prime v := by
  let C := (((Ioc z (z ^ 2)) ×ˢ (Ioc z (z ^ 3))).filter (fun a : ℕ × ℕ =>
      a.1.Prime ∧ a.1 ≤ a.2.minFac ∧ a.1 * a.2 ≤ z ^ 4 ∧ a.1 * a.2 ∈ B))
  have hupper : (C.card : ℤ) * (L : ℤ) ≤ 5 * ((z ^ 4 : ℕ) : ℤ) := by
    have : C.card * L ≤ 5 * z ^ 4 := hc
    exact_mod_cast this
  have hs := sieve_bound A (fun v hv => lt_of_le_of_lt hz (ha v hv).1) z (z ^ 3)
  dsimp only at hs hw
  rw [divisibility_sum z hz A] at hs
  have hlower := lt_of_lt_of_le hw (mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg L))
  have hk : C.card < (A.filter (fun v => z < v.minFac)).card := by
    by_contra! hn
    have hle := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hn) (Int.natCast_nonneg L)
    exact (not_lt.mpr (hle.trans hupper)) hlower
  have ht : (A.filter (fun v => z < v.minFac)).card ≤ (A.filter Nat.Prime).card + C.card :=
    composite_bound A B z hz ha hb
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (A.filter Nat.Prime).card by omega)
  exact ⟨v, mem_filter.mp hv⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a031157.main := by
  intro h1 h2
  obtain ⟨N, hc⟩ := h2
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨z, hz, hw⟩ := h1 (max M N)
  let X := z ^ 4
  let A := (((range X).image (luckySieve X)).filter (fun v => z < v ∧ v ≤ X ∧ v.Coprime 42))
  let B := (range X).image (luckySieve (Nat.sqrt (z ^ 7)))
  have ha : ∀ v ∈ A, z < v ∧ v ≤ z ^ 4 := by
    intro v hv
    obtain ⟨_, hvz, hvx, _⟩ := mem_filter.mp hv
    exact ⟨hvz, hvx⟩
  have hl : ∀ v ∈ A, IsLucky v := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    have hk' := mem_range.mp hk
    exact ⟨k, (row_stable (n := X) (k := k) (by omega)).symm⟩
  have hb : A ⊆ B := by
    intro v hv
    obtain ⟨k, hk⟩ := hl v hv
    obtain ⟨j, hj⟩ := lucky_in_row (Nat.sqrt (z ^ 7)) k
    have he := hj.trans hk
    have hu := (row_lower _ _).trans he.le
    have hvx : v ≤ X := (ha v hv).2
    exact mem_image.mpr ⟨j, mem_range.mpr (by omega), he⟩
  have hw' := hw
  simp only [Nat.cast_pow] at hw'
  obtain ⟨v, hv, hp⟩ := enough_hits A B z ((Nat.log 2 X) ^ 2) (by omega) ha hb
    (by simp only [Nat.cast_pow]; exact hw') (hc z (by omega))
  exact ⟨v, ⟨hl v hv, hp⟩, lt_trans (by omega : M < z) (ha _ hv).1⟩

end OMA.R_oeis_a031157_R1
