import OMAReductions.R_oeis_a384004_R1_H2_R1
import Mathlib

/-!
Reduce OMA.R_oeis_a384004_R1_H2_R1.H2 by partitioning the 2-prime-factor eligible powerful number k
into three cases and exploiting smoothObstruct via exact O(log k) two-pointer streams of pure-power
ranks (row {p, q} (p ^ i) and row {p, q} (q ^ j)) plus plain-Nat O((log t)^2) smooth counters:
1. If k.primeFactors is neither {2, 3} nor {2, 5}, both smoothObstruct {2, 3} n and
   smoothObstruct {2, 5} n hold. A chunked lockstep two-pointer intersection over (1519, 70665]
   (1562 steps) leaves only 4 candidates (2932, 2986, 11543, 19989), each refuted by an explicit
   {2, 3, 5}- or {2, 3, 7}-smooth witness divisible by all three primes (max 78 bits, 1651 ops).
   Hence 70665 < n and 2 ^ 472 < k (since (row {2, 3} (2 ^ 472)).card = 70666).
2. If k.primeFactors = {2, 5}, smoothObstruct {2, 3} n and smoothObstruct {2, 3, r} n (for
   r in {5, 7, 11, 13}) hold. Matching all 85 elements of the {2, 3} pure-power rank stream in
   (1519, 4676] (196 steps) against explicit witnesses (max 49 bits) proves 4676 < n and
   2 ^ 145 < k (since (row {2, 5} (2 ^ 145)).card = 4633).
3. Three-way disjoint split of the remaining pairs by k.primeFactors:
   H1: k.primeFactors = {2, 3};
   H2: k.primeFactors = {2, 5} with 4676 < n and 2 ^ 145 < k;
   H3: k.primeFactors.card = 2, not {2, 3}, not {2, 5} with 70665 < n and 2 ^ 472 < k.
-/

namespace OMA.R_oeis_a384004_R1_H2_R1_H1_R1
open OMA.S_oeis_a384004

/-! Section A: Self-contained smooth-row basics and prime-pair dominance -/

private def smoothObstruct' (P : Finset ℕ) (n : ℕ) : Prop :=
  ∀ t, 0 < t → t.primeFactors ⊆ P →
    ((Finset.Icc 1 t).filter (fun m => m.primeFactors ⊆ P)).card = n → ∃ p ∈ P, ¬ p ∣ t

private def elig' (n k : ℕ) : Prop :=
  1519 < n ∧ 20000000 < k ∧ Powerful k ∧ (¬ ∃ p e : ℕ, p.Prime ∧ k = p ^ e) ∧ A010846 k = n ∧
  (k.primeFactors.card = 2 → 2 ^ 68 < k ∧ 3 * n ≤ (Nat.log 2 k + 3) ^ 2) ∧
  (k.primeFactors.card = 3 → 955514880 ≤ k ∧ 18 * n ≤ (Nat.log 2 k + 4) ^ 3) ∧
  (k.primeFactors.card = 4 → 180 * n ≤ (Nat.log 2 k + 6) ^ 4) ∧
  (6 ≤ k.primeFactors.card → 901800900 ≤ k) ∧
  (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ∀ f : ℕ → ℕ,
    (∀ p ∈ k.primeFactors, f p ∈ P) → Set.InjOn f k.primeFactors →
    (∀ p ∈ k.primeFactors, f p ≤ p) →
    ((∃ p ∈ k.primeFactors, f p < p) ∨ ∃ q ∈ P, (∀ p ∈ k.primeFactors, f p ≠ q) ∧ q < k) →
    smoothObstruct' P n)

private def row (s : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m => m.primeFactors ⊆ s)

private theorem in_row {s : Finset ℕ} {m n : ℕ} :
    m ∈ row s n ↔ (1 ≤ m ∧ m ≤ n) ∧ m.primeFactors ⊆ s := by
  simp [row]

private theorem row_zero (s : Finset ℕ) : row s 0 = ∅ := by
  simp [row]

private theorem row_one (s : Finset ℕ) : row s 1 = {1} := by
  ext m
  simp only [in_row, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; omega
  · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, by simp⟩

private theorem row_mono {s : Finset ℕ} {a b : ℕ} (h : a ≤ b) : row s a ⊆ row s b := by
  intro m hm
  rw [in_row] at hm ⊢
  exact ⟨⟨hm.1.1, hm.1.2.trans h⟩, hm.2⟩

private theorem row_empty {n : ℕ} (hn : 0 < n) : row ∅ n = {1} := by
  ext m
  rw [Finset.mem_singleton, in_row]
  constructor
  · rintro ⟨⟨hp, _⟩, sub⟩
    by_contra hm
    have pr := Nat.minFac_prime hm
    exact Finset.notMem_empty _ (sub (Nat.mem_primeFactors.mpr ⟨pr, Nat.minFac_dvd _, by omega⟩))
  · rintro rfl
    exact ⟨⟨by decide, hn⟩, by simp⟩

private theorem row_insert {p n : ℕ} {s : Finset ℕ} (pp : p.Prime) (fresh : p ∉ s) :
    (row (insert p s) n).card = (row s n).card + (row (insert p s) (n / p)).card := by
  let a := row s n
  let b := row (insert p s) (n / p)
  have image_mem (v : ℕ) (hv : v ∈ b) : v * p ∈ row (insert p s) n := by
    obtain ⟨⟨vp, vl⟩, sup⟩ := in_row.mp hv
    apply in_row.mpr
    refine ⟨⟨Nat.mul_pos vp pp.pos, (Nat.le_div_iff_mul_le pp.pos).mp vl⟩, ?_⟩
    rw [Nat.primeFactors_mul (by omega) pp.ne_zero, pp.primeFactors]
    exact Finset.union_subset sup (by simp)
  have eq : row (insert p s) n = a ∪ b.image (fun v => v * p) := by
    ext m
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hm
      obtain ⟨⟨mp, ml⟩, sup⟩ := in_row.mp hm
      by_cases divides : p ∣ m
      · obtain ⟨v, rfl⟩ := divides
        have vp : 0 < v := by by_contra! h; simp_all
        right
        refine ⟨v, in_row.mpr ⟨⟨vp, (Nat.le_div_iff_mul_le pp.pos).mpr
          (by simpa [Nat.mul_comm] using ml)⟩, ?_⟩, Nat.mul_comm _ _⟩
        exact (Nat.primeFactors_mono (by simp) (by omega : p * v ≠ 0)).trans sup
      · left
        refine in_row.mpr ⟨⟨mp, ml⟩, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp (sup hq) with rfl | h
        · exact False.elim (divides (Nat.mem_primeFactors.mp hq).2.1)
        · exact h
    · rintro (h | ⟨v, h, rfl⟩)
      · have hm := in_row.mp h
        exact in_row.mpr ⟨hm.1, hm.2.trans (Finset.subset_insert _ _)⟩
      · exact image_mem _ h
  have dis : Disjoint a (b.image fun v => v * p) := by
    apply Finset.disjoint_left.mpr
    intro m hm hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
    have hh := in_row.mp hm
    exact fresh (hh.2 (Nat.mem_primeFactors.mpr ⟨pp, by simp, by omega⟩))
  rw [eq, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective]
  exact fun _ _ h => Nat.eq_of_mul_eq_mul_right pp.pos h

private theorem card_row_singleton {p : ℕ} (hp : p.Prime) :
    ∀ e z : ℕ, p ^ e ≤ z → z < p ^ (e + 1) → (row {p} z).card = e + 1
  | 0, z, hlo, hhi => by
    have hz : 0 < z := by simp at hlo; omega
    have hzd : z / p = 0 := Nat.div_eq_of_lt (by simpa using hhi)
    have hr := row_insert (p := p) (n := z) (s := ∅) hp (by simp)
    have hset : insert p (∅ : Finset ℕ) = {p} := rfl
    rw [hset] at hr
    rw [hr, row_empty hz, Finset.card_singleton, hzd, row_zero, Finset.card_empty]
  | e + 1, z, hlo, hhi => by
    have hz : 0 < z := lt_of_lt_of_le (pow_pos hp.pos _) hlo
    have hlo' : p ^ e ≤ z / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [pow_succ] at hlo)
    have hhi' : z / p < p ^ (e + 1) := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [pow_succ] at hhi)
    have hr := row_insert (p := p) (n := z) (s := ∅) hp (by simp)
    have hset : insert p (∅ : Finset ℕ) = {p} := rfl
    rw [hset] at hr
    rw [hr, row_empty hz, Finset.card_singleton, card_row_singleton hp e (z / p) hlo' hhi']
    omega

private theorem row_pair_pow_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlt_prev : ∀ j < b, q ^ j < p ^ a) (hgt_next : p ^ a < q ^ b) :
    (row {p, q} (p ^ a)).card = (row {p, q} (p ^ (a - 1))).card + b := by
  have hr := row_insert (p := p) (s := {q}) (n := p ^ a) hp (by simp [hpq])
  have hset : insert p ({q} : Finset ℕ) = {p, q} := rfl
  rw [hset] at hr
  have hdiv : p ^ a / p = p ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    exact Nat.mul_div_cancel _ hp.pos
  rw [hr, hdiv, Nat.add_comm]
  congr 1
  exact (card_row_singleton hq (b - 1) (p ^ a)
    (le_of_lt (hlt_prev (b - 1) (by omega)))
    (by simpa [show b - 1 + 1 = b by omega] using hgt_next)).trans (by omega)

private theorem exists_row_eq {P : Finset ℕ} {K n : ℕ} (hn : 1 ≤ n) (hle : n ≤ (row P K).card) :
    ∃ t, 0 < t ∧ t ≤ K ∧ t.primeFactors ⊆ P ∧ (row P t).card = n := by
  induction K with
  | zero => rw [row_zero, Finset.card_empty] at hle; omega
  | succ K ih =>
    by_cases hsub : (K + 1).primeFactors ⊆ P
    · have hrow : row P (K + 1) = insert (K + 1) (row P K) := by
        ext m; simp only [in_row, Finset.mem_insert]
        constructor
        · rintro ⟨⟨mp, ml⟩, hs⟩
          by_cases he : m = K + 1
          · exact Or.inl he
          · exact Or.inr ⟨⟨mp, by omega⟩, hs⟩
        · rintro (rfl | ⟨⟨mp, ml⟩, hs⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hsub⟩
          · exact ⟨⟨mp, by omega⟩, hs⟩
      have hnot : K + 1 ∉ row P K := by simp [in_row]
      rw [hrow, Finset.card_insert_of_notMem hnot] at hle
      by_cases hprev : n ≤ (row P K).card
      · obtain ⟨t, tp, tl, ts, tc⟩ := ih hprev
        exact ⟨t, tp, by omega, ts, tc⟩
      · refine ⟨K + 1, by omega, le_rfl, hsub, ?_⟩
        rw [hrow, Finset.card_insert_of_notMem hnot]; omega
    · have hrow : row P (K + 1) = row P K := by
        ext m; simp only [in_row]
        constructor
        · rintro ⟨⟨mp, ml⟩, hs⟩
          refine ⟨⟨mp, ?_⟩, hs⟩
          by_contra! hgt
          have he : m = K + 1 := by omega
          exact hsub (he ▸ hs)
        · rintro ⟨⟨mp, ml⟩, hs⟩
          exact ⟨⟨mp, by omega⟩, hs⟩
      rw [hrow] at hle
      obtain ⟨t, tp, tl, ts, tc⟩ := ih hle
      exact ⟨t, tp, by omega, ts, tc⟩

private theorem exists_pow_of_sub_singleton {t p : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hsub : t.primeFactors ⊆ {p}) : ∃ e : ℕ, t = p ^ e :=
  ⟨t.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    (fun {d} hd hdt => Finset.mem_singleton.mp
      (hsub (Nat.mem_primeFactors.mpr ⟨hd, hdt, by omega⟩)))⟩

private theorem smooth_obstruct_pair_mem {p q n K : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : 1 ≤ n) (hle : n ≤ (row {p, q} K).card) (hobs : smoothObstruct' {p, q} n) :
    ∃ e : ℕ, (row {p, q} (p ^ e)).card = n ∨ (row {p, q} (q ^ e)).card = n := by
  obtain ⟨t, ht, _, hts, htc⟩ := exists_row_eq hn hle
  obtain ⟨r, hr, hndvd⟩ := hobs t ht hts htc
  rcases Finset.mem_insert.mp hr with rfl | hrq
  · have hsub : t.primeFactors ⊆ {q} := by
      intro d hd
      rcases Finset.mem_insert.mp (hts hd) with rfl | hdq
      · exact False.elim (hndvd (Nat.mem_primeFactors.mp hd).2.1)
      · exact hdq
    obtain ⟨e, rfl⟩ := exists_pow_of_sub_singleton ht hq hsub
    exact ⟨e, Or.inr htc⟩
  · have hr_eq : r = q := Finset.mem_singleton.mp hrq
    subst hr_eq
    have hsub : t.primeFactors ⊆ {p} := by
      intro d hd
      rcases Finset.mem_insert.mp (hts hd) with hdp | hdq
      · exact Finset.mem_singleton.mpr hdp
      · have hd_eq : d = r := Finset.mem_singleton.mp hdq
        subst hd_eq
        exact False.elim (hndvd (Nat.mem_primeFactors.mp hd).2.1)
    obtain ⟨e, rfl⟩ := exists_pow_of_sub_singleton ht hp hsub
    exact ⟨e, Or.inl htc⟩

private theorem pair_pow_factorization {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm0 : m ≠ 0) (hsub : m.primeFactors ⊆ {p, q}) :
    p ^ (m.factorization p) * q ^ (m.factorization q) = m := by
  have hsupp : m.factorization.support = m.primeFactors := Nat.support_factorization m
  have hprod : ∏ r ∈ ({p, q} : Finset ℕ), r ^ (m.factorization r) = m := by
    rw [← Finset.prod_subset hsub]
    · rw [← hsupp]; exact Nat.prod_factorization_pow_eq_self hm0
    · intro r _ hnot
      have hz : m.factorization r = 0 := by
        by_contra hne
        exact hnot (hsupp ▸ Finsupp.mem_support_iff.mpr hne)
      simp [hz]
  rwa [Finset.prod_pair hpq] at hprod

private theorem primeFactors_mul_pair_pow_sub {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p ^ a * q ^ b).primeFactors ⊆ {p, q} := by
  intro r hr
  have rp : r.Prime := (Nat.mem_primeFactors.mp hr).1
  have rd : r ∣ p ^ a * q ^ b := (Nat.mem_primeFactors.mp hr).2.1
  rcases rp.dvd_mul.mp rd with h | h
  · have : r = p := (Nat.prime_dvd_prime_iff_eq rp hp).mp (rp.dvd_of_dvd_pow h)
    simp [this]
  · have : r = q := (Nat.prime_dvd_prime_iff_eq rp hq).mp (rp.dvd_of_dvd_pow h)
    simp [this]

private theorem row_pair_le {p q p' q' k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp' : p'.Prime) (hq' : q'.Prime) (hpq' : p' ≠ q') (hle1 : p' ≤ p) (hle2 : q' ≤ q) :
    (row {p, q} k).card ≤ (row {p', q'} k).card := by
  let g : ℕ → ℕ := fun m => p' ^ (m.factorization p) * q' ^ (m.factorization q)
  have hfac_p (m : ℕ) : (g m).factorization p' = m.factorization p := by
    change (p' ^ (m.factorization p) * q' ^ (m.factorization q)).factorization p' = _
    rw [Nat.factorization_mul (pow_ne_zero _ hp'.ne_zero) (pow_ne_zero _ hq'.ne_zero),
      hp'.factorization_pow, hq'.factorization_pow, Finsupp.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq', Nat.add_zero]
  have hfac_q (m : ℕ) : (g m).factorization q' = m.factorization q := by
    change (p' ^ (m.factorization p) * q' ^ (m.factorization q)).factorization q' = _
    rw [Nat.factorization_mul (pow_ne_zero _ hp'.ne_zero) (pow_ne_zero _ hq'.ne_zero),
      hp'.factorization_pow, hq'.factorization_pow, Finsupp.add_apply,
      Finsupp.single_eq_of_ne hpq'.symm, Finsupp.single_eq_same, Nat.zero_add]
  have hinj : Set.InjOn g (row {p, q} k) := by
    intro m1 hm1 m2 hm2 heq
    obtain ⟨⟨h1p, _⟩, h1s⟩ := in_row.mp hm1
    obtain ⟨⟨h2p, _⟩, h2s⟩ := in_row.mp hm2
    have e1 : m1.factorization p = m2.factorization p := by
      have := congrArg (fun x => x.factorization p') heq
      simpa [hfac_p] using this
    have e2 : m1.factorization q = m2.factorization q := by
      have := congrArg (fun x => x.factorization q') heq
      simpa [hfac_q] using this
    rw [← pair_pow_factorization hp hq hpq (by omega) h1s,
      ← pair_pow_factorization hp hq hpq (by omega) h2s, e1, e2]
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨mp, ml⟩, hs⟩ := in_row.mp hm
  have hgm_le : g m ≤ m := by
    calc
      p' ^ (m.factorization p) * q' ^ (m.factorization q)
        ≤ p ^ (m.factorization p) * q ^ (m.factorization q) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hle1 _) (Nat.pow_le_pow_left hle2 _)
      _ = m := pair_pow_factorization hp hq hpq (by omega) hs
  exact in_row.mpr ⟨⟨Nat.mul_pos (pow_pos hp'.pos _) (pow_pos hq'.pos _), hgm_le.trans ml⟩,
    primeFactors_mul_pair_pow_sub hp' hq'⟩

private theorem prime_pair_ordered {k : ℕ} (hc : k.primeFactors.card = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ k.primeFactors = {p, q} := by
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hc
  have hx : x.Prime := (Nat.mem_primeFactors.mp (by rw [hset]; simp)).1
  have hy : y.Prime := (Nat.mem_primeFactors.mp (by rw [hset]; simp)).1
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨x, y, hx, hy, hlt, hset⟩
  · exact ⟨y, x, hy, hx, hgt, by rw [hset, Finset.pair_comm]⟩

private theorem smoothObstruct_of_pair_dom {k n p q : ℕ}
    (hobs : ∀ P : Finset ℕ, (∀ d ∈ P, d.Prime) → ∀ f : ℕ → ℕ,
      (∀ d ∈ k.primeFactors, f d ∈ P) → Set.InjOn f k.primeFactors →
      (∀ d ∈ k.primeFactors, f d ≤ d) →
      ((∃ d ∈ k.primeFactors, f d < d) ∨ ∃ u ∈ P, (∀ d ∈ k.primeFactors, f d ≠ u) ∧ u < k) →
      smoothObstruct' P n)
    (hpq : p ≠ q) (hpf : k.primeFactors = {p, q})
    (P : Finset ℕ) (hP : ∀ d ∈ P, d.Prime)
    (a b : ℕ) (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (hle1 : a ≤ p) (hle2 : b ≤ q) (hdrop : a < p ∨ b < q) :
    smoothObstruct' P n := by
  let f : ℕ → ℕ := fun d => if d = p then a else b
  have hfp : f p = a := if_pos rfl
  have hfq : f q = b := if_neg hpq.symm
  refine hobs P hP f ?_ ?_ ?_ (Or.inl ?_)
  · intro d hd
    rw [hpf] at hd
    rcases Finset.mem_insert.mp hd with rfl | hdq
    · rwa [hfp]
    · rw [Finset.mem_singleton.mp hdq, hfq]; exact hb
  · intro d1 hd1 d2 hd2 heq
    rw [hpf] at hd1 hd2
    rcases Finset.mem_insert.mp hd1 with rfl | hd1q <;>
    rcases Finset.mem_insert.mp hd2 with rfl | hd2q
    · rfl
    · rw [Finset.mem_singleton.mp hd2q, hfp, hfq] at heq; exact False.elim (hab heq)
    · rw [Finset.mem_singleton.mp hd1q, hfp, hfq] at heq; exact False.elim (hab heq.symm)
    · rw [Finset.mem_singleton.mp hd1q, Finset.mem_singleton.mp hd2q]
  · intro d hd
    rw [hpf] at hd
    rcases Finset.mem_insert.mp hd with rfl | hdq
    · rwa [hfp]
    · rw [Finset.mem_singleton.mp hdq, hfq]; exact hle2
  · rcases hdrop with hlt | hlt
    · exact ⟨p, by rw [hpf]; simp, by rwa [hfp]⟩
    · exact ⟨q, by rw [hpf]; simp, by rwa [hfq]⟩

/-! Section B: Plain-Nat O((log t)^2) smooth counters for {2, r} and {2, 3, r} -/

private theorem div_pow_range {r s e z : ℕ} (hr : r.Prime) (hlo : 2 ^ s < r)
    (hhi : r < 2 ^ (s + 1)) (hs : 1 ≤ s) (hzl : 2 ^ e ≤ z) (hzu : z < 2 * 2 ^ e)
    (hz' : z / r ≠ 0) :
    s ≤ e ∧
    (2 ^ e / 2 ^ s ≤ z / r → 2 ^ (e - s) = 2 ^ e / 2 ^ s ∧ z / r < 2 * 2 ^ (e - s)) ∧
    (z / r < 2 ^ e / 2 ^ s → s + 1 ≤ e ∧ 2 ^ (e - s - 1) = (2 ^ e / 2 ^ s) / 2 ∧
      2 ^ (e - s - 1) ≤ z / r ∧ z / r < 2 * 2 ^ (e - s - 1)) := by
  have hrz : r ≤ z := by
    by_contra hlt
    exact hz' (Nat.div_eq_of_lt (by omega))
  have hzu' : z < 2 ^ (e + 1) := by simpa [pow_succ'] using hzu
  have hse_lt : 2 ^ s < 2 ^ (e + 1) := lt_of_lt_of_le hlo (hrz.trans (le_of_lt hzu'))
  have hse : s ≤ e := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hse_lt
    omega
  have hp1_eq : 2 ^ e / 2 ^ s = 2 ^ (e - s) := by
    conv_lhs => rw [show 2 ^ e = 2 ^ (e - s) * 2 ^ s by rw [← pow_add, Nat.sub_add_cancel hse]]
    exact Nat.mul_div_cancel _ (pow_pos (by decide : 0 < 2) s)
  have hupper : z / r < 2 * 2 ^ (e - s) := by
    apply (Nat.div_lt_iff_lt_mul hr.pos).mpr
    have heq : 2 ^ (e + 1) = 2 * 2 ^ (e - s) * 2 ^ s := by
      rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hse, ← pow_succ']
    calc
      z < 2 ^ (e + 1) := hzu'
      _ = 2 * 2 ^ (e - s) * 2 ^ s := heq
      _ ≤ 2 * 2 ^ (e - s) * r := Nat.mul_le_mul_left _ (le_of_lt hlo)
  refine ⟨hse, fun _ => ⟨hp1_eq.symm, hupper⟩, ?_⟩
  intro hlt_p1
  rw [hp1_eq] at hlt_p1
  have hse1 : s + 1 ≤ e := by
    by_contra hns
    have heqs : e = s := by omega
    subst heqs
    simp at hlt_p1
    omega
  have hhalf : 2 ^ (e - s) / 2 = 2 ^ (e - s - 1) := by
    conv_lhs => rw [show e - s = (e - s - 1) + 1 by omega, pow_succ]
    exact Nat.mul_div_cancel _ (by decide)
  have h2half : 2 * 2 ^ (e - s - 1) = 2 ^ (e - s) := by
    rw [← pow_succ']; congr 1; omega
  have hrem : z < r * (z / r + 1) := by
    have hdm : z = r * (z / r) + z % r := by have := Nat.div_add_mod z r; omega
    have hml : z % r < r := Nat.mod_lt z hr.pos
    rw [Nat.mul_succ]; omega
  have hlow : 2 ^ (e - s - 1) ≤ z / r := by
    have hmul : 2 ^ (s + 1) * 2 ^ (e - s - 1) < 2 ^ (s + 1) * (z / r + 1) := by
      calc
        2 ^ (s + 1) * 2 ^ (e - s - 1) = 2 ^ e := by rw [← pow_add]; congr 1; omega
        _ ≤ z := hzl
        _ < r * (z / r + 1) := hrem
        _ ≤ 2 ^ (s + 1) * (z / r + 1) := Nat.mul_le_mul_right _ (le_of_lt hhi)
    have := Nat.lt_of_mul_lt_mul_left hmul
    omega
  exact ⟨hse1, by rw [hp1_eq, hhalf], hlow, by rwa [h2half]⟩

private def sum2r (r p2s s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f + 1, z, e, p2 =>
    if z == 0 then 0
    else
      let z' := z / r
      if z' == 0 then e + 1
      else
        let p1 := p2 / p2s
        if Nat.ble p1 z' then e + 1 + sum2r r p2s s f z' (e - s) p1
        else e + 1 + sum2r r p2s s f z' (e - s - 1) (p1 / 2)

private theorem sum2r_eq {r s : ℕ} (hr : r.Prime) (hlo : 2 ^ s < r)
    (hhi : r < 2 ^ (s + 1)) (hs : 1 ≤ s) :
    ∀ f z e p2, p2 = 2 ^ e → p2 ≤ z → z < 2 * p2 → e < f →
      sum2r r (2 ^ s) s f z e p2 = (row {2, r} z).card := by
  have hr2 : r ≠ 2 := by
    have : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    omega
  intro f
  induction f with
  | zero => intro _ e _ _ _ _ hf; omega
  | succ f ih =>
    intro z e p2 hp2 hzl hzu hf
    subst hp2
    have hz : z ≠ 0 := by have := pow_pos (by decide : 0 < 2) e; omega
    have hrow_eq : (row {2, r} z).card = e + 1 + (row {2, r} (z / r)).card := by
      have hri := row_insert (p := r) (n := z) (s := {2}) hr (by simp [hr2])
      have hset : insert r ({2} : Finset ℕ) = {2, r} := Finset.pair_comm r 2
      rw [hset] at hri
      rw [hri, card_row_singleton Nat.prime_two e z hzl (by simpa [pow_succ'] using hzu)]
    unfold sum2r
    rw [beq_false_of_ne hz, if_neg Bool.false_ne_true]
    by_cases hzd : z / r = 0
    · simp only [hzd, beq_self_eq_true, ↓reduceIte]
      rw [hrow_eq, hzd, row_zero, Finset.card_empty]
    · dsimp only
      rw [beq_false_of_ne hzd, if_neg Bool.false_ne_true]
      have hrange := div_pow_range hr hlo hhi hs hzl hzu hzd
      by_cases hge : 2 ^ e / 2 ^ s ≤ z / r
      · rw [Nat.ble_eq.mpr hge, if_pos rfl]
        obtain ⟨hp1, hu1⟩ := hrange.2.1 hge
        have hrec := ih (z / r) (e - s) (2 ^ e / 2 ^ s) hp1.symm hge (by rwa [← hp1]) (by omega)
        omega
      · have hbf : Nat.ble (2 ^ e / 2 ^ s) (z / r) = false :=
          Bool.eq_false_iff.mpr fun ht => hge (Nat.ble_eq.mp ht)
        rw [hbf, if_neg Bool.false_ne_true]
        obtain ⟨_, hp1, hl1, hu1⟩ := hrange.2.2 (by omega)
        have hrec := ih (z / r) (e - s - 1) ((2 ^ e / 2 ^ s) / 2) hp1.symm
          (by rwa [← hp1]) (by rwa [← hp1]) (by omega)
        omega

private def sum23r (r p2s s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f + 1, z, e, p2 =>
    if z == 0 then 0
    else
      let c23 := sum2r 3 2 1 (e + 1) z e p2
      let z' := z / r
      if z' == 0 then c23
      else
        let p1 := p2 / p2s
        if Nat.ble p1 z' then c23 + sum23r r p2s s f z' (e - s) p1
        else c23 + sum23r r p2s s f z' (e - s - 1) (p1 / 2)

private theorem sum23r_eq {r s : ℕ} (hr : r.Prime) (hlo : 2 ^ s < r)
    (hhi : r < 2 ^ (s + 1)) (hs : 2 ≤ s) :
    ∀ f z e p2, p2 = 2 ^ e → p2 ≤ z → z < 2 * p2 → e < f →
      sum23r r (2 ^ s) s f z e p2 = (row {2, 3, r} z).card := by
  have hr4 : 4 < r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
      _ < r := hlo
  have hfresh : r ∉ ({2, 3} : Finset ℕ) := by simp; omega
  have hset : insert r ({2, 3} : Finset ℕ) = {2, 3, r} := by
    ext x; simp [or_comm, or_left_comm, or_assoc]
  intro f
  induction f with
  | zero => intro _ e _ _ _ _ hf; omega
  | succ f ih =>
    intro z e p2 hp2 hzl hzu hf
    subst hp2
    have hz : z ≠ 0 := by have := pow_pos (by decide : 0 < 2) e; omega
    have hc23 : sum2r 3 2 1 (e + 1) z e (2 ^ e) = (row {2, 3} z).card :=
      sum2r_eq Nat.prime_three (by decide : 2 ^ 1 < 3) (by decide : 3 < 2 ^ 2)
        (by decide) (e + 1) z e (2 ^ e) rfl hzl hzu (by omega)
    have hrow_eq : (row {2, 3, r} z).card = (row {2, 3} z).card + (row {2, 3, r} (z / r)).card := by
      have hri := row_insert (p := r) (n := z) (s := {2, 3}) hr hfresh
      rwa [hset] at hri
    unfold sum23r
    rw [beq_false_of_ne hz, if_neg Bool.false_ne_true]
    dsimp only
    rw [hc23]
    by_cases hzd : z / r = 0
    · simp only [hzd, beq_self_eq_true, ↓reduceIte]
      rw [hrow_eq, hzd, row_zero, Finset.card_empty, Nat.add_zero]
    · rw [beq_false_of_ne hzd, if_neg Bool.false_ne_true]
      have hrange := div_pow_range hr hlo hhi (by omega) hzl hzu hzd
      by_cases hge : 2 ^ e / 2 ^ s ≤ z / r
      · rw [Nat.ble_eq.mpr hge, if_pos rfl]
        obtain ⟨hp1, hu1⟩ := hrange.2.1 hge
        have hrec := ih (z / r) (e - s) (2 ^ e / 2 ^ s) hp1.symm hge (by rwa [← hp1]) (by omega)
        omega
      · have hbf : Nat.ble (2 ^ e / 2 ^ s) (z / r) = false :=
          Bool.eq_false_iff.mpr fun ht => hge (Nat.ble_eq.mp ht)
        rw [hbf, if_neg Bool.false_ne_true]
        obtain ⟨_, hp1, hl1, hu1⟩ := hrange.2.2 (by omega)
        have hrec := ih (z / r) (e - s - 1) ((2 ^ e / 2 ^ s) / 2) hp1.symm
          (by rwa [← hp1]) (by rwa [← hp1]) (by omega)
        omega

private def checkWitT (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (r, s, n, a, b, c, e) := w
  ((r == 5 && s == 2) || (r == 7 && s == 2) || (r == 11 && s == 3) || (r == 13 && s == 3)) &&
  Nat.blt 0 a && Nat.blt 0 b && Nat.blt 0 c &&
  Nat.ble (2 ^ e) (2 ^ a * 3 ^ b * r ^ c) &&
  Nat.blt (2 ^ a * 3 ^ b * r ^ c) (2 * 2 ^ e) &&
  (sum23r r (2 ^ s) s (e + 1) (2 ^ a * 3 ^ b * r ^ c) e (2 ^ e) == n)

private theorem checkWitT_sound {w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (h : checkWitT w = true) :
    w.1 ∈ ([5, 7, 11, 13] : List ℕ) ∧ ¬ smoothObstruct' {2, 3, w.1} w.2.2.1 := by
  rcases w with ⟨r, s, n, a, b, c, e⟩
  dsimp only [checkWitT] at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hrok, ha⟩, hb⟩, hc⟩, hlo_t⟩, hhi_t⟩, hsum⟩
  have hparams : r ∈ ([5, 7, 11, 13] : List ℕ) ∧ r.Prime ∧ 2 ≤ s ∧ 2 ^ s < r ∧ r < 2 ^ (s + 1) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrok
    rcases hrok with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨hmem, hrp, hs2, hlo_r, hhi_r⟩ := hparams
  refine ⟨hmem, fun hobs => ?_⟩
  have hsum_eq : (row {2, 3, r} (2 ^ a * 3 ^ b * r ^ c)).card = n := by
    rw [← sum23r_eq hrp hlo_r hhi_r hs2 (e + 1) (2 ^ a * 3 ^ b * r ^ c) e (2 ^ e)
      rfl hlo_t hhi_t (by omega)]
    exact hsum
  have ht_pos : 0 < 2 ^ a * 3 ^ b * r ^ c :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos hrp.pos _)
  have ht_sub : (2 ^ a * 3 ^ b * r ^ c).primeFactors ⊆ {2, 3, r} := by
    intro q hq
    have qp : q.Prime := (Nat.mem_primeFactors.mp hq).1
    have qd : q ∣ 2 ^ a * 3 ^ b * r ^ c := (Nat.mem_primeFactors.mp hq).2.1
    rcases qp.dvd_mul.mp qd with h12 | h3
    · rcases qp.dvd_mul.mp h12 with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h1); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp (qp.dvd_of_dvd_pow h2); simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq qp hrp).mp (qp.dvd_of_dvd_pow h3); simp [this]
  obtain ⟨d, hd, hndvd⟩ := hobs (2 ^ a * 3 ^ b * r ^ c) ht_pos ht_sub hsum_eq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with hd2 | hd3 | hdr
  · rw [hd2] at hndvd
    exact hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _)
  · rw [hd3] at hndvd
    exact hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) _)
  · rw [hdr] at hndvd
    exact hndvd (dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) _)

/-! Section C: Two-pointer stream of pure-power ranks for a prime pair {p, q} -/

private structure St where
  cntP : ℕ
  cntQ : ℕ
  np : ℕ
  nq : ℕ
  pp : ℕ
  pq : ℕ
  last : ℕ

private def initSt (p q : ℕ) : St := ⟨1, 1, 1, 1, p, q, 1⟩

private def St.step (p q : ℕ) (s : St) : St :=
  if Nat.blt s.pp s.pq then
    ⟨s.cntP + s.nq, s.cntQ, s.np + 1, s.nq, s.pp * p, s.pq, s.cntP + s.nq⟩
  else
    ⟨s.cntP, s.cntQ + s.np, s.np, s.nq + 1, s.pp, s.pq * q, s.cntQ + s.np⟩

private def St.inv (p q : ℕ) (s : St) : Prop :=
  1 ≤ s.np ∧ 1 ≤ s.nq ∧
  s.pp = p ^ s.np ∧ s.pq = q ^ s.nq ∧
  (∀ i < s.np, p ^ i < s.pq) ∧
  (∀ j < s.nq, q ^ j < s.pp) ∧
  s.cntP = (row {p, q} (p ^ (s.np - 1))).card ∧
  s.cntQ = (row {p, q} (q ^ (s.nq - 1))).card ∧
  (∀ i < s.np, (row {p, q} (p ^ i)).card ≤ s.last) ∧
  (∀ j < s.nq, (row {p, q} (q ^ j)).card ≤ s.last) ∧
  (s.last = s.cntP ∨ s.last = s.cntQ)

private theorem prime_pow_ne_prime_pow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) : p ^ a ≠ q ^ b := by
  intro heq
  have hd : p ∣ q ^ b := heq ▸ dvd_pow_self p (by omega)
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

private theorem initSt_inv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : (initSt p q).inv p q := by
  have h1 : (row {p, q} 1).card = 1 := by rw [row_one, Finset.card_singleton]
  refine ⟨le_rfl, le_rfl, by simp [initSt], by simp [initSt], ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩
  · intro i hi; have : i = 0 := by dsimp [initSt] at hi; omega
    subst this; simpa [initSt] using hq.one_lt
  · intro j hj; have : j = 0 := by dsimp [initSt] at hj; omega
    subst this; simpa [initSt] using hp.one_lt
  · simp [initSt, h1]
  · simp [initSt, h1]
  · intro i hi; have : i = 0 := by dsimp [initSt] at hi; omega
    subst this; simp [initSt, h1]
  · intro j hj; have : j = 0 := by dsimp [initSt] at hj; omega
    subst this; simp [initSt, h1]

private theorem step_cnt_p {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {s : St} (hnp : 1 ≤ s.np) (hnq : 1 ≤ s.nq)
    (hpp : s.pp = p ^ s.np) (hpq_e : s.pq = q ^ s.nq)
    (hltq : ∀ j < s.nq, q ^ j < s.pp) (hcp : s.cntP = (row {p, q} (p ^ (s.np - 1))).card)
    (hlt : s.pp < s.pq) :
    s.cntP + s.nq = (row {p, q} (p ^ s.np)).card := by
  rw [hcp]
  have hprev : ∀ j < s.nq, q ^ j < p ^ s.np := by
    intro j hj; rw [← hpp]; exact hltq j hj
  have hnext : p ^ s.np < q ^ s.nq := by
    rw [← hpp, ← hpq_e]; exact hlt
  exact (row_pair_pow_step hp hq hpq hnp hnq hprev hnext).symm

private theorem step_cnt_q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {s : St} (hnp : 1 ≤ s.np) (hnq : 1 ≤ s.nq)
    (hpp : s.pp = p ^ s.np) (hpq_e : s.pq = q ^ s.nq)
    (hltp : ∀ i < s.np, p ^ i < s.pq) (hcq : s.cntQ = (row {p, q} (q ^ (s.nq - 1))).card)
    (hgt : s.pq < s.pp) :
    s.cntQ + s.np = (row {p, q} (q ^ s.nq)).card := by
  rw [hcq, Finset.pair_comm p q]
  have hprev : ∀ i < s.np, p ^ i < q ^ s.nq := by
    intro i hi; rw [← hpq_e]; exact hltp i hi
  have hnext : q ^ s.nq < p ^ s.np := by
    rw [← hpp, ← hpq_e]; exact hgt
  exact (row_pair_pow_step hq hp hpq.symm hnq hnp hprev hnext).symm

private theorem st_step_inv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {s : St} (h : St.inv p q s) : St.inv p q (St.step p q s) := by
  obtain ⟨hnp, hnq, hpp, hpq_e, hltp, hltq, hcp, hcq, _, _, _⟩ := h
  unfold St.step
  by_cases hlt : s.pp < s.pq
  · rw [Nat.blt_eq.mpr hlt, if_pos rfl]
    have hcnt : s.cntP + s.nq = (row {p, q} (p ^ s.np)).card :=
      step_cnt_p hp hq hpq hnp hnq hpp hpq_e hltq hcp hlt
    dsimp only [St.inv]
    refine ⟨by omega, hnq, by rw [hpp, pow_succ], hpq_e, ?_, ?_, ?_, hcq, ?_, ?_, Or.inl rfl⟩
    · intro i hi
      by_cases hi' : i < s.np
      · exact hltp i hi'
      · have hi_eq : i = s.np := by omega
        rw [hi_eq, ← hpp]; exact hlt
    · intro j hj
      calc q ^ j < s.pp := hltq j hj
        _ = p ^ s.np := hpp
        _ < p ^ (s.np + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
        _ = s.pp * p := by rw [pow_succ, hpp]
    · rw [Nat.add_sub_cancel]; exact hcnt
    · intro i hi
      rw [hcnt]
      exact Finset.card_le_card (row_mono (Nat.pow_le_pow_right hp.pos (by omega)))
    · intro j hj
      rw [hcnt]
      have hqj : q ^ j < p ^ s.np := by rw [← hpp]; exact hltq j hj
      exact Finset.card_le_card (row_mono (le_of_lt hqj))
  · have hbf : Nat.blt s.pp s.pq = false :=
      Bool.eq_false_iff.mpr fun ht => hlt (Nat.blt_eq.mp ht)
    rw [hbf, if_neg Bool.false_ne_true]
    have hne : s.pp ≠ s.pq := by
      rw [hpp, hpq_e]; exact prime_pow_ne_prime_pow hp hq hpq hnp
    have hgt : s.pq < s.pp := by omega
    have hcnt : s.cntQ + s.np = (row {p, q} (q ^ s.nq)).card :=
      step_cnt_q hp hq hpq hnp hnq hpp hpq_e hltp hcq hgt
    dsimp only [St.inv]
    refine ⟨hnp, by omega, hpp, by rw [hpq_e, pow_succ], ?_, ?_, hcp, ?_, ?_, ?_, Or.inr rfl⟩
    · intro i hi
      calc p ^ i < s.pq := hltp i hi
        _ = q ^ s.nq := hpq_e
        _ < q ^ (s.nq + 1) := Nat.pow_lt_pow_right hq.one_lt (by omega)
        _ = s.pq * q := by rw [pow_succ, hpq_e]
    · intro j hj
      by_cases hj' : j < s.nq
      · exact hltq j hj'
      · have hj_eq : j = s.nq := by omega
        rw [hj_eq, ← hpq_e]; exact hgt
    · rw [Nat.add_sub_cancel]; exact hcnt
    · intro i hi
      rw [hcnt]
      have hpi : p ^ i < q ^ s.nq := by rw [← hpq_e]; exact hltp i hi
      exact Finset.card_le_card (row_mono (le_of_lt hpi))
    · intro j hj
      rw [hcnt]
      exact Finset.card_le_card (row_mono (Nat.pow_le_pow_right hq.pos (by omega)))

private theorem st_step_le {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {s : St} (hinv : St.inv p q s)
    (hmem : ∃ e : ℕ, (row {p, q} (p ^ e)).card = n ∨ (row {p, q} (q ^ e)).card = n)
    (hlt : s.last < n) : (St.step p q s).last ≤ n := by
  obtain ⟨hnp, hnq, hpp, hpq_e, hltp, hltq, hcp, hcq, hlp, hlq, _⟩ := hinv
  unfold St.step
  obtain ⟨e, he | he⟩ := hmem
  · have hle_e : s.np ≤ e := by
      by_contra hlt_e
      have := hlp e (by omega); omega
    by_cases hcmp : s.pp < s.pq
    · rw [Nat.blt_eq.mpr hcmp, if_pos rfl]
      dsimp only
      rw [step_cnt_p hp hq hpq hnp hnq hpp hpq_e hltq hcp hcmp, ← he]
      exact Finset.card_le_card (row_mono (Nat.pow_le_pow_right hp.pos hle_e))
    · have hbf : Nat.blt s.pp s.pq = false :=
        Bool.eq_false_iff.mpr fun ht => hcmp (Nat.blt_eq.mp ht)
      rw [hbf, if_neg Bool.false_ne_true]
      have hne : s.pp ≠ s.pq := by
        rw [hpp, hpq_e]; exact prime_pow_ne_prime_pow hp hq hpq hnp
      have hgt : s.pq < s.pp := by omega
      dsimp only
      rw [step_cnt_q hp hq hpq hnp hnq hpp hpq_e hltp hcq hgt, ← he]
      have hqp : q ^ s.nq < p ^ s.np := by rw [← hpp, ← hpq_e]; exact hgt
      exact Finset.card_le_card (row_mono ((le_of_lt hqp).trans (Nat.pow_le_pow_right hp.pos hle_e)))
  · have hle_e : s.nq ≤ e := by
      by_contra hlt_e
      have := hlq e (by omega); omega
    by_cases hcmp : s.pp < s.pq
    · rw [Nat.blt_eq.mpr hcmp, if_pos rfl]
      dsimp only
      rw [step_cnt_p hp hq hpq hnp hnq hpp hpq_e hltq hcp hcmp, ← he]
      have hpq_lt : p ^ s.np < q ^ s.nq := by rw [← hpp, ← hpq_e]; exact hcmp
      exact Finset.card_le_card (row_mono ((le_of_lt hpq_lt).trans (Nat.pow_le_pow_right hq.pos hle_e)))
    · have hbf : Nat.blt s.pp s.pq = false :=
        Bool.eq_false_iff.mpr fun ht => hcmp (Nat.blt_eq.mp ht)
      rw [hbf, if_neg Bool.false_ne_true]
      have hne : s.pp ≠ s.pq := by
        rw [hpp, hpq_e]; exact prime_pow_ne_prime_pow hp hq hpq hnp
      have hgt : s.pq < s.pp := by omega
      dsimp only
      rw [step_cnt_q hp hq hpq hnp hnq hpp hpq_e hltp hcq hgt, ← he]
      exact Finset.card_le_card (row_mono (Nat.pow_le_pow_right hq.pos hle_e))

/-! Section D: Certified exclusion of k outside {{2, 3}, {2, 5}} up to 2 ^ 472 -/

private def isAllowed4 (x : ℕ) : Bool :=
  (x == 2932) || (x == 2986) || (x == 11543) || (x == 19989)

private def checkPairSubChunk (lo hi : ℕ) : ℕ → St → St → Option (St × St)
  | 0, a, b => some (a, b)
  | f + 1, a, b =>
    if Nat.blt hi a.last || Nat.blt hi b.last then some (a, b)
    else if Nat.blt a.last b.last then checkPairSubChunk lo hi f (St.step 2 3 a) b
    else if Nat.blt b.last a.last then checkPairSubChunk lo hi f a (St.step 2 5 b)
    else if !Nat.blt lo a.last || isAllowed4 a.last then
      checkPairSubChunk lo hi f (St.step 2 3 a) (St.step 2 5 b)
    else none

private def checkPairSubChunks (lo hi sz : ℕ) : ℕ → St → St → Bool
  | 0, a, b => Nat.blt hi a.last || Nat.blt hi b.last
  | c + 1, a, b =>
    match checkPairSubChunk lo hi sz a b with
    | none => false
    | some (a', b') =>
      if Nat.blt hi a'.last || Nat.blt hi b'.last then true
      else checkPairSubChunks lo hi sz c a' b'

private theorem checkPairSubChunk_sound {lo hi n : ℕ}
    (h23 : ∃ e : ℕ, (row {2, 3} (2 ^ e)).card = n ∨ (row {2, 3} (3 ^ e)).card = n)
    (h25 : ∃ e : ℕ, (row {2, 5} (2 ^ e)).card = n ∨ (row {2, 5} (5 ^ e)).card = n)
    (hlo : lo < n) (hhi : n ≤ hi) :
    ∀ sz a b a' b',
      St.inv 2 3 a → St.inv 2 5 b → a.last ≤ n → b.last ≤ n →
      checkPairSubChunk lo hi sz a b = some (a', b') →
      isAllowed4 n = true ∨ (St.inv 2 3 a' ∧ St.inv 2 5 b' ∧ a'.last ≤ n ∧ b'.last ≤ n) := by
  have hp5 : Nat.Prime 5 := by decide
  intro sz
  induction sz with
  | zero =>
    intro a b a' b' ha hb hal hbl heq
    simp only [checkPairSubChunk, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact Or.inr ⟨ha, hb, hal, hbl⟩
  | succ sz ih =>
    intro a b a' b' ha hb hal hbl heq
    unfold checkPairSubChunk at heq
    have hna : Nat.blt hi a.last = false := Bool.eq_false_iff.mpr fun ht => by
      have := Nat.blt_eq.mp ht; omega
    have hnb : Nat.blt hi b.last = false := Bool.eq_false_iff.mpr fun ht => by
      have := Nat.blt_eq.mp ht; omega
    simp only [hna, hnb, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at heq
    by_cases hab : a.last < b.last
    · rw [Nat.blt_eq.mpr hab, if_pos rfl] at heq
      exact ih (St.step 2 3 a) b a' b'
        (st_step_inv Nat.prime_two Nat.prime_three (by decide) ha) hb
        (st_step_le Nat.prime_two Nat.prime_three (by decide) ha h23 (by omega)) hbl heq
    · have habf : Nat.blt a.last b.last = false :=
        Bool.eq_false_iff.mpr fun ht => hab (Nat.blt_eq.mp ht)
      rw [habf, if_neg Bool.false_ne_true] at heq
      by_cases hba : b.last < a.last
      · rw [Nat.blt_eq.mpr hba, if_pos rfl] at heq
        exact ih a (St.step 2 5 b) a' b' ha
          (st_step_inv Nat.prime_two hp5 (by decide) hb)
          hal (st_step_le Nat.prime_two hp5 (by decide) hb h25 (by omega)) heq
      · have hbaf : Nat.blt b.last a.last = false :=
          Bool.eq_false_iff.mpr fun ht => hba (Nat.blt_eq.mp ht)
        rw [hbaf, if_neg Bool.false_ne_true] at heq
        by_cases hok : (!Nat.blt lo a.last || isAllowed4 a.last) = true
        · rw [hok, if_pos rfl] at heq
          by_cases hhit : a.last = n
          · left
            rw [hhit, Nat.blt_eq.mpr hlo] at hok
            simpa only [Bool.not_true, Bool.false_or] using hok
          · exact ih (St.step 2 3 a) (St.step 2 5 b) a' b'
              (st_step_inv Nat.prime_two Nat.prime_three (by decide) ha)
              (st_step_inv Nat.prime_two hp5 (by decide) hb)
              (st_step_le Nat.prime_two Nat.prime_three (by decide) ha h23 (by omega))
              (st_step_le Nat.prime_two hp5 (by decide) hb h25 (by omega)) heq
        · have hokf : (!Nat.blt lo a.last || isAllowed4 a.last) = false :=
            Bool.eq_false_iff.mpr hok
          rw [hokf, if_neg Bool.false_ne_true] at heq
          cases heq

private theorem checkPairSubChunks_sound {lo hi sz n : ℕ}
    (h23 : ∃ e : ℕ, (row {2, 3} (2 ^ e)).card = n ∨ (row {2, 3} (3 ^ e)).card = n)
    (h25 : ∃ e : ℕ, (row {2, 5} (2 ^ e)).card = n ∨ (row {2, 5} (5 ^ e)).card = n)
    (hlo : lo < n) (hhi : n ≤ hi) :
    ∀ c a b,
      St.inv 2 3 a → St.inv 2 5 b → a.last ≤ n → b.last ≤ n →
      checkPairSubChunks lo hi sz c a b = true → isAllowed4 n = true
  | 0, a, b, _, _, hal, hbl, h => by
    simp only [checkPairSubChunks, Bool.or_eq_true, Nat.blt_eq] at h; omega
  | c + 1, a, b, ha, hb, hal, hbl, h => by
    unfold checkPairSubChunks at h
    rcases hres : checkPairSubChunk lo hi sz a b with _ | ⟨a', b'⟩
    · simp [hres] at h
    simp only [hres] at h
    rcases checkPairSubChunk_sound h23 h25 hlo hhi sz a b a' b' ha hb hal hbl hres with hm | hi'
    · exact hm
    · obtain ⟨ha', hb', hal', hbl'⟩ := hi'
      have hna : Nat.blt hi a'.last = false := Bool.eq_false_iff.mpr fun ht => by
        have := Nat.blt_eq.mp ht; omega
      have hnb : Nat.blt hi b'.last = false := Bool.eq_false_iff.mpr fun ht => by
        have := Nat.blt_eq.mp ht; omega
      simp only [hna, hnb, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
      exact checkPairSubChunks_sound h23 h25 hlo hhi c a' b' ha' hb' hal' hbl' h

private theorem pairSub_ok :
    checkPairSubChunks 1519 70665 100 17 (initSt 2 3) (initSt 2 5) = true := by
  decide +kernel

private theorem wit4_0 : checkWitT (5, 2, 2932, 26, 3, 3, 37) = true := by decide +kernel
private theorem wit4_1 : checkWitT (7, 2, 2986, 5, 17, 3, 40) = true := by decide +kernel
private theorem wit4_2 : checkWitT (7, 2, 11543, 4, 26, 7, 64) = true := by decide +kernel
private theorem wit4_3 : checkWitT (7, 2, 19989, 60, 1, 6, 78) = true := by decide +kernel

private theorem row23_472_ok :
    sum2r 3 2 1 473 (2 ^ 472) 472 (2 ^ 472) = 70666 := by decide +kernel

private theorem row23_472_eq : (row {2, 3} (2 ^ 472)).card = 70666 := by
  have hp : 0 < 2 ^ 472 := pow_pos (by decide) 472
  rw [← sum2r_eq Nat.prime_three (by decide : 2 ^ 1 < 3) (by decide : 3 < 2 ^ 2)
    (by decide) 473 (2 ^ 472) 472 (2 ^ 472) rfl le_rfl (by omega) (by decide)]
  exact row23_472_ok

private theorem card_two_ne_23_25_bounds {n k : ℕ} (hek : elig' n k)
    (hc : k.primeFactors.card = 2) (hne23 : k.primeFactors ≠ {2, 3})
    (hne25 : k.primeFactors ≠ {2, 5}) : 70665 < n ∧ 2 ^ 472 < k := by
  obtain ⟨hn, _, _, _, hr, _, _, _, _, hobs⟩ := hek
  obtain ⟨p, q, hp, hq, hpq, hpf⟩ := prime_pair_ordered hc
  have hbounds : 2 ≤ p ∧ 5 ≤ q ∧ 3 < q ∧ (2 < p ∨ 5 < q) := by
    have hp2 : 2 ≤ p := hp.two_le
    by_cases hp_eq2 : p = 2
    · subst hp_eq2
      have hq3 : q ≠ 3 := fun h => hne23 (by rw [hpf, h])
      have hq5 : q ≠ 5 := fun h => hne25 (by rw [hpf, h])
      have hq4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
      have hq6 : q ≠ 6 := fun h => absurd (h ▸ hq) (by decide)
      exact ⟨le_rfl, by omega, by omega, Or.inr (by omega)⟩
    · have hp3 : 3 ≤ p := by omega
      have hq4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
      exact ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
  obtain ⟨hp2, hq5, hq3, hdrop25⟩ := hbounds
  have hobs23 : smoothObstruct' {2, 3} n :=
    smoothObstruct_of_pair_dom hobs (ne_of_lt hpq) hpf {2, 3}
      (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl <;> decide)
      2 3 (by simp) (by simp) (by decide) hp2 (by omega) (Or.inr hq3)
  have hobs25 : smoothObstruct' {2, 5} n :=
    smoothObstruct_of_pair_dom hobs (ne_of_lt hpq) hpf {2, 5}
      (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl <;> decide)
      2 5 (by simp) (by simp) (by decide) hp2 hq5 hdrop25
  have hobs235 : smoothObstruct' {2, 3, 5} n :=
    smoothObstruct_of_pair_dom hobs (ne_of_lt hpq) hpf {2, 3, 5}
      (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl <;> decide)
      2 3 (by simp) (by simp) (by decide) hp2 (by omega) (Or.inr hq3)
  have hobs237 : smoothObstruct' {2, 3, 7} n :=
    smoothObstruct_of_pair_dom hobs (ne_of_lt hpq) hpf {2, 3, 7}
      (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl <;> decide)
      2 3 (by simp) (by simp) (by decide) hp2 (by omega) (Or.inr hq3)
  have hrank23 : n ≤ (row {2, 3} k).card := by
    rw [← hr]
    change (row k.primeFactors k).card ≤ (row {2, 3} k).card
    rw [hpf]
    exact row_pair_le hp hq (ne_of_lt hpq) Nat.prime_two Nat.prime_three (by decide) hp2 (by omega)
  have hrank25 : n ≤ (row {2, 5} k).card := by
    rw [← hr]
    change (row k.primeFactors k).card ≤ (row {2, 5} k).card
    rw [hpf]
    exact row_pair_le hp hq (ne_of_lt hpq) Nat.prime_two (by decide) (by decide) hp2 hq5
  have hn_gt : 70665 < n := by
    by_contra! hn_le
    have hp5 : Nat.Prime 5 := by decide
    have h23 := smooth_obstruct_pair_mem Nat.prime_two Nat.prime_three (by omega) hrank23 hobs23
    have h25 := smooth_obstruct_pair_mem Nat.prime_two hp5 (by omega) hrank25 hobs25
    have hok := checkPairSubChunks_sound h23 h25 hn hn_le 17
      (initSt 2 3) (initSt 2 5) (initSt_inv Nat.prime_two Nat.prime_three)
      (initSt_inv Nat.prime_two hp5) (by dsimp [initSt]; omega) (by dsimp [initSt]; omega) pairSub_ok
    simp only [isAllowed4, Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with ((rfl | rfl) | rfl) | rfl
    · exact (checkWitT_sound wit4_0).2 hobs235
    · exact (checkWitT_sound wit4_1).2 hobs237
    · exact (checkWitT_sound wit4_2).2 hobs237
    · exact (checkWitT_sound wit4_3).2 hobs237
  refine ⟨hn_gt, ?_⟩
  by_contra! hk_le
  have hk_ne : k ≠ 2 ^ 472 := by
    intro heq
    have hsub : k.primeFactors ⊆ {2} := by
      rw [heq]
      intro d hd
      have dp : d.Prime := (Nat.mem_primeFactors.mp hd).1
      have dd : d ∣ 2 ^ 472 := (Nat.mem_primeFactors.mp hd).2.1
      exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp
        (dp.dvd_of_dvd_pow dd))
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hk_lt : k < 2 ^ 472 := by omega
  have hss : row {2, 3} k ⊂ row {2, 3} (2 ^ 472) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨row_mono (by omega), fun he => ?_⟩
    have hmem : 2 ^ 472 ∈ row {2, 3} (2 ^ 472) := by
      refine in_row.mpr ⟨⟨pow_pos (by decide : 0 < 2) 472, le_rfl⟩, ?_⟩
      intro d hd
      have dp : d.Prime := (Nat.mem_primeFactors.mp hd).1
      have dd : d ∣ 2 ^ 472 := (Nat.mem_primeFactors.mp hd).2.1
      have := (Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp (dp.dvd_of_dvd_pow dd)
      simp [this]
    rw [← he, in_row] at hmem
    omega
  have hcard_lt : (row {2, 3} k).card < (row {2, 3} (2 ^ 472)).card := Finset.card_lt_card hss
  rw [row23_472_eq] at hcard_lt
  omega

/-! Section E: Certified exclusion of k.primeFactors = {2, 5} up to 2 ^ 145 -/

private def check23Match (lo hi : ℕ) : ℕ → St → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => false
  | f + 1, s, ws =>
    if Nat.blt hi s.last then true
    else if Nat.blt lo s.last then
      match ws with
      | [] => false
      | w :: ws' => (w.2.2.1 == s.last) && check23Match lo hi f (St.step 2 3 s) ws'
    else check23Match lo hi f (St.step 2 3 s) ws

private theorem check23Match_sound {lo hi n : ℕ}
    (h23 : ∃ e : ℕ, (row {2, 3} (2 ^ e)).card = n ∨ (row {2, 3} (3 ^ e)).card = n)
    (hobs_all : ∀ r ∈ ([5, 7, 11, 13] : List ℕ), smoothObstruct' {2, 3, r} n)
    (hlo : lo < n) (hhi : n ≤ hi) :
    ∀ f s ws,
      St.inv 2 3 s → s.last ≤ n → (∀ w ∈ ws, checkWitT w = true) →
      check23Match lo hi f s ws = true → False
  | 0, _, _, _, _, _, h => by simp [check23Match] at h
  | f + 1, s, ws, hs, hsl, hws, h => by
    unfold check23Match at h
    have hnhi : Nat.blt hi s.last = false := Bool.eq_false_iff.mpr fun ht => by
      have := Nat.blt_eq.mp ht; omega
    rw [hnhi, if_neg Bool.false_ne_true] at h
    by_cases hgt : lo < s.last
    · rw [Nat.blt_eq.mpr hgt, if_pos rfl] at h
      cases ws with
      | nil => cases h
      | cons w ws' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        by_cases hhit : s.last = n
        · have hw := checkWitT_sound (hws w (List.mem_cons.mpr (Or.inl rfl)))
          have hwn : w.2.2.1 = n := h.1.trans hhit
          rw [hwn] at hw
          exact hw.2 (hobs_all w.1 hw.1)
        · exact check23Match_sound h23 hobs_all hlo hhi f (St.step 2 3 s) ws'
            (st_step_inv Nat.prime_two Nat.prime_three (by decide) hs)
            (st_step_le Nat.prime_two Nat.prime_three (by decide) hs h23 (by omega))
            (fun u hu => hws u (List.mem_cons_of_mem _ hu)) h.2
    · have hngtf : Nat.blt lo s.last = false :=
        Bool.eq_false_iff.mpr fun ht => hgt (Nat.blt_eq.mp ht)
      rw [hngtf, if_neg Bool.false_ne_true] at h
      exact check23Match_sound h23 hobs_all hlo hhi f (St.step 2 3 s) ws
        (st_step_inv Nat.prime_two Nat.prime_three (by decide) hs)
        (st_step_le Nat.prime_two Nat.prime_three (by decide) hs h23 (by omega)) hws h

private def wits25_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (5,2,1522,12,1,7,29), (5,2,1559,4,15,1,30), (7,2,1592,6,13,2,32), (7,2,1604,10,7,4,32), (5,2,1649,2,2,11,30),
  (5,2,1664,8,10,3,30), (5,2,1695,10,3,7,31), (7,2,1737,2,2,10,33), (11,3,1742,4,9,5,35), (5,2,1789,5,8,6,31),
  (7,2,1812,9,5,6,33), (7,2,1837,16,6,3,33), (7,2,1885,14,11,1,34), (5,2,1889,22,5,1,32), (5,2,1934,17,1,6,32),
  (5,2,1967,21,3,3,32), (5,2,1984,4,5,9,32), (7,2,2034,2,5,9,35), (7,2,2047,11,10,3,35), (5,2,2085,3,6,9,33),
  (5,2,2128,14,8,3,33), (7,2,2137,13,2,7,35)
]

private def wits25_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (5,2,2189,2,7,9,33), (13,3,2211,1,8,7,39), (7,2,2242,8,2,9,36), (5,2,2295,7,13,3,34), (11,3,2296,7,16,2,39),
  (5,2,2349,13,5,6,34), (5,2,2382,10,7,6,35), (5,2,2404,21,6,2,35), (7,2,2459,8,1,10,37), (5,2,2470,15,10,2,35),
  (5,2,2515,24,3,3,35), (7,2,2559,31,1,2,38), (5,2,2572,21,8,1,36), (7,2,2629,12,15,1,38), (5,2,2650,10,2,10,36),
  (5,2,2687,24,5,2,36), (5,2,2742,10,14,2,36), (5,2,2746,6,18,1,36), (5,2,2805,27,2,3,37), (5,2,2836,8,17,1,37),
  (5,2,2865,1,1,15,37)
]

private def wits25_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (5,2,2925,10,16,1,37), (5,2,2932,26,3,3,37), (7,2,2986,5,17,3,40), (5,2,3029,9,14,3,38), (5,2,3048,2,17,4,38),
  (5,2,3110,14,14,1,38), (5,2,3128,7,17,2,38), (5,2,3173,3,5,12,38), (5,2,3228,5,20,1,39), (5,2,3237,15,2,9,39),
  (5,2,3301,1,11,9,39), (5,2,3330,12,10,5,39), (11,3,3366,10,9,6,45), (5,2,3431,29,1,4,39), (5,2,3434,25,5,3,39),
  (7,2,3497,20,9,3,42), (7,2,3539,6,2,12,42), (5,2,3564,12,15,2,40), (7,2,3631,3,13,7,43), (5,2,3646,19,2,8,40),
  (5,2,3699,23,4,5,40)
]

private def wits25_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (7,2,3754,9,6,9,43), (5,2,3768,9,13,5,41), (5,2,3837,4,9,10,41), (7,2,3864,18,13,2,44), (7,2,3907,5,16,5,44),
  (5,2,3975,27,8,1,42), (5,2,3978,6,11,8,42), (5,2,4049,22,4,6,42), (5,2,4088,23,2,7,42), (13,3,4121,23,5,5,49),
  (5,2,4193,9,14,5,42), (5,2,4203,1,22,3,42), (5,2,4266,10,15,4,43), (5,2,4319,18,13,2,43), (5,2,4340,26,8,2,43),
  (5,2,4414,4,3,15,43), (5,2,4437,35,4,1,43), (5,2,4489,26,1,7,43), (5,2,4556,37,3,1,44), (5,2,4565,27,2,6,44),
  (5,2,4641,11,2,13,44)
]

private theorem wits25_0_ok : wits25_0.all checkWitT = true := by decide +kernel
private theorem wits25_1_ok : wits25_1.all checkWitT = true := by decide +kernel
private theorem wits25_2_ok : wits25_2.all checkWitT = true := by decide +kernel
private theorem wits25_3_ok : wits25_3.all checkWitT = true := by decide +kernel

private def wits25 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  wits25_0 ++ wits25_1 ++ wits25_2 ++ wits25_3

private theorem wits25_all_ok : ∀ w ∈ wits25, checkWitT w = true := by
  apply List.all_eq_true.mp
  simp only [wits25, List.all_append, wits25_0_ok, wits25_1_ok, wits25_2_ok, wits25_3_ok,
    Bool.and_self]

private theorem match25_ok :
    check23Match 1519 4676 210 (initSt 2 3) wits25 = true := by decide +kernel

private theorem row25_145_ok :
    sum2r 5 4 2 146 (2 ^ 145) 145 (2 ^ 145) = 4633 := by decide +kernel

private theorem row25_145_eq : (row {2, 5} (2 ^ 145)).card = 4633 := by
  have hp : 0 < 2 ^ 145 := pow_pos (by decide) 145
  rw [← sum2r_eq (by decide : Nat.Prime 5) (by decide : 2 ^ 2 < 5) (by decide : 5 < 2 ^ 3)
    (by decide) 146 (2 ^ 145) 145 (2 ^ 145) rfl le_rfl (by omega) (by decide)]
  exact row25_145_ok

private theorem card_two_25_bounds {n k : ℕ} (hek : elig' n k)
    (hpf : k.primeFactors = {2, 5}) : 4676 < n ∧ 2 ^ 145 < k := by
  obtain ⟨hn, _, _, _, hr, _, _, _, _, hobs⟩ := hek
  have hp5 : Nat.Prime 5 := by decide
  have hobs23 : smoothObstruct' {2, 3} n :=
    smoothObstruct_of_pair_dom hobs (by decide : 2 ≠ 5) hpf {2, 3}
      (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl <;> decide)
      2 3 (by simp) (by simp) (by decide) le_rfl (by decide) (Or.inr (by decide))
  have hobs_all : ∀ r ∈ ([5, 7, 11, 13] : List ℕ), smoothObstruct' {2, 3, r} n := by
    intro r hr_mem
    have hrp : r.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
      rcases hr_mem with rfl | rfl | rfl | rfl <;> decide
    exact smoothObstruct_of_pair_dom hobs (by decide : 2 ≠ 5) hpf {2, 3, r}
      (by intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl
          · exact Nat.prime_two
          · exact Nat.prime_three
          · exact hrp)
      2 3 (by simp) (by simp) (by decide) le_rfl (by decide) (Or.inr (by decide))
  have hrank23 : n ≤ (row {2, 3} k).card := by
    rw [← hr]
    change (row k.primeFactors k).card ≤ (row {2, 3} k).card
    rw [hpf]
    exact row_pair_le Nat.prime_two hp5 (by decide) Nat.prime_two Nat.prime_three (by decide)
      le_rfl (by decide)
  have hn_gt : 4676 < n := by
    by_contra! hn_le
    have h23 := smooth_obstruct_pair_mem Nat.prime_two Nat.prime_three (by omega) hrank23 hobs23
    exact check23Match_sound h23 hobs_all hn hn_le 210 (initSt 2 3) wits25
      (initSt_inv Nat.prime_two Nat.prime_three) (by dsimp [initSt]; omega) wits25_all_ok match25_ok
  refine ⟨hn_gt, ?_⟩
  by_contra! hk_le
  have hrank25 : n ≤ (row {2, 5} (2 ^ 145)).card := by
    rw [← hr]
    change (row k.primeFactors k).card ≤ (row {2, 5} (2 ^ 145)).card
    rw [hpf]
    exact Finset.card_le_card (row_mono hk_le)
  rw [row25_145_eq] at hrank25
  omega

/-! Section F: Symmetric three-way split of OMA.R_oeis_a384004_R1_H2_R1.H1 by primeFactors -/

/-- Both eligible powerful numbers have primeFactors = {2, 3} (hence both > 2^68). -/
def H1 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors = {2, 3} → l.primeFactors = {2, 3} →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- One eligible powerful number has primeFactors = {2, 5} (now n > 4676 and k > 2^145), the other in {{2, 3}, {2, 5}}. -/
def H2 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors = {2, 5} → 4676 < n → 2 ^ 145 < k →
  (l.primeFactors = {2, 3} ∨ l.primeFactors = {2, 5}) →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

/-- One eligible powerful number has 2 prime factors outside {{2, 3}, {2, 5}} (now n > 70665 and k > 2^472), the other has 2 prime factors. -/
def H3 : Prop := ∀ n k m l, elig' n k → elig' m l → n ≠ m →
  k.primeFactors.card = 2 → k.primeFactors ≠ {2, 3} → k.primeFactors ≠ {2, 5} →
  70665 < n → 2 ^ 472 < k → l.primeFactors.card = 2 →
  (∃ t, 0 < t ∧ t < k ∧ A010846 t = n) ∨ (∃ t, 0 < t ∧ t < l ∧ A010846 t = m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a384004_R1_H2_R1.H1 := by
  intro h1 h2 h3 n k m l hek hel hne hkc hlc
  by_cases hk23 : k.primeFactors = {2, 3}
  · by_cases hl23 : l.primeFactors = {2, 3}
    · exact h1 n k m l hek hel hne hk23 hl23
    · by_cases hl25 : l.primeFactors = {2, 5}
      · obtain ⟨hmg, hlg⟩ := card_two_25_bounds hel hl25
        exact (h2 m l n k hel hek hne.symm hl25 hmg hlg (Or.inl hk23)).symm
      · obtain ⟨hmg, hlg⟩ := card_two_ne_23_25_bounds hel hlc hl23 hl25
        exact (h3 m l n k hel hek hne.symm hlc hl23 hl25 hmg hlg hkc).symm
  · by_cases hk25 : k.primeFactors = {2, 5}
    · obtain ⟨hng, hkg⟩ := card_two_25_bounds hek hk25
      by_cases hl23 : l.primeFactors = {2, 3}
      · exact h2 n k m l hek hel hne hk25 hng hkg (Or.inl hl23)
      · by_cases hl25 : l.primeFactors = {2, 5}
        · exact h2 n k m l hek hel hne hk25 hng hkg (Or.inr hl25)
        · obtain ⟨hmg, hlg⟩ := card_two_ne_23_25_bounds hel hlc hl23 hl25
          exact (h3 m l n k hel hek hne.symm hlc hl23 hl25 hmg hlg hkc).symm
    · obtain ⟨hng, hkg⟩ := card_two_ne_23_25_bounds hek hkc hk23 hk25
      exact h3 n k m l hek hel hne hkc hk23 hk25 hng hkg hlc

end OMA.R_oeis_a384004_R1_H2_R1_H1_R1
