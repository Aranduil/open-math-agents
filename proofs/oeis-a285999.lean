import OMAStatements.S_oeis_a285999
open Nat (even_iff findGreatest mem_divisors odd_iff)
open Real
open Finset

-- Problem: A285999, the total number of odd divisors of 1..n minus their total number of middle
-- divisors. Pol's Conjecture 1: a(n) is twice the total number of partitions of all positive
-- integers <= n into an even number of consecutive parts.
-- Upstream: statements/oeis-a285999.lean (declaration OMA.S_oeis_a285999.main)
--
-- Proof outline. It suffices that A001227(j) = 2 A131576(j) + A067742(j) for every j >= 1; then sum.
-- Write j = 2^e * m with m odd. A partition (s, k) of j has k * (2s + k - 1) = 2j, with exactly one
-- odd factor. Even k: (s, k) |-> 2s + k - 1 is a bijection onto the divisors d of m with 2j < d^2.
-- The odd divisors of j are the divisors of m, and d^2 = 2j is impossible, so the rest have
-- d^2 < 2j. Then d |-> m / d sends the first set into the second, and the rest of the second set
-- maps onto the middle divisors by d |-> 2^i d, where i <= e is the largest index with
-- (2^i d)^2 < 2j.

namespace OMA.P285999

open OMA.S_oeis_a285999

/-! ### Representations as sums of consecutive integers -/

lemma sum_formula (s j : ℕ) : (∑ i ∈ range j, (s + i)) * 2 + j = j * (2 * s + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

lemma sum_formula' (s j : ℕ) : (∑ i ∈ range j, (s + i)) * 2 = j * (2 * s + j - 1) := by
  have h := sum_formula s j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · obtain ⟨q, hq⟩ : ∃ q, 2 * s + j = q + 1 := ⟨2 * s + j - 1, by omega⟩
    rw [hq, Nat.add_sub_cancel]
    rw [hq, mul_add, mul_one] at h
    omega

/-- `(s, j)` represents `n` iff `s, j ≥ 1` and `j * (2 * s + j - 1) = 2 * n`. -/
lemma mem_reps {n s j : ℕ} :
    (s, j) ∈ reps n ↔ 1 ≤ s ∧ 1 ≤ j ∧ j * (2 * s + j - 1) = 2 * n := by
  unfold reps
  simp only [mem_filter, mem_product, mem_Icc]
  have hf := sum_formula' s j
  constructor
  · rintro ⟨⟨⟨hs, -⟩, hj, -⟩, hsum⟩
    refine ⟨hs, hj, ?_⟩
    rw [← hf, hsum, mul_comm]
  · rintro ⟨hs, hj, h⟩
    generalize hq : 2 * s + j - 1 = q at hf h
    have hq2 : 2 ≤ q := by omega
    have hqs : 2 * s ≤ q := by omega
    have h1 : q ≤ j * q := Nat.le_mul_of_pos_left q hj
    have h2 : j * 2 ≤ j * q := Nat.mul_le_mul_left j hq2
    refine ⟨⟨⟨hs, by omega⟩, hj, by omega⟩, by omega⟩

/-! ### Odd divisors -/

lemma odd_dvd_of_dvd_two_mul {n k m d : ℕ} (hn : n = 2 ^ k * m) (hd : Odd d)
    (h : d ∣ 2 * n) : d ∣ m := by
  have h2 : 2 * n = 2 ^ (k + 1) * m := by rw [hn]; ring
  rw [h2] at h
  exact (Nat.Coprime.pow_right (k + 1) (Nat.coprime_two_right.2 hd)).dvd_of_dvd_mul_left h

lemma div_facts {n k m d : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) (hdm : d ∣ m) :
    d % 2 = 1 ∧ 0 < d ∧ d * (2 * n / d) = 2 * n ∧ (2 * n / d) % 2 = 0 ∧ 0 < 2 * n / d := by
  have hm0 : 0 < m := hm.pos
  have hdn : d ∣ n := hdm.trans ⟨2 ^ k, by rw [hn]; ring⟩
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm0
  have hn0 : 0 < n := by rw [hn]; positivity
  have hdiv : 2 * n / d = 2 * (n / d) := Nat.mul_div_assoc 2 hdn
  have hnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0 hdn) hdpos
  refine ⟨odd_iff.1 (hm.of_dvd_nat hdm), hdpos,
    Nat.mul_div_cancel' (Dvd.dvd.mul_left hdn 2), ?_, ?_⟩
  · rw [hdiv]; omega
  · rw [hdiv]; omega

/-- Odd divisors `d` of `n` (that is, divisors of the odd part `m`) with `2n < d²`. -/
def Sgt (n m : ℕ) : Finset ℕ := m.divisors.filter (fun d => 2 * n < d ^ 2)

/-- Odd divisors `d` of `n` with `d² < 2n`. -/
def Slt (n m : ℕ) : Finset ℕ := m.divisors.filter (fun d => d ^ 2 < 2 * n)

/-- The image of `Sgt` under `d ↦ m / d`. -/
def T (k m : ℕ) : Finset ℕ := m.divisors.filter (fun e => 2 * 2 ^ k * e ^ 2 < m)

/-- The rest of `Slt`. -/
def W (n k m : ℕ) : Finset ℕ := (Slt n m).filter (fun e => ¬ 2 * 2 ^ k * e ^ 2 < m)

/-- Middle divisors, with the square roots cleared. -/
def Mset (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n)

/-- Even-length representations correspond to `Sgt` via `(s, j) ↦ 2s + j - 1`. -/
theorem card_even {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    A131576 n = (Sgt n m).card := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  unfold A131576 Sgt
  apply card_bij (fun p _ => 2*p.1+p.2-1)
  · rintro ⟨s, j⟩ hp
    simp only [mem_coe, mem_filter, mem_reps, even_iff] at hp
    obtain ⟨⟨hs, hj, h⟩, hev⟩ := hp
    simp only [mem_coe, mem_filter, mem_divisors]
    have hdodd : Odd (2 * s + j - 1) := odd_iff.2 (by omega)
    refine ⟨⟨odd_dvd_of_dvd_two_mul hn hdodd ⟨j, by rw [← h]; ring⟩, hm0⟩, ?_⟩
    have hlt : j * (2 * s + j - 1) < (2 * s + j - 1) * (2 * s + j - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [pow_two, ← h]
    exact hlt
  · rintro ⟨p,j⟩ a ⟨q,l⟩ b e
    simp only [mem_filter, mem_reps] at a b
    change 2*p+j-1=2*q+l-1 at e
    have z : j=l := Nat.eq_of_mul_eq_mul_right (show 0<2*q+l-1 by omega)
      (by rw [b.1.2.2,← e];exact a.1.2.2)
    simp only [Prod.mk.injEq];omega
  · intro d hd
    simp only [mem_coe, mem_filter, mem_divisors] at hd
    obtain ⟨⟨hdm, -⟩, hlt⟩ := hd
    obtain ⟨hd1, hdpos, hdj, hj2, hj1⟩ := div_facts hm hn hdm
    have hjd : 2 * n / d < d := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [hdj, ← pow_two]
      exact hlt
    generalize 2*n/d = j at *
    have e : 2*((d+1-j)/2)+j-1 = d := by omega
    refine ⟨((d+1-j)/2,j),?_,e⟩
    simp only [mem_filter,mem_reps,Nat.even_iff,e]
    exact ⟨⟨by omega,hj1,by rw [mul_comm];exact hdj⟩,hj2⟩

lemma odd_divisors {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    n.divisors.filter Odd = m.divisors := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hn0 : n ≠ 0 := by rw [hn]; exact Nat.mul_ne_zero (by positivity) hm0
  ext d
  simp only [mem_filter, mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hodd⟩
    refine ⟨?_, hm0⟩
    rw [hn] at hd
    exact (Nat.Coprime.pow_right k (Nat.coprime_two_right.2 hodd)).dvd_of_dvd_mul_left hd
  · rintro ⟨hd, -⟩
    exact ⟨⟨hd.trans ⟨2 ^ k, by rw [hn]; ring⟩, hn0⟩, hm.of_dvd_nat hd⟩

/-- Every odd divisor lies in `Sgt` or `Slt`, since `d² = 2n` is impossible for odd `d`. -/
theorem card_odd {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    A001227 n = (Sgt n m).card + (Slt n m).card := by
  have hfc : m.divisors.filter (fun d => ¬ 2 * n < d ^ 2) =
      m.divisors.filter (fun d => d ^ 2 < 2 * n) := by
    apply filter_congr
    intro d hd
    have h1 : d ^ 2 % 2 = 1 :=
      odd_iff.1 ((hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)).pow)
    omega
  unfold A001227 Sgt Slt
  rw [odd_divisors hm hn, ← card_filter_add_card_filter_not (s := m.divisors)
    (fun d => 2 * n < d ^ 2), hfc]

/-! ### The middle divisors -/

lemma swap_lt {m c d e : ℕ} (hde : d * e = m) (hm : 0 < m) : c * m < d ^ 2 ↔ c * e ^ 2 < m := by
  have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hde; omega)
  have h2 : d ^ 2 * e ^ 2 = m * m := by rw [← hde]; ring
  rw [← Nat.mul_lt_mul_right (pow_pos he 2), h2, mul_right_comm, Nat.mul_lt_mul_right hm]

/-- `d ↦ m / d` maps `Sgt` onto `T`. -/
theorem card_Sgt_T {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    (Sgt n m).card = (T k m).card := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hmpos : 0 < m := hm.pos
  have h2n : 2 * n = 2 * 2 ^ k * m := by rw [hn]; ring
  unfold Sgt T
  apply card_nbij' (fun d => m / d) (fun e => m / e)
  · intro d hd
    simp only [mem_coe, mem_filter, mem_divisors] at hd ⊢
    obtain ⟨⟨hdm, -⟩, hlt⟩ := hd
    refine ⟨⟨Nat.div_dvd_of_dvd hdm, hm0⟩, ?_⟩
    rw [h2n] at hlt
    exact (swap_lt (Nat.mul_div_cancel' hdm) hmpos).1 hlt
  · intro e he
    simp only [mem_coe, mem_filter, mem_divisors] at he ⊢
    obtain ⟨⟨hem, -⟩, hlt⟩ := he
    refine ⟨⟨Nat.div_dvd_of_dvd hem, hm0⟩, ?_⟩
    rw [h2n]
    exact (swap_lt (Nat.div_mul_cancel hem) hmpos).2 hlt
  · intro d hd
    simp only [mem_coe, mem_filter, mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hm0
  · intro e he
    simp only [mem_coe, mem_filter, mem_divisors] at he
    exact Nat.div_div_self he.1.1 hm0

/-- `Slt` splits into `T` and `W`. -/
theorem card_Slt_split {n k m : ℕ} (hn : n = 2 ^ k * m) :
    (Slt n m).card = (T k m).card + (W n k m).card := by
  have hfil : (Slt n m).filter (fun e => 2 * 2 ^ k * e ^ 2 < m) = T k m := by
    ext e
    simp only [Slt, T, mem_filter, mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, h⟩
      exact ⟨hd, h⟩
    · rintro ⟨hd, h⟩
      refine ⟨⟨hd, ?_⟩, h⟩
      have h1 : e ^ 2 ≤ 2 * 2 ^ k * e ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
      have h2 : m ≤ 2 * 2 ^ k * m := Nat.le_mul_of_pos_left _ (by positivity)
      have h3 : 2 * n = 2 * 2 ^ k * m := by rw [hn]; ring
      omega
  rw [← hfil, W]
  exact (card_filter_add_card_filter_not (s := Slt n m) _).symm

lemma odd_part_unique {e e' : ℕ} (he : Odd e) (he' : Odd e') :
    ∀ i j : ℕ, 2 ^ i * e = 2 ^ j * e' → e = e' := by
  intro i j h
  apply Nat.dvd_antisymm
  · apply ((Nat.coprime_two_right.mpr he).pow_right j).dvd_of_dvd_mul_left
    rw [← h]
    exact dvd_mul_left _ _
  · apply ((Nat.coprime_two_right.mpr he').pow_right i).dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_left _ _

lemma decomp {d k m : ℕ} (hd : d ∣ 2 ^ k * m) : ∃ i ≤ k, ∃ e, e ∣ m ∧ d = 2 ^ i * e := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hy
  exact ⟨i, hi, z, hz, rfl⟩

/-- `e ↦ 2^i * e`, with the unique `i ≤ k` putting `2 (2^i e)²` in `[n, 4n)`, maps `W` onto the
middle divisors. -/
theorem card_W {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    (W n k m).card = (Mset n).card := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  apply card_bij
    (fun e _ => 2 ^ findGreatest (fun i => (2 ^ i * e) ^ 2 < 2 * n) k * e)
  · intro e he
    simp only [W, Slt, mem_filter, mem_divisors] at he
    obtain ⟨⟨⟨hem, -⟩, hlt⟩, hge⟩ := he
    have hge' := Nat.not_lt.1 hge
    have hP0 : (2 ^ 0 * e) ^ 2 < 2 * n := by simpa using hlt
    have hPi := Nat.findGreatest_spec (P := fun i => (2 ^ i * e) ^ 2 < 2 * n) (Nat.zero_le k) hP0
    have hik := Nat.findGreatest_le (P := fun i => (2 ^ i * e) ^ 2 < 2 * n) k
    set i := findGreatest (fun i => (2 ^ i * e) ^ 2 < 2 * n) k with hi
    simp only [Mset, mem_filter, mem_divisors]
    refine ⟨⟨?_, by rw [hn]; exact Nat.mul_ne_zero (by positivity) hm0⟩, ?_, hPi⟩
    · rw [hn]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hik) hem
    · rcases Nat.lt_or_ge i k with hik' | hik'
      · have hnot := Nat.findGreatest_is_greatest (P := fun i => (2 ^ i * e) ^ 2 < 2 * n)
          (show i < i + 1 by omega) (show i + 1 ≤ k from hik')
        have h4 : (2 ^ (i + 1) * e) ^ 2 = 4 * (2 ^ i * e) ^ 2 := by ring
        omega
      · have hik'' : i = k := le_antisymm hik hik'
        rw [hik'', hn]
        calc 2 ^ k * m ≤ 2 ^ k * (2 * 2 ^ k * e ^ 2) := Nat.mul_le_mul_left _ hge'
          _ = 2 * (2 ^ k * e) ^ 2 := by ring
  · intro e₁ he₁ e₂ he₂ heq
    simp only [W, Slt, mem_filter, mem_divisors] at he₁ he₂
    exact odd_part_unique (hm.of_dvd_nat he₁.1.1.1) (hm.of_dvd_nat he₂.1.1.1) _ _ heq
  · intro d hd
    simp only [Mset, mem_filter, mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hle, hlt⟩ := hd
    rw [hn] at hdn
    obtain ⟨i, hik, e, hem, rfl⟩ := decomp hdn
    have mono : Monotone (fun j : ℕ => (2^j*e)^2) := by
      intro a b h
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right e (Nat.pow_le_pow_right (by decide) h)) 2
    have h1 : e^2 ≤ (2^i*e)^2 := by simpa using mono (Nat.zero_le i)
    have hfg : findGreatest (fun i => (2 ^ i * e) ^ 2 < 2 * n) k = i := by
      rw [Nat.findGreatest_eq_iff]
      refine ⟨hik, fun _ => hlt, ?_⟩
      intro j hij hjk hPj
      have h4 := mono (show i+1 ≤ j from hij)
      dsimp only at h4
      have h5 : (2 ^ (i + 1) * e) ^ 2 = 4 * (2 ^ i * e) ^ 2 := by ring
      omega
    refine ⟨e, ?_, ?_⟩
    · simp only [W, Slt, mem_filter, mem_divisors]
      refine ⟨⟨⟨hem, hm0⟩, by omega⟩, Nat.not_lt.2 ?_⟩
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by positivity)
      rw [← hn,show 2^k*(2*2^k*e^2)=2*(2^k*e)^2 by ring]
      exact hle.trans (Nat.mul_le_mul_left 2 (mono hik))
    · exact congrArg (fun j => 2^j*e) hfg

lemma real_cond (n d : ℕ) :
    (sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < sqrt ((n : ℝ) * 2)) ↔
      (n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n) := by
  rw [sqrt_le_left (Nat.cast_nonneg d), lt_sqrt (Nat.cast_nonneg d)]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_comm ((d:ℝ)^2), mul_comm (n:ℝ)]
  norm_cast

lemma A067742_eq (n : ℕ) : A067742 n = (Mset n).card := by
  unfold A067742 Mset
  congr 1
  ext d
  simp only [mem_filter]
  exact and_congr_right (fun _ => real_cond n d)

theorem card_middle {n k m : ℕ} (hm : Odd m) (hn : n = 2 ^ k * m) :
    (Slt n m).card = (Sgt n m).card + A067742 n := by
  rw [card_Slt_split hn, card_Sgt_T hm hn, card_W hm hn, A067742_eq]

/-! ### Assembly -/

/-- For every `j ≥ 1`: odd divisors = 2 * (even-length partitions) + middle divisors. -/
theorem pointwise {j : ℕ} (hj : 1 ≤ j) : A001227 j = 2 * A131576 j + A067742 j := by
  obtain ⟨k, m, hm, hjm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j ≠ 0)
  have h1 := card_even hm hjm
  have h3 := card_odd hm hjm
  have h4 := card_middle hm hjm
  omega

theorem main_proof : ∀ n : ℕ, 1 ≤ n → a n = 2 * ∑ j ∈ Finset.Icc 1 n, A131576 j := by
  intro n _
  unfold a
  have h : ∑ j ∈ Finset.Icc 1 n, A001227 j = ∑ j ∈ Finset.Icc 1 n, (2 * A131576 j + A067742 j) :=
    sum_congr rfl (fun j hj => pointwise (mem_Icc.1 hj).1)
  rw [h, sum_add_distrib, ← mul_sum]
  omega

end OMA.P285999

theorem OMA.solution : type_of% @OMA.S_oeis_a285999.main := OMA.P285999.main_proof
