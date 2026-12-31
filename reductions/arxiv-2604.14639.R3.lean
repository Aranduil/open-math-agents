import OMAStatements.S_arxiv_2604_14639
import Mathlib

/-!
# A prime product obstruction for adjacent equalities

H1 and H2 isolate the previously established real estimates and integer
localization results from the staged R2. H3 and H4 ask only about short
complete rows modulo primes. For n = r + 1, each selected prime divides
the new binomial coefficient but misses the old numerator by Lucas.
Thus the entire product, multiplied by a^n and raised to l, divides the
positive difference of the denominator rows. The binomial theorem gives
a strict upper bound on this difference.
-/

-- Credit: @Qwert-ly
-- The conversion to natural numbers and the strict mode argument adapt
-- the corresponding steps in the staged R2 by @Qwert-ly.

namespace OMA.R_arxiv_2604_14639_R3

open Filter Topology Finset OMA.S_arxiv_2604_14639

-- The real weight results have proofs in the first three blocks of R2.
def H1 : Prop := ∀ l : ℕ, 0 < l → ∀ a : ℝ, 0 < a →
    (∀ m : ℕ, 0 < m → Unimodal (x m l a) m) ∧
    (∀ᶠ m in atTop, LogConcave (x m l a) m) ∧
    Tendsto (fun m : ℕ => maxValue m l a / asymptotic m l a) atTop (𝓝 1)

-- Only the localization steps of R2, before its two remainder tests.
def H2 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m →
    (∀ j ≤ m, (∀ s ≤ m, s ≠ j → x m l a s < x m l a j) →
      (a*m+a+2)/(2*a+1) ≤ j+1 ∧ j ≤ (a*m+a+2)/(2*a+1)+1) ∧
    ∀ r < m, x m l a r = x m l a (r+1) →
      (a = 1 ∧ m = 3*r+1 ∧ 124 ≤ r ∧ Even r ∧ 69 ≤ l ∧ Odd l ∧ l < 2*(r+2)) ∨
      (13 ≤ a ∧ Odd a ∧ a ≤ r ∧ 4 ≤ l ∧ l ≤ r ∧ l < 16*a ∧ m = 2*r+1+(r+1)/a)

-- No powered ambient sum or adjacent row difference occurs in either test.
def H3 : Prop := ∀ r l : ℕ, 124 ≤ r → Even r → 69 ≤ l → Odd l → l < 2*(r+2) →
    let m := 3*r+1
    ∃ S : Finset ℕ, 2^(r+1) ≤ (∏ p ∈ S, p) ∧
      ∀ p ∈ S, Nat.Prime p ∧ r+1 < p ∧ m%p < r+1 ∧
        ¬ p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i)^l

def H4 : Prop := ∀ a r l : ℕ, 13 ≤ a → Odd a → a ≤ r → 4 ≤ l → l ≤ r → l < 16*a →
    let m := 2*r+1+(r+1)/a
    (m.Prime → ∀ b : ℕ, 3^b ≤ m → b*a < r+1) →
    ∃ S : Finset ℕ, (1+a)^(r+1) ≤ (∏ p ∈ S, p) * a^(r+1) ∧
      ∀ p ∈ S, Nat.Prime p ∧ r+1 < p ∧ m%p < r+1 ∧
        ¬ p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l

section

private lemma low_digit {m p i : ℕ} (hp : p.Prime) (hi : i < p) :
    m.choose i ≡ (m%p).choose i [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m) (k := i)
  simpa only [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.choose_zero_right, mul_one] using h

private lemma short_row {m n p a l : ℕ} (hl : 0 < l) (hp : p.Prime)
    (hn : n < p) (hs : m%p < n) :
    (∑ i ∈ range n, (m.choose i * a^i)^l) ≡
      (∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l) [MOD p] := by
  have step : ∀ k ≤ n, (∑ i ∈ range k, (m.choose i * a^i)^l) ≡
      (∑ i ∈ range k, ((m%p).choose i * a^i)^l) [MOD p] := by
    intro k
    induction k with
    | zero => intro _; simp [Nat.ModEq]
    | succ k ih =>
      intro hk
      rw [sum_range_succ, sum_range_succ]
      exact (ih (by omega)).add (((low_digit (m := m) hp (show k < p by omega)).mul_right
        (a^k)).pow l)
  have cut : ∀ k : ℕ, m%p+1 ≤ k →
      (∑ i ∈ range k, ((m%p).choose i * a^i)^l) =
        ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [sum_range_succ, ih, Nat.choose_eq_zero_of_lt (show m%p < k by omega),
        zero_mul, zero_pow hl.ne', add_zero]
  have h := step n le_rfl
  rw [cut n hs] at h
  exact h

private lemma sum_power_bound (f : ℕ → ℕ) (k l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range k, f i ^ l) ≤ (∑ i ∈ range k, f i) ^ l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (Nat.add_le_add_right ih _).trans
      (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hl.ne')

private lemma complete_bound (n a l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (n+1), (n.choose i * a^i)^l) ≤ ((1+a)^n)^l := by
  have hb : (∑ i ∈ range (n+1), n.choose i * a^i) = (1+a)^n := by
    rw [add_comm 1 a, add_pow]
    refine sum_congr rfl fun i _ => ?_
    simp only [one_pow, mul_one, Nat.cast_id]
    exact mul_comm _ _
  rw [← hb]
  exact sum_power_bound (fun i => n.choose i * a^i) _ _ hl

private lemma prime_factors {m n a l : ℕ} {S : Finset ℕ} (hl : 0 < l)
    (good : ∀ p ∈ S, Nat.Prime p ∧ n < p ∧ m%p < n ∧
      ¬ p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l) :
    (∏ p ∈ S, p) ∣ m.choose n ∧
      Nat.Coprime (∏ p ∈ S, p) (∑ i ∈ range n, (m.choose i * a^i)^l) := by
  constructor
  · refine Finset.prod_primes_dvd _ (fun p h => (good p h).1.prime) ?_
    intro p h
    obtain ⟨hp, hn, hs, _⟩ := good p h
    have e := low_digit (m := m) hp hn
    rw [Nat.choose_eq_zero_of_lt hs] at e
    exact Nat.modEq_zero_iff_dvd.mp e
  · refine Nat.coprime_prod_left_iff.mpr ?_
    intro p h
    obtain ⟨hp, hn, hs, hu⟩ := good p h
    apply hp.coprime_iff_not_dvd.mpr
    have eq := short_row (m := m) (a := a) hl hp hn hs
    exact fun hd => hu ((eq.dvd_iff (dvd_refl p)).mp hd)

private lemma weight_coprime (m a r l : ℕ) (hl : 0 < l) :
    Nat.Coprime a (∑ i ∈ range (r+1), (m.choose i * a^i)^l) := by
  have h : (∑ i ∈ range (r+1), (m.choose i * a^i)^l) ≡ 1 [MOD a] := by
    rw [sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow]
    apply Nat.add_modEq_right_iff.mpr
    apply dvd_sum
    intro i _
    exact (dvd_mul_of_dvd_right (dvd_pow_self a (Nat.succ_ne_zero i))
      (m.choose (i+1))).trans (dvd_pow_self _ hl.ne')
  apply Nat.Coprime.symm
  exact Nat.coprime_of_mul_modEq_one 1 (by simpa using h)

-- The only use of equality is this elementary bound on a coprime divisor.
private lemma increment_bound {N D E B K U l : ℕ}
    (hD : 0 < D) (hB : 0 < B)
    (tie : N * E = (N + B^l) * D) (cap : E ≤ U^l)
    (hd : K ∣ B) (hc : Nat.Coprime K N) : K < U := by
  have hDE : D < E := by
    apply Nat.lt_of_mul_lt_mul_left (a := N)
    rw [tie]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right (pow_pos hB l)) hD
  have eq : N * (E-D) = B^l * D := by
    rw [Nat.mul_sub, tie, add_mul, Nat.add_sub_cancel_left]
  have d : K^l ∣ E-D := by
    apply (hc.pow_left l).dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd l) _
  have hlt : E-D < E := by omega
  have lt : K^l < U^l :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hDE) d).trans_lt (hlt.trans_le cap)
  exact lt_of_not_ge fun h => lt.not_ge (Nat.pow_le_pow_left h l)

private lemma obstruct {m a l r : ℕ} (ha : 0 < a) (hl : 0 < l) (hr : r < m)
    (S : Finset ℕ) (size : (1+a)^(r+1) ≤ (∏ p ∈ S, p) * a^(r+1))
    (good : ∀ p ∈ S, Nat.Prime p ∧ r+1 < p ∧ m%p < r+1 ∧
      ¬ p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l) :
    x m l a r ≠ x m l a (r+1) := by
  intro tie
  let A (k s : ℕ) := ∑ i ∈ range (s+1), (k.choose i * a^i)^l
  have pos (k s : ℕ) : 0 < A k s := by
    unfold A
    rw [sum_range_succ']
    simp
  have realPos (s : ℕ) : 0 < ∑ i ∈ range (s+1), ((s.choose i : ℝ) * (a : ℝ)^i)^l := by
    refine sum_pos' (fun i _ => by positivity) ⟨0, by simp, by simp⟩
  unfold x at tie
  rw [div_eq_div_iff (realPos _).ne' (realPos _).ne'] at tie
  have eq : A m r * A (r+1) (r+1) = A m (r+1) * A r r := by
    unfold A
    exact_mod_cast tie
  have e : A m (r+1) = A m r + (m.choose (r+1) * a^(r+1))^l :=
    sum_range_succ _ _
  rw [e] at eq
  obtain ⟨hd, hc⟩ := prime_factors (m := m) (a := a) (n := r+1) hl good
  have hb : 0 < m.choose (r+1) * a^(r+1) :=
    mul_pos (Nat.choose_pos hr) (pow_pos ha _)
  apply not_lt_of_ge size
  exact increment_bound (pos r r) hb eq (complete_bound (r+1) a l hl)
    (mul_dvd_mul hd (dvd_refl _)) (hc.mul_left ((weight_coprime m a r l hl).pow_left _))

-- At a prime ambient row the low digit is zero. The single prime
-- suffices for every exponent throughout a logarithmic range of indices.
private lemma prime_size {a n b : ℕ} (ha : 0 < a) (hn : n ≤ b*a) :
    (1+a)^n ≤ 3^b * a^n := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hn' : (n : ℝ) ≤ (b : ℝ)*a := by exact_mod_cast hn
  have h : (1 + (a : ℝ))^n ≤ (3 : ℝ)^b * (a : ℝ)^n := by
    apply (div_le_iff₀ (pow_pos ha' n)).mp
    rw [← div_pow, add_div, div_self ha'.ne']
    calc
      (1 / (a : ℝ) + 1)^n ≤ Real.exp (1 / (a : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp ((n : ℝ) / a) := by rw [← Real.exp_nat_mul, mul_one_div]
      _ ≤ Real.exp ((b : ℝ) * 1) := by
        rw [mul_one]
        exact Real.exp_le_exp.mpr ((div_le_iff₀ ha').mpr hn')
      _ ≤ (3 : ℝ)^b := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  exact_mod_cast h

private lemma prime_exclusion {m a l r : ℕ} (ha : 0 < a) (hl : 0 < l)
    (hr : r+1 < m) (tie : x m l a r = x m l a (r+1)) (hp : m.Prime) :
    ∀ b : ℕ, 3^b ≤ m → b*a < r+1 := by
  intro b hb
  by_contra! hn
  refine obstruct ha hl (show r < m by omega) {m} ?_ ?_ tie
  · rw [prod_singleton]
    exact (prime_size ha hn).trans (Nat.mul_le_mul_right _ hb)
  · intro p h
    obtain rfl := mem_singleton.mp h
    refine ⟨hp, hr, by simp, ?_⟩
    simpa [sum_range_one] using hp.not_dvd_one

private lemma distinct_steps (loc : H2) (unit : H3) (weighted : H4)
    {m a l : ℕ} (ha : 0 < a) (hl : 0 < l) (hm : 2 ≤ m) :
    ∀ r < m, x m l a r ≠ x m l a (r+1) := by
  intro r hr tie
  rcases (loc l a m hl ha hm).2 r hr tie with
    ⟨rfl, rfl, h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6, rfl⟩
  · obtain ⟨S, size, good⟩ := unit r l h1 h2 h3 h4 h5
    refine obstruct ha hl hr S ?_ ?_ tie
    · simpa only [one_pow, mul_one] using size
    · simpa only [one_pow, mul_one] using good
  · have hlt : r+1 < 2*r+1+(r+1)/a :=
      (show r+1 < 2*r+1 by omega).trans_le (Nat.le_add_right _ _)
    obtain ⟨S, size, good⟩ := weighted a r l h1 h2 h3 h4 h5 h6
      (prime_exclusion ha hl hlt tie)
    exact obstruct ha hl hr S size good tie

private lemma strict_of_mode {m j : ℕ} {f : ℕ → ℝ} (hj : j ≤ m)
    (hi : ∀ i < j, f i ≤ f (i+1)) (hd : ∀ i, j ≤ i → i < m → f (i+1) ≤ f i)
    (hs : ∀ i < m, f i ≠ f (i+1)) : ∀ s ≤ m, s ≠ j → f s < f j := by
  intro s hsm hne
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact strictMonoOn_of_lt_succ (s:=Set.Iic j) (f:=f) (Set.ordConnected_Iic)
      (fun i _ _ h => lt_of_le_of_ne (hi i h) (hs i (by
        change i+1 ≤ j at h; omega))) lt.le (Set.mem_Iic.mpr (le_refl j)) lt
  · exact strictAntiOn_of_succ_lt (s:=Set.Icc j m) (f:=f) (Set.ordConnected_Icc)
      (fun i _ h h' => lt_of_le_of_ne (hd i h.1 h'.2) (hs i h'.2).symm) ⟨le_rfl,hj⟩ ⟨gt.le,hsm⟩ gt

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2604_14639.main := by
  intro h1 h2 h3 h4
  refine ⟨fun m l hm hl a ha => (h1 l hl a ha).1 m hm,
    fun l hl a ha => (h1 l hl a ha).2.1, ?_, fun l hl a ha => (h1 l hl a ha).2.2⟩
  intro l a m hl ha hm
  obtain ⟨j, hj, hi, hd⟩ := (h1 l hl a (by positivity)).1 m (by omega)
  have hs := strict_of_mode hj hi hd (distinct_steps h2 h3 h4 ha hl hm)
  exact ⟨j, hj, hs, (h2 l a m hl ha hm).1 j hj hs⟩

end OMA.R_arxiv_2604_14639_R3
